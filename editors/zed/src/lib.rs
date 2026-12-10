use std::fs;

use zed_extension_api::{
    self as zed, settings::LspSettings, Architecture, DownloadedFileType, GithubReleaseOptions,
    LanguageServerId, LanguageServerInstallationStatus, Os, Result,
};

const SERVER_BINARY: &str = "uvls";
/// The repository whose releases hold the prebuilt language server.
const GITHUB_REPOSITORY: &str = "Universal-Variability-Language/uvl-lsp";

struct UvlExtension {
    /// The downloaded language server, once it is known to be there.
    cached_binary: Option<String>,
}

impl UvlExtension {
    /// The language server to run: the one from the settings, else the one on the
    /// PATH, else the one of the latest release, downloaded when it is not there yet.
    fn server_path(
        &mut self,
        language_server_id: &LanguageServerId,
        worktree: &zed::Worktree,
        configured: Option<String>,
    ) -> Result<String> {
        if let Some(path) = configured.or_else(|| worktree.which(SERVER_BINARY)) {
            return Ok(path);
        }
        if let Some(path) = &self.cached_binary {
            if is_file(path) {
                return Ok(path.clone());
            }
        }
        let path = self.download(language_server_id).map_err(|error| {
            zed::set_language_server_installation_status(
                language_server_id,
                &LanguageServerInstallationStatus::Failed(error.clone()),
            );
            format!(
                "{error}. Build `{SERVER_BINARY}` yourself (see \
                 https://github.com/{GITHUB_REPOSITORY}) and put it on the PATH, or set \
                 `lsp.{SERVER_BINARY}.binary.path` in your Zed settings."
            )
        })?;
        self.cached_binary = Some(path.clone());
        Ok(path)
    }

    /// Downloads the language server of the latest release for this platform into the
    /// working directory of the extension, unless it is there already.
    ///
    /// A release holds one archive for each platform, `uvls-<tag>-<arch>-<os>.zip`,
    /// with the executable in a folder of the same name.
    fn download(&self, language_server_id: &LanguageServerId) -> Result<String> {
        zed::set_language_server_installation_status(
            language_server_id,
            &LanguageServerInstallationStatus::CheckingForUpdate,
        );
        let release = zed::latest_github_release(
            GITHUB_REPOSITORY,
            GithubReleaseOptions {
                require_assets: true,
                pre_release: false,
            },
        )
        .map_err(|error| format!("no release of {GITHUB_REPOSITORY} found: {error}"))?;

        let (os, architecture) = zed::current_platform();
        let platform = match (architecture, os) {
            (Architecture::X8664, Os::Linux) => "x86_64-linux",
            (Architecture::Aarch64, Os::Linux) => "aarch64-linux",
            (Architecture::X8664, Os::Mac) => "x86_64-macos",
            (Architecture::Aarch64, Os::Mac) => "aarch64-macos",
            (Architecture::X8664, Os::Windows) => "x86_64-windows",
            _ => return Err("no prebuilt language server for this platform".to_string()),
        };
        let binary = match os {
            Os::Windows => format!("{SERVER_BINARY}.exe"),
            _ => SERVER_BINARY.to_string(),
        };
        let suffix = format!("{platform}.zip");
        let asset = release
            .assets
            .iter()
            .find(|asset| asset.name.ends_with(&suffix))
            .ok_or_else(|| {
                format!("release {} has no archive for {platform}", release.version)
            })?;

        let directory = format!("{SERVER_BINARY}-{}", release.version);
        let path = match find_binary(&directory, &binary) {
            Some(path) => path,
            None => {
                zed::set_language_server_installation_status(
                    language_server_id,
                    &LanguageServerInstallationStatus::Downloading,
                );
                zed::download_file(&asset.download_url, &directory, DownloadedFileType::Zip)
                    .map_err(|error| format!("cannot download {}: {error}", asset.name))?;
                let path = find_binary(&directory, &binary)
                    .ok_or_else(|| format!("{} holds no {binary}", asset.name))?;
                zed::make_file_executable(&path)?;
                remove_other_versions(&directory);
                path
            }
        };
        zed::set_language_server_installation_status(
            language_server_id,
            &LanguageServerInstallationStatus::None,
        );
        Ok(path)
    }
}

fn is_file(path: &str) -> bool {
    fs::metadata(path).is_ok_and(|file| file.is_file())
}

/// The executable in an unpacked archive: directly in it, or in a folder in it.
fn find_binary(directory: &str, binary: &str) -> Option<String> {
    let direct = format!("{directory}/{binary}");
    if is_file(&direct) {
        return Some(direct);
    }
    for entry in fs::read_dir(directory).ok()?.flatten() {
        let nested = format!("{directory}/{}/{binary}", entry.file_name().to_string_lossy());
        if is_file(&nested) {
            return Some(nested);
        }
    }
    None
}

/// Removes the language servers of earlier releases from the working directory.
fn remove_other_versions(keep: &str) {
    let Ok(entries) = fs::read_dir(".") else {
        return;
    };
    let prefix = format!("{SERVER_BINARY}-");
    for entry in entries.flatten() {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if name.starts_with(&prefix) && name != keep {
            fs::remove_dir_all(entry.path()).ok();
        }
    }
}

impl zed::Extension for UvlExtension {
    fn new() -> Self {
        UvlExtension { cached_binary: None }
    }

    fn language_server_command(
        &mut self,
        language_server_id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<zed::Command> {
        let binary = LspSettings::for_worktree(language_server_id.as_ref(), worktree)
            .ok()
            .and_then(|settings| settings.binary);

        let configured = binary.as_ref().and_then(|binary| binary.path.clone());
        let command = self.server_path(language_server_id, worktree, configured)?;

        let args = binary
            .as_ref()
            .and_then(|binary| binary.arguments.clone())
            .unwrap_or_default();

        // The server looks for z3 on the PATH of the shell.
        let mut env = worktree.shell_env();
        if let Some(extra) = binary.and_then(|binary| binary.env) {
            env.extend(extra);
        }

        Ok(zed::Command { command, args, env })
    }

    fn language_server_initialization_options(
        &mut self,
        language_server_id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<Option<zed::serde_json::Value>> {
        Ok(LspSettings::for_worktree(language_server_id.as_ref(), worktree)
            .ok()
            .and_then(|settings| settings.initialization_options))
    }

    fn language_server_workspace_configuration(
        &mut self,
        language_server_id: &LanguageServerId,
        worktree: &zed::Worktree,
    ) -> Result<Option<zed::serde_json::Value>> {
        Ok(LspSettings::for_worktree(language_server_id.as_ref(), worktree)
            .ok()
            .and_then(|settings| settings.settings))
    }
}

zed::register_extension!(UvlExtension);
