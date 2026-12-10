#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <tree_sitter/parser.h>

enum TokenType {
  INDENT,
  DEDENT,
  NEW_LINE,
  COMMENT,
  CLOSE_PARE, //)
  CLOSE_BRAK, //]
  CLOSE_CURL, //}
  TOKEN_TYPE_MAX_LEN,
};

// The indentation of the blocks that are open, innermost last. The first
// entry is always 0, the indentation of the file itself.
typedef struct {
  uint16_t *indents;
  uint32_t size;
  uint32_t capacity;
} Scanner;

static bool is_error_recovery(const bool *valid_symbols) {
  bool val = true;
  for (int i = 0; i < TOKEN_TYPE_MAX_LEN; i++) {
    val &= valid_symbols[i];
  }
  return val;
}

// Makes room for `capacity` entries. False when there is no memory for them.
static bool reserve(Scanner *scanner, uint32_t capacity) {
  if (capacity <= scanner->capacity) {
    return true;
  }
  uint32_t next = scanner->capacity ? scanner->capacity * 2 : 16;
  if (next < capacity) {
    next = capacity;
  }
  uint16_t *indents = realloc(scanner->indents, next * sizeof(uint16_t));
  if (indents == NULL) {
    return false;
  }
  scanner->indents = indents;
  scanner->capacity = next;
  return true;
}

static bool push(Scanner *scanner, uint16_t indent) {
  if (!reserve(scanner, scanner->size + 1)) {
    return false;
  }
  scanner->indents[scanner->size++] = indent;
  return true;
}

static unsigned serialize(Scanner *scanner, char *buffer) {
  unsigned length = scanner->size - 1;
  if (length > TREE_SITTER_SERIALIZATION_BUFFER_SIZE / 2u) {
    length = TREE_SITTER_SERIALIZATION_BUFFER_SIZE / 2u;
  }
  if (length > 0) {
    memcpy(buffer, scanner->indents + 1, length * sizeof(uint16_t));
  }
  return length * 2;
}

static void deserialize(Scanner *scanner, const char *buffer,
                        unsigned length) {
  unsigned cnt = length / 2;
  if (!reserve(scanner, cnt + 1)) {
    // Out of memory: keep what fits. There is always room for the first entry.
    cnt = scanner->capacity - 1;
  }
  scanner->indents[0] = 0;
  scanner->size = cnt + 1;
  if (cnt > 0) {
    memcpy(scanner->indents + 1, buffer, cnt * sizeof(uint16_t));
  }
}

static void skip(TSLexer *lexer) { lexer->advance(lexer, false); }

static bool scan(Scanner *scanner, TSLexer *lexer, const bool *valid_symbols) {
  bool inside_bracket = valid_symbols[CLOSE_PARE] ||
                        valid_symbols[CLOSE_CURL] ||
                        valid_symbols[CLOSE_BRAK];
  bool found_end_of_line = false;
  uint16_t next_indent = 0;
  int32_t first_comment_indent_length = -1;
  lexer->mark_end(lexer);
  bool scan_indent = true;

  while (scan_indent) {
    switch (lexer->lookahead) {
    case 0:
      next_indent = 0;
      found_end_of_line = true;
      scan_indent = false;
      break;
    case '\n':
      next_indent = 0;
      found_end_of_line = true;
      skip(lexer);
      break;
    case '\r':
      next_indent = 0;
      skip(lexer);
      break;
    case '\t':
      next_indent += 4;
      skip(lexer);
      break;
    case '\f':
      next_indent = 0;
      skip(lexer);
      break;
    case ' ':
      next_indent++;
      skip(lexer);
      break;
    case '/':
      skip(lexer);
      if (lexer->lookahead == '/') {
        skip(lexer);
        first_comment_indent_length = next_indent;
        while (lexer->lookahead && lexer->lookahead != '\n') {
          skip(lexer);
        }
        skip(lexer);
        next_indent = 0;
      } else {
        scan_indent = false;
      }
      break;
    default:
      scan_indent = false;
    }
  }
  if (found_end_of_line) {
    if (scanner->size > 0) {
      uint16_t cur_indent = scanner->indents[scanner->size - 1];
      if (valid_symbols[INDENT] && next_indent > cur_indent &&
          push(scanner, next_indent)) {
        lexer->result_symbol = INDENT;
        return true;
      }
      if ((valid_symbols[DEDENT] ||
           (!valid_symbols[NEW_LINE] && !inside_bracket)) &&
          next_indent < cur_indent &&
          first_comment_indent_length < cur_indent) {
        scanner->size--;
        lexer->result_symbol = DEDENT;
        return true;
      }
    }
    if (valid_symbols[NEW_LINE] && !is_error_recovery(valid_symbols)) {
      lexer->result_symbol = NEW_LINE;
      return true;
    }
  }
  return false;
}

void *tree_sitter_uvl_external_scanner_create(void) {
  // The first entry is there from the start, so that the scanner never has
  // to work without memory for it.
  Scanner *scanner = calloc(1, sizeof(Scanner));
  uint16_t *indents = calloc(16, sizeof(uint16_t));
  if (scanner == NULL || indents == NULL) {
    free(scanner);
    free(indents);
    return NULL;
  }
  scanner->indents = indents;
  scanner->capacity = 16;
  scanner->size = 1;
  return scanner;
}

bool tree_sitter_uvl_external_scanner_scan(void *payload, TSLexer *lexer,
                                           const bool *valid_symbols) {
  if (payload == NULL) {
    return false;
  }
  return scan((Scanner *)payload, lexer, valid_symbols);
}

unsigned tree_sitter_uvl_external_scanner_serialize(void *payload,
                                                    char *buffer) {
  if (payload == NULL) {
    return 0;
  }
  return serialize((Scanner *)payload, buffer);
}

void tree_sitter_uvl_external_scanner_deserialize(void *payload,
                                                  const char *buffer,
                                                  unsigned length) {
  if (payload == NULL) {
    return;
  }
  deserialize((Scanner *)payload, buffer, length);
}

void tree_sitter_uvl_external_scanner_destroy(void *payload) {
  Scanner *scanner = (Scanner *)payload;
  if (scanner == NULL) {
    return;
  }
  free(scanner->indents);
  free(scanner);
}
