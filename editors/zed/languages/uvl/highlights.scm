; General rules first: a later rule wins over an earlier one for the same node.

(comment) @comment

(string) @string

(number) @number
(int) @number

(bool) @boolean

[
  "("
  ")"
  "["
  "]"
  "{"
  "}"
] @punctuation.bracket

[
  ","
  "."
] @punctuation.delimiter

[
  "!"
  "|"
  "&"
  "=>"
  "<=>"
  ">"
  "<"
  "=="
  "+"
  "-"
  "/"
  ".."
] @operator

(binary_expr op: "*" @operator)

; Sections, groups and the other words of the language
[
  "namespace"
  "as"
  "constraint"
  "constraints"
  "cardinality"
] @keyword

[
  (imports)
  (features)
  (constraints)
  (include)
  (group_mode)
] @keyword

; Features, attributes and what refers to them
(path (name) @variable)

(blk header: (name) @variable)

(typed_feature
  type: (type) @type
  name: (name) @variable)

(attribute_value name: (name) @property)

(function op: (name) @function)

(namespace name: (path (name) @namespace))

(ref alias: (name) @variable.special)

; The language levels below "include"
(lang_lvl) @constant
