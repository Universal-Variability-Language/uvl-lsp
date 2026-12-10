; The sections of a model
(blk
  header: [
    (features)
    (constraints)
    (imports)
    (include)
  ] @name) @item

(blk
  header: (namespace
    "namespace" @context
    name: (path) @name)) @item

; Imported models
(blk
  header: (ref
    path: (path) @name)) @item

; Features and the groups between them
(blk
  header: (name) @name) @item

(blk
  header: (typed_feature
    type: (type) @context
    name: (name) @name)) @item

(blk
  header: (group_mode) @name) @item

(blk
  header: (cardinality) @name) @item
