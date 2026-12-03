import Lake
open Lake DSL

-- Locally authored packaging metadata for the byte-identical set-theory subset.
package «con-leche»

@[default_target]
lean_lib ConLecheSetTheory where
  roots := #[`ConLeche.SetTheory]
