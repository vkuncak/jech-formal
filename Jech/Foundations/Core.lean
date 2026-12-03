import ConLeche.SetTheory.Derive.Pair

/-!
## The universe used by the formalization

Every textbook set in this project belongs to one ambient type $V$,
equipped with the exact `ConLeche.SetTheory V` interface. Theorems are
proved conditionally on that interface. They do not construct a model
or assert that a model exists.

This arrangement keeps the mathematical objects aligned. A member of a
set, a coordinate of an ordered pair, a graph, a natural number, and a
family of sets all inhabit the same set universe. Lean's own lists,
functions, and natural numbers are sometimes used as external indexing
or proof machinery; they are not silently substituted for the internal
sets under discussion.

In the Lean code, `∈ˢ` denotes membership and `⊆ˢ` denotes non-strict
inclusion. The native names `empty`, `sing`, `upair`, `kpair`, `sep`,
`binUnion`, `sUnion`, and `power` provide the operations used throughout
the prose. These are the upstream constructions, not a second,
independently axiomatized collection of sets.

The interface is stronger than a bare first-order presentation of ZF.
In particular, its empty-set and natural-number constructions use a
universe chain, and its semantic image operation accepts external Lean
functions. These facts are part of the dependency record. They do not
alter the statements of the elementary set laws, but they matter when
asking exactly what foundational strength a proof assumes.
-/
