import Jech.Foundations.Core

/-!
## How to read the verification claim

Kernel checking establishes that each proof term has its stated type
under the assumptions of the chosen interface. A dependency audit asks
the additional question of which constants and axioms those terms use.
Both checks are useful: a successful build does not by itself establish
that a proof avoids a stronger foundational ingredient.

The project therefore reports both raw transitive dependencies and the
dependencies remaining after explicitly named bootstrap boundaries.
The latter check enforces the chapter's policy against new universe
shortcuts; the former keeps the inherited strength visible. The policy
below describes exactly what a passing report means.

### Universe dependency policy

The original plan demanded both exact upstream constructions and elimination
of every universe-chain dependency. At the pinned ConLeche revision these
requirements conflict:

* `SetTheory.empty_exists` obtains an empty set by Regularity inside the
  inhabited transitive set `univChain 1`.
* `sep` uses that empty set in its empty branch.
* `omega` is separated from `univChain 1`, whose inductivity is established
  from universe closure.

This project retains these constructions and records their real transitive
dependencies. `Jech.Foundations.empty_exists_from_universe_chain` and
`Jech.Foundations.infinity_jech_from_universe_chain` name the two mathematical
bootstrap boundaries. The mechanical audit also recognizes the upstream
constants implementing those boundaries; its raw report always retains the
uncut paths. A passed boundary audit does NOT mean a proof is chain-free.

Ordinary Chapter 1 source may not refer directly to universe-chain fields,
use a universe as an ad hoc bound, or import the broad model-facing Basic
module. The actual proof/definition bodies are traversed, including
`Expr.proj`, to detect chain paths outside the named bootstrap boundaries.

This establishes a relative formalization over the exact ConLeche interface.
It establishes neither existence of a model of that interface nor a
conservativity theorem over first-order ZF/ZFC. In particular the full
SetTheory instance remains a hypothesis of our theorems, and arbitrary
external functions/predicates and classical metachoice remain available.

A future conservative-fragment development would need a separately proved
restricted view of this SAME set universe, parameterized by an empty-set
witness and (when needed) an inductive-set witness. It must not silently
replace ConLeche with another primitive universe. No such stronger
metatheoretic claim is part of the present milestone.
-/
