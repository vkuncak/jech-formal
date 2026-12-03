import ConLeche.SetTheory.Derive.Omega

/-!
## The witness behind the induction principle

An inductive set contains $\varnothing$ and contains
$x\cup\{x\}$ whenever it contains $x$. The chapter's use of Infinity
begins with the existence of such a set. From there it uses the least
inductive-set laws developed in the natural-number section.

The exact upstream interface does not have a separate Infinity field.
It builds an inductive universe from its universe-chain assumptions,
then obtains $\omega$ by Separation inside that universe. The theorem
below therefore records an explicit bridge from that stronger
foundation to the textbook assertion.

Ordinary proofs in the chapter use the resulting inductive-set laws.
They do not introduce further universe bounds to solve individual
problems. Nevertheless, the inherited universe-chain dependence remains
in their transitive proof dependencies. Naming a boundary makes the
dependence inspectable; it does not remove it.
-/

namespace Jech.Foundations

open ConLeche ConLeche.SetTheory

universe u
variable {V : Type u} [SetTheory V]

/--
**Source:** Jech, Chapter 1, “Infinity”, pp. 12–13, Axiom 1.6.

**Statement.** There is a set containing the empty set and containing the von
Neumann successor of each of its members.

**Proof.** Use ConLeche's least inductive set, constructed by separation from
an inhabited Grothendieck universe.

**Formalization.** `Inductive` is the exact upstream predicate and `omega` is
its least witness. **Axiom note.** This is an explicitly permitted bootstrap
from `univChain`; it is not a chain-free derivation of Infinity from finite-set
axioms. The stronger dependency remains in the resulting proof term.
-/
theorem infinity_jech_from_universe_chain : ∃ S : V, Inductive S :=
  ⟨omega, omega_inductive⟩

end Jech.Foundations
