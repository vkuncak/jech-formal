import Jech.Chapter05.Cardinality
import Jech.Chapter05.CountableSubsets
import Jech.Chapter03.FiniteSequenceOrders
import Jech.Chapter04.ContinuumHypothesis

/-!
# Familiar consequences of well-ordering

## Cardinal representatives, infinite subsets, and the continuum

Under AC every set has its unique initial-ordinal cardinal
representative. Consequently cardinal sizes are comparable, and
every nonempty class of cardinals has a least member. The latter
assertion is a **class** assertion: it does not form a set containing
all cardinals. We use the previously proved least-member theorem
for classes of ordinals, minimizing inside one already bounded
initial part when needed.

The real line now has a well-order, so its cardinal is an aleph.
Its uncountability places it at least at $\aleph_1$. Neither this
comparison nor the existence of an aleph index determines which
aleph it is. The Continuum Hypothesis is the additional assertion
that the first possible uncountable size is the correct one.

Also, every infinite set has a countably infinite subset, and finite
sets are exactly the Dedekind finite sets. These two consequences
in fact use only CC, as Exercise 5.6 proved. We record the precise
finite/Dedekind-finite equivalence under that weaker premise.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, well-ordering of cardinal sizes, p. 48.
**Statement:** Every nonempty class of cardinal ordinals has a least member.
**Proof:** Cardinal ordinals are ordinals, so ordinal class leastness applies.
**Formalization:** C is a class predicate; no set of all cardinals is formed.
**Axiom note:** Once representatives are ordinals, this leastness needs no AC. -/
theorem cardinal_class_least (C : V → Prop) (hC : ∀ k, C k → IsCardinal k)
    (hne : ∃ k, C k) : ∃ k, C k ∧ ∀ l, C l → l = k ∨ k ∈ˢ l :=
  ordinal_class_least C (fun k hk => (hC k hk).1) hne

/-- **Source:** Jech, Chapter 5, well-orderability of the real line, p. 48.
**Statement:** Under AC the actual real carrier can be well-ordered.
**Proof:** Apply Zermelo's theorem to that carrier.
**Formalization:** This is the internal well-order witness, with no identification
of the real order with a well-order. -/
theorem reals_wellOrderable (hAC : AxiomOfChoice V) : IsWellOrderable (realSet : V) :=
  well_ordering_principle hAC realSet

/-- **Source:** Jech, Chapter 5, the continuum as an aleph, p. 48.
**Statement:** Under AC the continuum cardinal equals an aleph at some ordinal index.
**Proof:** The real cardinal is infinite, and the aleph recursion enumerates
all infinite cardinal ordinals.
**Formalization:** The assertion does not specify the index or assume CH. -/
theorem continuum_is_aleph (hAC : AxiomOfChoice V) :
    ∃ a : V, IsOrdinal a ∧ aleph a = cardinality hAC realSet :=
  infinite_cardinal_is_aleph (cardinality_isCardinal hAC realSet)
    (omega_subset_cardinality hAC real_uncountable.1)

/-- **Source:** Jech, Chapter 5, aleph-one lower bound for continuum, p. 48.
**Statement:** Under AC the first uncountable cardinal injects into the reals.
**Proof:** Apply the earlier Hartogs bound for a well-orderable real carrier.
**Formalization:** Gives an actual internal injection and retains the explicit AC premise. -/
theorem aleph_one_cardinalLE_reals (hAC : AxiomOfChoice V) :
    CardinalLE (aleph (vsucc (empty : V))) realSet := by
  rw [aleph_succ ordinal_empty, aleph_zero]
  exact first_uncountable_cardinalLE_reals (reals_wellOrderable hAC)

/-- **Source:** Jech, Chapter 5, infinite subsets after well-ordering and
Exercise 5.6, pp. 48, 60.
**Statement:** Under CC, a set is finite exactly when it is Dedekind finite.
**Proof:** Finiteness always implies Dedekind finiteness. An infinite set
has a countable subset under CC and is therefore Dedekind infinite.
**Formalization:** The forward implication reuses Chapter 3 without a Choice premise. -/
theorem countableChoice_finite_iff_dedekindFinite (hCC : CountableChoice V) (A : V) :
    FiniteSet A ↔ DedekindFinite A := by
  classical
  constructor
  · exact finiteSet_dedekindFinite
  · intro hD
    apply Classical.byContradiction
    intro hi
    exact (dedekindFinite_iff_no_omega_cardinalLE.mp hD)
      (countableChoice_dedekindInfinite hCC hi).omega_cardinalLE

/-!
## Exercise 5.2: counting finite subsets of an infinite set

**Statement.** Assuming AC, if $X$ is infinite and $S$ is the set
of all finite subsets of $X$, then $|S|=|X|$.

The singleton map gives the easy inequality: $X$ injects into its
finite-subset family. For the other direction, represent $X$ by
its infinite cardinal $\kappa$. Chapter 3 counted all finite
sequences in $\kappa$ and found exactly $\kappa$ of them. Taking
the range of a finite sequence covers the finite-subset family.
Because the source has an ordinal enumeration, least preimages
give the required reverse injection.

<details class="proof" markdown="1">
<summary>Solution to Exercise 5.2</summary>

Take an internal bijection $X\leftrightarrow\kappa$ supplied by
AC and the cardinal-representative theorem. Applying it coordinatewise
gives a bijection between finite sequences in $X$ and in $\kappa$.
The earlier infinite-cardinal sequence theorem identifies the latter
with $\kappa$. The finite-range projection and singleton injection
then identify the finite subsets of $X$ with $\kappa$ as well.
Compose with the inverse representative bijection to obtain the
claimed equality with $|X|$.

This transports the proved ordinal case to arbitrary infinite sets.
It does not presume that each finite subset already carries a
simultaneously selected enumeration.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.2, p. 59.
**Statement:** Under AC, the finite subsets of any infinite set are
equinumerous with that set.
**Proof:** Transport to its infinite cardinal, use the finite-sequence
count and least-preimage range projection, and transport back.
**Formalization:** Reuses the actual finiteSubsets carrier and internal bijections. -/
theorem exercise_5_2 (hAC : AxiomOfChoice V) {X : V} (hX : InfiniteSet X) :
    EquinumerousSets (finiteSubsets X) X := by
  have hk := cardinality_isCardinal hAC X
  have hXk := cardinality_equinumerous hAC X
  have hω := omega_subset_cardinality hAC hX
  have hs := (finiteSequences_congr hXk).trans (finiteSequences_infinite_cardinal hk hω)
  exact (finiteSubsets_equinumerous_of_sequences hk.1 hXk hs).trans hXk.symm

end Jech.Chapter05
