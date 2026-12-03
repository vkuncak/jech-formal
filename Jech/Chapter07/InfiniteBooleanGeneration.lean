import Jech.Chapter07.BooleanNormalFormSequences
import Jech.Chapter03.FiniteSequenceOrders
import Jech.Chapter05.Cardinality

/-!
# The size of an infinitely generated algebra

The normal-form theorem says that a generated Boolean
algebra consists of finite joins of finite meets of generators
and their complements. Consequently an infinite set of
generators does not acquire a larger cardinality when all
Boolean expressions are formed.

More generally, if the generating set has cardinality at most
an infinite cardinal $\kappa$, the generated algebra also
has cardinality at most $\kappa$. This upper-bound form is
useful even when the particular generating family is finite,
as it may be in the ultrafilter-counting argument.

<details class="proof" markdown="1">
<summary>Proof by actual finite-expression carriers</summary>

The literal family is the union of the generators and their
complement image. Each of these has size at most $\kappa$,
so their union does too. A set of size at most $\kappa$ has
at most $\kappa$ finite sequences: first transport an
injection to its range in $\kappa$, then use the proved
finite-sequence theorem for infinite cardinals. Finite subsets
are images of finite sequences under the range map and obey
the same bound.

Apply this twice. Finite subsets of literals give all
monomials by the finite-product map. Finite subsets of those
monomials give all normal forms by the finite-sum map. The
proved equality of the normal-form carrier with the generated
subalgebra gives its upper bound.

For an infinite generating set $X$, use its cardinal
representative as $\kappa$. Inclusion embeds $X$ into the
generated algebra, while the upper bound embeds the algebra
back into a set equinumerous with $X$. Cantor–Bernstein gives
the required actual bijection. Internal AC is explicit for
the general cardinal representative and image-to-source
cardinality comparisons.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

private theorem union_le_sum (A B : V) : CardinalLE (binUnion A B) (cardinalSumCarrier A B) := by
  classical
  let F := fun x => if x ∈ˢ A then sumLeft x else sumRight x
  have hv : ∀ x, pairSecond (F x) = x := by
    intro x
    by_cases hx : x ∈ˢ A
    · simp only [F, ite_eq_left hx, sumLeft, pairSecond_kpair]
    · simp only [F, ite_eq_right hx, sumRight, pairSecond_kpair]
  refine ⟨graph (binUnion A B) F, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    by_cases ha : x ∈ˢ A
    · simpa only [F, ite_eq_left ha] using sumLeft_mem (B := B) ha
    · simpa only [F, ite_eq_right ha] using sumRight_mem (A := A) ((mem_binUnion.mp hx).resolve_left ha)
  · intro x y _ _ he
    have hh := congrArg pairSecond he
    rwa [hv x, hv y] at hh

/-- **Source:** Jech, Chapter 7, cardinal bound for literal families, p.79; Chapter 3, infinite cardinal sums.
**Statement:** A binary union of sets each injecting into one infinite cardinal also injects into that cardinal.
**Proof:** Tag the members, preferring the left tag on the overlap, then use the proved infinite cardinal-sum bound.
**Formalization:** Constructs the union-to-tagged-sum injection and requires no internal Choice beyond the supplied injections. -/
theorem cardinalLE_binUnion_infinite {A C k : V} (hk : IsCardinal k) (hω : omega ⊆ˢ k)
    (hA : CardinalLE A k) (hC : CardinalLE C k) : CardinalLE (binUnion A C) k :=
  (union_le_sum A C).trans (cardinalSum_le_infinite_cardinal hk hω hA hC)

/-- **Source:** Jech, Chapter 7, finite-expression size bound, p.79; Chapter 3, Exercise 3.6.
**Statement:** Finite sequences from a set injecting into an infinite cardinal also inject into that cardinal.
**Proof:** Transport sequences along the given injection to sequences in its range, include those in the full cardinal sequence carrier, and use its verified cardinality.
**Formalization:** All transports are actual graphs; no arbitrary choice of finite enumerations is used. -/
theorem finiteSequences_cardinalLE_infinite {A k : V} (hk : IsCardinal k) (hω : omega ⊆ˢ k)
    (hA : CardinalLE A k) : CardinalLE (finiteSequences A) k := by
  obtain ⟨f, hf⟩ := hA
  exact (finiteSequences_congr (show EquinumerousSets A (ran f) from ⟨f, hf.toRange⟩)).cardinalLE.trans
    ((cardinalLE_of_subset (finiteSequences_mono hf.1.2.2)).trans
      (finiteSequences_infinite_cardinal hk hω).cardinalLE)

/-- **Source:** Jech, Chapter 7, finite-subset bounds used by normal forms, p.79.
**Statement:** Under AC, finite subsets of a set bounded by an infinite cardinal have the same cardinal upper bound.
**Proof:** The established range projection from finite sequences is onto finite subsets, and finite sequences have the required bound.
**Formalization:** Uses the actual range-projection graph and explicit source-cardinality comparison.
**Axiom note:** AC is used only to reverse this general surjection for a cardinal bound. -/
theorem finiteSubsets_cardinalLE_infinite (hAC : AxiomOfChoice V) {A k : V}
    (hk : IsCardinal k) (hω : omega ⊆ˢ k) (hA : CardinalLE A k) : CardinalLE (finiteSubsets A) k :=
  (cardinalLE_of_projectsOnto hAC (finiteSequences_projectsOnto_finiteSubsets A)).trans
    (finiteSequences_cardinalLE_infinite hk hω hA)

include hB

/-- **Source:** Jech, Chapter 7, cardinality of the generated subalgebra, p.79.
**Statement:** A Boolean subalgebra generated by at most kappa elements has size at most the infinite cardinal kappa.
**Proof:** Bound literals by a binary union, monomials by finite subsets of literals, and normal forms by finite subsets of monomials; use the proved exact generated-carrier equality.
**Formalization:** The entire bound runs through actual normal-form image sets and finite-expression carriers, not a syntactic counting assumption.
**Axiom note:** AC is explicit for the general image and finite-subset cardinal comparisons. -/
theorem generatedBooleanSubalgebra_cardinalLE (hAC : AxiomOfChoice V) {X k : V}
    (hX : X ⊆ˢ B) (hk : IsCardinal k) (hω : omega ⊆ˢ k) (hXk : CardinalLE X k) :
    CardinalLE (generatedBooleanSubalgebra B zero one join meet neg X) k := by
  have himage : ∀ A, ∀ H : V → V, CardinalLE (image H A) A :=
    fun A H => (cardinality_le_iff hAC).mp (cardinality_image_le hAC A H)
  have hL : CardinalLE (booleanLiterals neg X) k :=
    cardinalLE_binUnion_infinite hk hω hXk ((himage X neg).trans hXk)
  have hM : CardinalLE (booleanMonomials hB X) k :=
    (himage (finiteSubsets (booleanLiterals neg X)) (booleanProduct hB)).trans
      (finiteSubsets_cardinalLE_infinite hAC hk hω hL)
  rw [generatedBooleanSubalgebra_normalForms (hB := hB) hX]
  exact (himage (finiteSubsets (booleanMonomials hB X)) (booleanSum hB)).trans
    (finiteSubsets_cardinalLE_infinite hAC hk hω hM)

/-- **Source:** Jech, Chapter 7, equality for an infinite generating family, p.79.
**Statement:** Under AC the algebra generated by an infinite family is equinumerous with that family.
**Proof:** Its cardinal representative gives the upper bound, inclusion gives the lower bound, and Cantor–Bernstein supplies a bijection.
**Formalization:** States actual equinumerosity of the internal generated carrier with the original family. -/
theorem generatedBooleanSubalgebra_equinumerous (hAC : AxiomOfChoice V) {X : V}
    (hX : X ⊆ˢ B) (hinf : InfiniteSet X) :
    EquinumerousSets (generatedBooleanSubalgebra B zero one join meet neg X) X := by
  have he := cardinality_equinumerous hAC X
  exact cantor_bernstein
    ((generatedBooleanSubalgebra_cardinalLE (hB := hB) hAC hX
      (cardinality_isCardinal hAC X) (omega_subset_cardinality hAC hinf) he.cardinalLE).trans he.symm.cardinalLE)
    (cardinalLE_of_subset (subset_generatedBooleanSubalgebra hX))

/-- **Source:** Jech, Chapter 7, countable-generation size consequence, p.79.
**Statement:** Under AC an at most countable family generates an at most countable Boolean subalgebra.
**Proof:** Apply the infinite upper bound at omega and use the established injection characterization of countability.
**Formalization:** Includes finite and empty generating families. -/
theorem generatedBooleanSubalgebra_atMostCountable (hAC : AxiomOfChoice V) {X : V}
    (hX : X ⊆ˢ B) (hcount : AtMostCountable X) :
    AtMostCountable (generatedBooleanSubalgebra B zero one join meet neg X) :=
  atMostCountable_iff_cardinalLE_omega.mpr
    (generatedBooleanSubalgebra_cardinalLE (hB := hB) hAC hX omega_isCardinal (Subset.refl _) hcount.cardinalLE)

end Jech.Chapter07
