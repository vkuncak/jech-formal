import Jech.Chapter07.CardinalityStableBooleanParts
import Jech.Chapter07.BooleanAtomicDecomposition
import Jech.Chapter05.CardinalArithmeticSubsets

/-!
# Countable powers of complete Boolean algebras

## Exercise 7.32 — The carrier absorbs countable sequences

**Statement.** If $B$ is an infinite complete Boolean algebra,
then $|B|^{\aleph_0}=|B|$.

For a positive part whose every further positive part has the
same cardinality, the countable-partition argument has already
proved the result. The dense family of stable parts extends
this calculation to a complete atomless algebra: every positive
relative part is infinite, so every stable factor absorbs its
countable power. Interchanging the sequence coordinate with the
partition coordinate and applying the individual fibre bijections
then proves the same result for their product.

An infinite complete atomic algebra is a power-set algebra on
an infinite atom set $A$. A countable sequence of subsets of
$A$ is coded by a subset of $A\times\omega$. Under Choice,
$A\times\omega$ is equinumerous with $A$, giving the result
for this factor as well.

Finally split a general complete algebra into its atomic and
atomless relative carriers. Both contain zero, so both are
nonempty. If both are infinite, their countable-power bijections
combine coordinatewise. If one is finite, the other must be
infinite and absorbs that finite nonempty Cartesian factor.
Both cannot be finite because their product is equinumerous
with the assumed infinite carrier. This accounts for the finite
atomic factors in the source's final product calculation.

<details class="proof" markdown="1">
<summary>Solution to Exercise 7.32</summary>

First take a partition into cardinality-stable parts. In an
atomless algebra every positive relative algebra is atomless
and hence infinite. Apply the homogeneous theorem in each
stable relative algebra. The actual coordinate bijection and
the internal function-space interchange identify

$$B^\omega\cong
\left(\prod_{w\in W}B\upharpoonright w\right)^\omega
\cong\prod_{w\in W}(B\upharpoonright w)^\omega
\cong\prod_{w\in W}B\upharpoonright w\cong B.$$

AC selects the family of fibre bijections in this calculation.
For the atomic case, the already proved atom representation
identifies $B$ with $\mathcal P(A)$. If $A$ were finite, $B$
would be finite, so $A$ is infinite. Characteristic-function
coding, currying, and the internal bijection
$A\times\omega\cong A$ give
$\mathcal P(A)^\omega\cong\mathcal P(A)$.

For the general case let $a$ be the sum of all atoms and write
$B\cong(B\upharpoonright a)\times(B\upharpoonright(-a))$.
Whenever one factor is infinite, its splitting element is
positive, so the applicable atomic or atomless theorem applies.
A zero splitting element contributes only a singleton carrier
and is treated in the finite-factor case. An infinite set
absorbs any nonempty finite factor by the proved infinite
cardinal product theorem. All resulting comparisons are
compositions of actual internal bijections.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, transport in the product proof of Exercise 7.32, p.88.
**Statement:** Equinumerous carriers share the property of being equinumerous with their countable power.
**Proof:** Transport the base of the function space and compose the three bijections.
**Formalization:** Uses actual internal function-space and carrier bijections. -/
theorem countablePower_fixed_of_equinumerous {A C : V} (he : EquinumerousSets A C)
    (hC : EquinumerousSets (functionSet omega C) C) :
    EquinumerousSets (functionSet omega A) A :=
  (cardinalPower_congr he (EquinumerousSets.refl omega)).trans (hC.trans he.symm)

/-- **Source:** Jech, Chapter 7, stable-product calculation in Exercise 7.32, p.88.
**Statement:** A complete atomless Boolean algebra is equinumerous with its countable power.
**Proof:** Partition into stable positive parts, apply the infinite homogeneous theorem inside every part, and interchange the actual sequence and partition coordinates.
**Formalization:** The indexed-product transport constructs internal bijections between the actual graph carriers.
**Axiom note:** AC is explicit for the stable partition and simultaneous fibre bijections. -/
theorem atomlessCompleteBooleanAlgebra_countable_power (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) (hat : IsAtomlessBooleanAlgebra hB) :
    EquinumerousSets (functionSet omega B) B := by
  obtain ⟨W, hW, hstable⟩ := booleanCardinalityStableElements_partition (hB := hB) hAC
  have hfibres : ∀ w, w ∈ˢ W →
      EquinumerousSets (functionSet omega (relativeBooleanAlgebra hB w)) (relativeBooleanAlgebra hB w) := by
    intro w hw
    have hs := mem_booleanCardinalityStableElements.mp (hstable w hw)
    apply homogeneousCompleteBooleanAlgebra_countable_power hAC
      (relativeBooleanAlgebra_complete hc hs.1 hs.2.1)
      (atomlessBooleanAlgebra_infinite (relativeBooleanAlgebra_atomless hat hs.1 hs.2.1))
    intro x hx hxn
    rw [relativeBooleanAlgebra_nested hs.1 hs.2.1 hx]
    exact hs.2.2 x (mem_relativeBooleanAlgebra.mp hx).1 hxn (mem_relativeBooleanAlgebra.mp hx).2
  let F := booleanRelativeFamily hB W
  have hprod : EquinumerousSets
      (indexedProduct W (graph W (fun w => functionSet omega (value F w)))) (indexedProduct W F) := by
    apply indexedProduct_congr hAC
    intro w hw
    rw [value_graph_on _ _ hw]
    change EquinumerousSets (functionSet omega (value (graph W (relativeBooleanAlgebra hB)) w))
      (value (graph W (relativeBooleanAlgebra hB)) w)
    rw [value_graph_on _ _ hw]
    exact hfibres w hw
  have hrep := booleanPartition_product_equinumerous hc hW
  exact (cardinalPower_congr hrep (EquinumerousSets.refl omega)).trans
    ((power_indexedProduct_equinumerous omega W F).trans (hprod.trans hrep.symm))

/-- **Source:** Jech, Chapter 7, the grouped atomic factor in Exercise 7.32, p.88.
**Statement:** The power set of an infinite set is equinumerous with its countable power under AC.
**Proof:** Characteristic functions and currying reduce the calculation to absorbing omega in the infinite exponent carrier.
**Formalization:** The coding is through the actual binary function spaces and actual Cartesian-product bijections. -/
theorem powerSet_countable_power (hAC : AxiomOfChoice V) {A : V} (hinf : InfiniteSet A) :
    EquinumerousSets (functionSet omega (power A)) (power A) := by
  have hωA : CardinalLE (omega : V) A :=
    (cardinalLE_of_subset (omega_subset_cardinality hAC hinf)).trans
      (cardinality_equinumerous hAC A).symm.cardinalLE
  have hAω : EquinumerousSets (prod A omega) A :=
    (cardinalProduct_comm A omega).trans
      (product_small_nonempty_left_equinumerous hAC hinf (fun he => not_mem_empty empty (he ▸ empty_mem_omega)) hωA)
  have hbinary := powerSet_equinumerous_binaryFunctions A
  exact (cardinalPower_congr hbinary (EquinumerousSets.refl omega)).trans
    ((cardinalPower_power (vnat 2) A omega).trans
      ((cardinalPower_congr (EquinumerousSets.refl (vnat 2)) hAω).trans hbinary.symm))

/-- **Source:** Jech, Chapter 7, infinite atomic factors in Exercise 7.32, p.88.
**Statement:** An infinite complete atomic Boolean algebra is equinumerous with its countable power.
**Proof:** Its actual atom representation is a power set on an infinite atom carrier, whose countable power was computed above.
**Formalization:** Infinitude of the atom carrier follows from internal finite power-set closure and the representation bijection. -/
theorem atomicCompleteBooleanAlgebra_countable_power (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) (hat : IsAtomicBooleanAlgebra hB) (hinf : InfiniteSet B) :
    EquinumerousSets (functionSet omega B) B := by
  have hrep : EquinumerousSets B (power (booleanAtoms hB)) :=
    ⟨booleanAtomMap hB, booleanAtomMap_bijective hat hc⟩
  have hatoms : InfiniteSet (booleanAtoms hB) := by
    intro hfin
    obtain ⟨n, hn, hs⟩ := finiteSet_power hfin
    exact hinf ⟨n, hn, (show EquinumerousSets n (power (booleanAtoms hB)) from hs).trans hrep.symm⟩
  exact countablePower_fixed_of_equinumerous hrep (powerSet_countable_power hAC hatoms)

/-- **Source:** Jech, Chapter 7, complete graph-level conclusion of Exercise 7.32, p.88.
**Statement:** The internal set of omega-indexed sequences in an infinite complete Boolean algebra is equinumerous with its carrier.
**Proof:** Split into atomic and atomless factors; apply the two factor theorems when infinite, absorb a finite nonempty factor when present, and rule out two finite factors.
**Formalization:** Includes zero atomic or atomless parts and constructs the conclusion by composition of actual bijections.
**Axiom note:** AC remains explicit throughout the cardinal and partition arguments. -/
theorem completeBooleanAlgebra_countable_power (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) (hinf : InfiniteSet B) :
    EquinumerousSets (functionSet omega B) B := by
  classical
  let a := booleanAtomicPart hB
  have ha : a ∈ˢ B := (booleanAtomicPart_spec hc).2.1
  have hna := hB.neg_closed ha
  let A := relativeBooleanAlgebra hB a
  let D := relativeBooleanAlgebra hB (neg a)
  have hrep : EquinumerousSets B (prod A D) := booleanComplementaryParts_equinumerous ha
  have hAne : A ≠ empty := fun he => not_mem_empty zero
    (he ▸ (show zero ∈ˢ A from mem_relativeBooleanAlgebra.mpr ⟨hB.zero_mem, hB.zero_le ha⟩))
  have hDne : D ≠ empty := fun he => not_mem_empty zero
    (he ▸ (show zero ∈ˢ D from mem_relativeBooleanAlgebra.mpr ⟨hB.zero_mem, hB.zero_le hna⟩))
  have hApow : InfiniteSet A → EquinumerousSets (functionSet omega A) A := by
    intro hAinf
    have han : a ≠ zero := by
      intro he
      apply hAinf
      change FiniteSet (relativeBooleanAlgebra hB a)
      rw [he, relativeBooleanAlgebra_zero hB]
      exact finiteSet_singleton zero
    exact atomicCompleteBooleanAlgebra_countable_power hAC
      (relativeBooleanAlgebra_complete hc ha han) (booleanAtomicPart_isAtomic hc han) hAinf
  have hDpow : InfiniteSet D → EquinumerousSets (functionSet omega D) D := by
    intro hDinf
    have hnan : neg a ≠ zero := by
      intro he
      apply hDinf
      change FiniteSet (relativeBooleanAlgebra hB (neg a))
      rw [he, relativeBooleanAlgebra_zero hB]
      exact finiteSet_singleton zero
    exact atomlessCompleteBooleanAlgebra_countable_power hAC
      (relativeBooleanAlgebra_complete hc hna hnan) (booleanAtomicPart_complement_atomless hc hnan)
  by_cases hAfin : FiniteSet A
  · by_cases hDfin : FiniteSet D
    · obtain ⟨n, hn, hs⟩ := finiteSet_prod hAfin hDfin
      exact (hinf ⟨n, hn, (show EquinumerousSets n (prod A D) from hs).trans hrep.symm⟩).elim
    · have hAD : CardinalLE A D :=
        (AtMostCountable.cardinalLE (Or.inl hAfin : AtMostCountable A)).trans
          ((cardinalLE_of_subset (omega_subset_cardinality hAC hDfin)).trans
            (cardinality_equinumerous hAC D).symm.cardinalLE)
      have hBD := hrep.trans (product_small_nonempty_left_equinumerous hAC hDfin hAne hAD)
      exact countablePower_fixed_of_equinumerous hBD (hDpow hDfin)
  · by_cases hDfin : FiniteSet D
    · have hDA : CardinalLE D A :=
        (AtMostCountable.cardinalLE (Or.inl hDfin : AtMostCountable D)).trans
          ((cardinalLE_of_subset (omega_subset_cardinality hAC hAfin)).trans
            (cardinality_equinumerous hAC A).symm.cardinalLE)
      have hBA := hrep.trans ((cardinalProduct_comm A D).trans
        (product_small_nonempty_left_equinumerous hAC hAfin hDne hDA))
      exact countablePower_fixed_of_equinumerous hBA (hApow hAfin)
    · exact countablePower_fixed_of_equinumerous hrep
        ((cardinalPower_product A D omega).trans (cardinalProduct_congr (hApow hAfin) (hDpow hDfin)))

/-- **Source:** Jech, Chapter 7, Exercise 7.32, p.88.
**Statement:** The cardinality of an infinite complete Boolean algebra satisfies kappa to the power aleph-zero equals kappa.
**Proof:** Transport the proved internal sequence-carrier bijection to the canonical cardinal representatives.
**Formalization:** This is the exact cardinal-ordinal equation in the source, in addition to the explicit equinumerosity theorem above.
**Axiom note:** The cardinal operation and its proof retain the explicit AC hypothesis. -/
theorem exercise_7_32 (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) (hinf : InfiniteSet B) :
    cardinalPow hAC (cardinality hAC B) omega = cardinality hAC B := by
  rw [cardinalPow_cardinality_base]
  exact cardinality_congr hAC (completeBooleanAlgebra_countable_power hAC hc hinf)

end Jech.Chapter07
