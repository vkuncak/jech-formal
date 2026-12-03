import Jech.Chapter07.InfiniteBooleanGeneration
import Jech.Chapter07.BooleanUltrafilterSeparation
import Jech.Chapter07.StoneRepresentation

/-!
# How many ultrafilters does an infinite algebra have?

## Exercise 7.25

**Statement.** If a Boolean algebra $B$ is infinite and
$|B|=\kappa$, then $B$ has at least $\kappa$ ultrafilters.

The Stone representation embeds $B$ into the power set of
its ultrafilter space $S$. By itself this gives only
$|B|\le 2^{|S|}$, which is weaker than the desired
$|B|\le |S|$. The extra ingredient is the separation
result of Exercise 7.24.

A subalgebra that distinguishes every two distinct
ultrafilters must already be the whole algebra. Indeed, an
element outside that subalgebra would supply two different
ultrafilters with exactly the same old memberships. Thus we
can bound the size of $B$ by finding a small family that
distinguishes all pairs of ultrafilters and then generating
its subalgebra.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.25</summary>

First, $S$ is infinite. If it were finite, its power set
would be finite, and the Stone representation would force
$B$ to be finite too.

For each ordered pair $(F,G)$ of distinct ultrafilters,
choose an element $x_{F,G}\in F\setminus G$. Such an
element exists because different maximal proper filters
cannot include one another. AC is explicit at this
simultaneous choice. Its output is an internal function on
the separated family of distinct pairs, and its range $X$
is an actual subset of $B$.

Since $S$ is infinite, $|X|\le |S\times S|=|S|$.
The generated algebra $A$ therefore has size at most
$|S|$, by the finite-expression bound. It separates every
distinct pair of ultrafilters because it contains the
chosen elements. The preceding observation gives $A=B$,
and hence $|B|\le |S|$.

This is the source hint's argument expressed without first
assuming $|S|<|B|$: a separating subalgebra must equal $B$,
so its cardinal upper bound directly supplies the required
injection. Both formulations use the same chosen separator
family and the same application of Exercise 7.24.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {A B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, pair separators in the hint to Exercise 7.25, p.88.
**Statement:** Distinct Boolean ultrafilters have an element in the first that is absent from the second.
**Proof:** Failure of such an element gives inclusion, which ultrafilter maximality turns into equality.
**Formalization:** Produces an actual member of the original carrier; no simultaneous Choice is used. -/
theorem IsBooleanUltrafilter.exists_mem_not_mem {F G : V}
    (hF : IsBooleanUltrafilter hB F) (hG : IsBooleanUltrafilter hB G) (hne : F ≠ G) :
    ∃ x, x ∈ˢ F ∧ ¬ x ∈ˢ G := by
  classical
  apply Classical.byContradiction
  intro hn
  have hFG : F ⊆ˢ G := by
    intro x hx
    apply Classical.byContradiction
    intro hxG
    exact hn ⟨x, hx, hxG⟩
  exact hne ((booleanUltrafilter_iff_maximal.mp hF).2 G hG.toIsBooleanFilter hFG).symm

/-- **Source:** Jech, Chapter 7, the use of Exercise 7.24 in Exercise 7.25, p.88.
**Statement:** Under AC a subalgebra separating every pair of distinct ambient ultrafilters is the entire algebra.
**Proof:** An element outside it gives two ultrafilters with equal restrictions; a separating old member contradicts that equality.
**Formalization:** Separation and restriction are literal membership and intersection statements on internal sets.
**Axiom note:** AC enters through the proved ultrafilter-separation theorem. -/
theorem booleanSubalgebra_eq_of_separates_ultrafilters (hAC : AxiomOfChoice V)
    (hA : IsBooleanSubalgebra A B zero one join meet neg)
    (hsep : ∀ F G, IsBooleanUltrafilter hB F → IsBooleanUltrafilter hB G → F ≠ G →
      ∃ x, x ∈ˢ A ∧ x ∈ˢ F ∧ ¬ x ∈ˢ G) : A = B := by
  apply Subset.antisymm hA.subset
  intro u hu
  apply Classical.byContradiction
  intro hout
  obtain ⟨F, G, hF, hG, huF, huG, he⟩ := exercise_7_24 (hB := hB) hAC hA hu hout
  have hne : F ≠ G := fun h => huG (h ▸ huF)
  obtain ⟨x, hxA, hxF, hxG⟩ := hsep F G hF hG hne
  exact hxG (mem_inter.mp (he ▸ mem_inter.mpr ⟨hxF, hxA⟩)).1

/-- **Source:** Jech, Chapter 7, the infinite-ultrafilter-space boundary in Exercise 7.25, p.88.
**Statement:** Under AC an infinite Boolean algebra has an infinite ultrafilter carrier.
**Proof:** A finite ultrafilter carrier has a finite power set and hence a finite Stone algebra; the actual inverse Stone bijection then covers the original algebra by a finite set.
**Formalization:** Proves infinitude of the constructed internal ultrafilter set, without assuming the desired cardinal lower bound. -/
theorem booleanUltrafilterSet_infinite (hAC : AxiomOfChoice V) (hinf : InfiniteSet B) :
    InfiniteSet (booleanUltrafilterSet hB) := by
  intro hfin
  have hstone : FiniteSet (stoneAlgebra hB) :=
    finiteSet_subset (finiteSet_power hfin) (stoneAlgebra_isSetAlgebra hB).1
  have hf := stoneMap_bijective hAC hB
  apply hinf
  apply finiteSet_of_cover hstone (value (Jech.Chapter01.inverse (stoneMap hB)))
  intro x hx
  exact ⟨value (stoneMap hB) x, function_value_mem hf.1 hx, bijection_inverse_value hf hx⟩

/-- **Source:** Jech, Chapter 7, the chosen separator family in Exercise 7.25, p.88.
**Statement:** Under AC an infinite Boolean algebra has a separating family of elements whose cardinality is at most that of its ultrafilter set.
**Proof:** Select one member of the first ultrafilter outside the second over the actual set of distinct ordered pairs, and bound the range by the infinite ultrafilter square.
**Formalization:** The family is the range of an actual bounded choice graph, and all cardinal comparisons are witnessed by internal injections.
**Axiom note:** AC is explicit for pairwise selection, general image bounds and the cardinal representative. -/
theorem booleanUltrafilter_separating_family (hAC : AxiomOfChoice V) (hinf : InfiniteSet B) :
    ∃ X, X ⊆ˢ B ∧ CardinalLE X (booleanUltrafilterSet hB) ∧
      ∀ F G, IsBooleanUltrafilter hB F → IsBooleanUltrafilter hB G → F ≠ G →
        ∃ x, x ∈ˢ X ∧ x ∈ˢ F ∧ ¬ x ∈ˢ G := by
  let S := booleanUltrafilterSet hB
  let P := sep (prod S S) (fun p => pairFirst p ≠ pairSecond p)
  have hP : ∀ p, p ∈ˢ P → ∃ x, x ∈ˢ B ∧ x ∈ˢ pairFirst p ∧ ¬ x ∈ˢ pairSecond p := by
    intro p hp
    have hh := mem_sep.mp hp
    obtain ⟨F, hF, G, hG, rfl⟩ := mem_prod.mp hh.1
    have hFU : IsBooleanUltrafilter hB F := mem_booleanUltrafilterSet.mp hF
    have hGU : IsBooleanUltrafilter hB G := mem_booleanUltrafilterSet.mp hG
    have hne : F ≠ G := by simpa only [pairFirst_kpair, pairSecond_kpair] using hh.2
    obtain ⟨x, hxF, hxG⟩ := hFU.exists_mem_not_mem hGU hne
    exact ⟨x, hFU.subset x hxF, by simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro hxF hxG⟩
  obtain ⟨f, hf, hchoice⟩ := hAC.select P B
    (fun p x => x ∈ˢ pairFirst p ∧ ¬ x ∈ˢ pairSecond p) hP
  let k := cardinality hAC S
  have hk : IsCardinal k := cardinality_isCardinal hAC S
  have hω : omega ⊆ˢ k := omega_subset_cardinality hAC (booleanUltrafilterSet_infinite (hB := hB) hAC hinf)
  have he : EquinumerousSets S k := cardinality_equinumerous hAC S
  have hr : CardinalLE (ran f) P := cardinalLE_of_projectsOnto hAC
    ⟨f, ⟨⟨hf.1, hf.2.1, Subset.refl _⟩, rfl⟩⟩
  have hbound : CardinalLE (ran f) S :=
    ((hr.trans (cardinalLE_of_subset (show P ⊆ˢ prod S S from sep_subset))).trans
      (cardinalProduct_le_infinite_cardinal hk hω he.cardinalLE he.cardinalLE)).trans he.symm.cardinalLE
  refine ⟨ran f, hf.2.2, hbound, ?_⟩
  intro F G hF hG hne
  have hp : kpair F G ∈ˢ P := mem_sep.mpr
    ⟨kpair_mem_prod.mpr ⟨mem_booleanUltrafilterSet.mpr hF, mem_booleanUltrafilterSet.mpr hG⟩,
      by simpa only [pairFirst_kpair, pairSecond_kpair] using hne⟩
  have hh := hchoice _ hp
  refine ⟨value f (kpair F G), ?_, ?_⟩
  · exact value_mem_ran hf.1 (hf.2.1.symm ▸ hp)
  · simpa only [pairFirst_kpair, pairSecond_kpair] using hh

/-- **Source:** Jech, Chapter 7, Exercise 7.25, p.88.
**Statement:** Under AC the carrier of an infinite Boolean algebra injects into its set of ultrafilters.
**Proof:** Generate the bounded separating family; its generated algebra must be the whole algebra by Exercise 7.24, and its finite-expression bound is the ultrafilter cardinality.
**Formalization:** The conclusion is an actual internal injection, not merely the absence of a smaller candidate cardinal.
**Axiom note:** AC is explicit throughout ultrafilter existence, simultaneous pair separation and cardinal comparison. -/
theorem exercise_7_25 (hAC : AxiomOfChoice V) (hinf : InfiniteSet B) :
    CardinalLE B (booleanUltrafilterSet hB) := by
  obtain ⟨X, hX, hbound, hsep⟩ := booleanUltrafilter_separating_family (hB := hB) hAC hinf
  let A := generatedBooleanSubalgebra B zero one join meet neg X
  have hA : IsBooleanSubalgebra A B zero one join meet neg := generatedBooleanSubalgebra_isSubalgebra hB X
  have hXA : X ⊆ˢ A := subset_generatedBooleanSubalgebra hX
  have heq : A = B := booleanSubalgebra_eq_of_separates_ultrafilters hAC hA (by
    intro F G hF hG hne
    obtain ⟨x, hx, hxF, hxG⟩ := hsep F G hF hG hne
    exact ⟨x, hXA x hx, hxF, hxG⟩)
  let S := booleanUltrafilterSet hB
  let k := cardinality hAC S
  have he : EquinumerousSets S k := cardinality_equinumerous hAC S
  have hAk : CardinalLE A k := generatedBooleanSubalgebra_cardinalLE (hB := hB) hAC hX
    (cardinality_isCardinal hAC S) (omega_subset_cardinality hAC (booleanUltrafilterSet_infinite (hB := hB) hAC hinf))
    (hbound.trans he.cardinalLE)
  exact (cardinalLE_of_subset (show B ⊆ˢ A from fun x hx => heq.symm ▸ hx)).trans
    (hAk.trans he.symm.cardinalLE)

end Jech.Chapter07
