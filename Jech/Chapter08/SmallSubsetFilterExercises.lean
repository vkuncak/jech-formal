import Jech.Chapter08.SmallSubsetFilters
import Jech.Chapter08.SmallSubsetBasis

/-!
# Finite-valued pressing down and the least normal filter

## Positive partitions and small cones

A positive family cannot be split into fewer than $\kappa$
nonpositive pieces. Otherwise the complements of all the pieces
would have a filter-member intersection avoiding the positive
family. This observation lets us make a finite-valued map's
cardinality constant before applying pressing down.

Fineness also extends from single elements to any one small
set $b$: the cone of points containing all of $b$ belongs to
the filter. Intersect the singleton cones for the elements of
$b$ and apply $\kappa$-completeness.

## Exercise 8.16: finite-subset-valued pressing down

**Statement.** Let $F$ be a fine normal $\kappa$-complete
filter on $P_\kappa(A)$. If $S$ is $F$-positive and $g$ is
an actual function on $S$ with $g(x)\in[x]^{<\omega}$ for
every $x\in S$, then $g$ is constant on an $F$-positive
subfamily of $S$.

<details class="proof" markdown="1">
<summary>Solution by induction on a constant finite size</summary>

First partition $S$ according to the finite cardinality of
$g(x)$. Since $\omega<\kappa$, some size class is positive.
If that size is zero, the value is constantly empty. Otherwise
choose one element of each value and press down to a positive
subfamily on which the chosen element is a fixed $a$.

Remove $a$ from each value. The remaining sets have strictly
smaller finite size. Partition once more by that size and
retain a positive class. The induction hypothesis makes the
remaining set constant on a positive subfamily. Adjoining the
same $a$ recovers the original value, which is therefore
constant as well. Every selector and every size partition in
this argument is an actual bounded function graph.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, positive families used in Exercises 8.16–8.17, p.104.
**Statement:** Intersecting a positive family with a filter member preserves positivity.
**Proof:** A filter-member complement of the intersection, intersected again with the given filter member, would force the original family's complement into the filter.
**Formalization:** Uses relative complements in the same exact small-subset carrier. -/
theorem IsSmallSubsetFilterPositive.inter_member {hAC : AxiomOfChoice V} {F k A S X : V}
    (hS : IsSmallSubsetFilterPositive hAC F k A S)
    (hF : IsFilterOn F (smallCardinalSubsets hAC A k)) (hX : X ∈ˢ F) :
    IsSmallSubsetFilterPositive hAC F k A (inter S X) := by
  refine ⟨Subset.trans (inter_subset_left _ _) hS.1, ?_⟩
  intro hc
  apply hS.2
  apply hF.upwards (hF.inter_mem hX hc) sep_subset
  intro x hx
  have hx' := mem_inter.mp hx
  exact mem_diff.mpr ⟨hF.mem_subset hX x hx'.1,
    fun hs => (mem_diff.mp hx'.2).2 (mem_inter.mpr ⟨hs, hx'.1⟩)⟩

/-- **Source:** Jech, Chapter 8, small positive partitions in Exercise 8.16, p.104.
**Statement:** A function from a positive family into fewer than k labels has a positive exact fibre.
**Proof:** If every fibre is nonpositive, intersect all complement fibres using completeness; the resulting filter member cannot meet the positive domain.
**Formalization:** The complement family is an actual Replacement image, and its smallness is proved from the label carrier. -/
theorem IsSmallSubsetFilterPositive.small_range_fibre {hAC : AxiomOfChoice V} {F k A S I f : V}
    (hS : IsSmallSubsetFilterPositive hAC F k A S)
    (hF : IsKappaCompleteFilterOn F (smallCardinalSubsets hAC A k) k)
    (hf : IsFunctionFrom f S I) (hI : CardinalLT I k) :
    ∃ a, a ∈ˢ I ∧ IsSmallSubsetFilterPositive hAC F k A (stationaryFiber f S a) := by
  classical
  apply Classical.byContradiction
  intro hn
  let P := smallCardinalSubsets hAC A k
  let H := image (fun a => diff P (stationaryFiber f S a)) I
  have hcomp : ∀ a, a ∈ˢ I → diff P (stationaryFiber f S a) ∈ˢ F := by
    intro a ha
    apply Classical.byContradiction
    intro hnot
    exact hn ⟨a, ha, Subset.trans sep_subset hS.1, hnot⟩
  have hH : H ⊆ˢ F := by
    intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    exact hcomp a ha
  have hInt := hF.small_inter_mem hH (smallSubsets_image_small hAC hI _)
  obtain ⟨x, hxS, hxI⟩ := hS.meets hF.toIsFilterOn hInt
  have hc := (mem_familyInter.mp hxI).2 _
    (mem_image.mpr ⟨value f x, function_value_mem hf hxS, rfl⟩)
  exact (mem_diff.mp hc).2 (mem_stationaryFiber.mpr ⟨hxS, rfl⟩)

/-- **Source:** Jech, Chapter 8, small cones in the fine-filter argument of Exercise 8.17, p.104.
**Statement:** A fine k-complete normal filter contains the cone above every one small subset of A.
**Proof:** Intersect the singleton cones indexed by the small seed and use upward closure.
**Formalization:** Bounds the actual family of cones by the seed's cardinality. -/
theorem IsNormalSmallSubsetFilterOn.cone_mem {hAC : AxiomOfChoice V} {F k A b : V}
    (hF : IsNormalSmallSubsetFilterOn hAC F k A) (hk : IsCardinal k)
    (hb : b ∈ˢ smallCardinalSubsets hAC A k) : smallSubsetCone hAC k A b ∈ˢ F := by
  let H := image (fun a => smallSubsetCone hAC k A (sing a)) b
  have hb' := (mem_smallCardinalSubsets hAC).mp hb
  have hsmall : CardinalLT b k := by
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hk]
    exact hb'.2
  have hH : H ⊆ˢ F := by
    intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    exact hF.fine a (hb'.1 a ha)
  have hInt := hF.small_inter_mem hH (smallSubsets_image_small hAC hsmall _)
  apply hF.upwards hInt sep_subset
  intro x hx
  have hx' := mem_familyInter.mp hx
  refine (mem_smallSubsetCone hAC).mpr ⟨hx'.1, ?_⟩
  intro a ha
  have hc := hx'.2 _ (mem_image.mpr ⟨a, ha, rfl⟩)
  exact ((mem_smallSubsetCone hAC).mp hc).2 a (mem_sing.mpr rfl)

private theorem finitePositive_constant_size {hAC : AxiomOfChoice V} {F k A n : V}
    (hF : IsNormalSmallSubsetFilterOn hAC F k A) (hk : IsRegularCardinal k)
    (hA : ∃ a, a ∈ˢ A) (hn : n ∈ˢ (omega : V)) :
    ∀ S, IsSmallSubsetFilterPositive hAC F k A S → ∀ G : V → V,
      (∀ x, x ∈ˢ S → G x ∈ˢ finiteSubsets x) →
      (∀ x, x ∈ˢ S → cardinality hAC (G x) = n) →
      ∃ T, T ⊆ˢ S ∧ IsSmallSubsetFilterPositive hAC F k A T ∧ ∃ d, ∀ x, x ∈ˢ T → G x = d := by
  classical
  apply ordinal_omega.2.induction (fun n => ∀ S,
    IsSmallSubsetFilterPositive hAC F k A S → ∀ G : V → V,
      (∀ x, x ∈ˢ S → G x ∈ˢ finiteSubsets x) →
      (∀ x, x ∈ˢ S → cardinality hAC (G x) = n) →
      ∃ T, T ⊆ˢ S ∧ IsSmallSubsetFilterPositive hAC F k A T ∧ ∃ d, ∀ x, x ∈ˢ T → G x = d) ?_ hn
  intro n hn ih S hS G hG hsize
  by_cases hnzero : n = empty
  · refine ⟨S, Subset.refl _, hS, empty, ?_⟩
    intro x hx
    exact (cardinality_eq_empty_iff hAC).mp ((hsize x hx).trans hnzero)
  have hselect : ∀ x, x ∈ˢ S → ∃ a, a ∈ˢ A ∧ a ∈ˢ G x := by
    intro x hx
    have hne : G x ≠ empty := by
      intro he
      apply hnzero
      have hc := hsize x hx
      rw [he, cardinality_empty] at hc
      exact hc.symm
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
    exact ⟨a, ((mem_smallCardinalSubsets hAC).mp (hS.1 x hx)).1 a
      ((mem_finiteSubsets.mp (hG x hx)).1 a ha), ha⟩
  obtain ⟨q, hq, hqmem⟩ := hAC.select S A (fun x a => a ∈ˢ G x) hselect
  obtain ⟨a, _, hT⟩ := hF.positive_fibre hA hS ⟨hq.1, hq.2.1⟩
    (fun x hx _ => (mem_finiteSubsets.mp (hG x hx)).1 _ (hqmem x hx))
  let T := stationaryFiber q S a
  have hTS : T ⊆ˢ S := sep_subset
  have haG : ∀ x, x ∈ˢ T → a ∈ˢ G x := by
    intro x hx
    have h := hqmem x (hTS x hx)
    rwa [(mem_stationaryFiber.mp hx).2] at h
  let H : V → V := fun x => diff (G x) (sing a)
  have hH : ∀ x, x ∈ˢ T → H x ∈ˢ finiteSubsets x := by
    intro x hx
    have h := mem_finiteSubsets.mp (hG x (hTS x hx))
    exact mem_finiteSubsets.mpr ⟨Subset.trans sep_subset h.1, finiteSet_subset h.2 sep_subset⟩
  have hless : ∀ x, x ∈ˢ T → cardinality hAC (H x) ∈ˢ n := by
    intro x hx
    have hproper : ProperSubset (H x) (G x) := by
      refine ⟨sep_subset, ?_⟩
      intro he
      have haH := he.symm ▸ haG x hx
      exact (mem_diff.mp haH).2 (mem_sing.mpr rfl)
    have hc := finite_properSubset_cardinality_lt hAC
      (mem_finiteSubsets.mp (hG x (hTS x hx))).2 hproper
    rwa [hsize x (hTS x hx)] at hc
  let r := graph T (fun x => cardinality hAC (H x))
  have hr : IsFunctionFrom r T n := graph_isFunctionFrom hless
  obtain ⟨m, hm, hU⟩ := hT.small_range_fibre hF.toIsKappaCompleteFilterOn hr
    (smallSubsets_finite_family_small hAC hk (natural_finiteSet hn))
  let U := stationaryFiber r T m
  have hUT : U ⊆ˢ T := sep_subset
  have hUsize : ∀ x, x ∈ˢ U → cardinality hAC (H x) = m := by
    intro x hx
    have he := (mem_stationaryFiber.mp hx).2
    rwa [show value r x = cardinality hAC (H x) from value_graph_on T _ (hUT x hx)] at he
  obtain ⟨W, hWU, hW, d, hd⟩ := ih m (omega_transitive n m hn hm) hm U hU H
    (fun x hx => hH x (hUT x hx)) hUsize
  refine ⟨W, Subset.trans hWU (Subset.trans hUT hTS), hW, binUnion d (sing a), ?_⟩
  intro x hx
  have hxa := haG x (hUT x (hWU x hx))
  have he : G x = binUnion (H x) (sing a) := by
    apply ext
    intro z
    constructor
    · intro hz
      by_cases heq : z = a
      · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr heq))
      · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hz, fun h => heq (mem_sing.mp h)⟩))
    · intro hz
      rcases mem_binUnion.mp hz with hz | hz
      · exact (mem_diff.mp hz).1
      · exact (mem_sing.mp hz) ▸ hxa
  rwa [hd x hx] at he

/-- **Source:** Jech, Chapter 8, Exercise 8.16, p.104.
**Statement:** A finite-subset-valued selection on a positive family for a fine normal filter is constant on a positive subfamily.
**Proof:** First retain a positive constant-size fibre; induct on that finite size by pressing down one selected element and deleting it, with a further positive size fibre for the smaller values.
**Formalization:** Every choice and size-partition map is internally coded, and the constant output is an actual finite subset of A. -/
theorem exercise_8_16 (hAC : AxiomOfChoice V) {F k A S g : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hF : IsNormalSmallSubsetFilterOn hAC F k A)
    (hS : IsSmallSubsetFilterPositive hAC F k A S) (_hg : IsFunctionOn g S)
    (hvalues : ∀ x, x ∈ˢ S → value g x ∈ˢ finiteSubsets x) :
    ∃ T, T ⊆ˢ S ∧ IsSmallSubsetFilterPositive hAC F k A T ∧
      ∃ d, d ∈ˢ finiteSubsets A ∧ ∀ x, x ∈ˢ T → value g x = d := by
  have hA : ∃ a, a ∈ˢ A := by
    obtain ⟨j, hj⟩ := hlarge
    exact ⟨value j empty, function_value_mem hj.1 (hk.2.1 _ empty_mem_omega)⟩
  let r := graph S (fun x => cardinality hAC (value g x))
  have hr : IsFunctionFrom r S omega := graph_isFunctionFrom (fun x hx =>
    (finiteSet_iff_cardinality_mem_omega hAC).mp (mem_finiteSubsets.mp (hvalues x hx)).2)
  have hwsmall : CardinalLT (omega : V) k :=
    ⟨cardinalLE_of_subset (hk.1.ordinal.subset_of_mem hu), fun he => hk.1.2 _ hu he.symm⟩
  obtain ⟨n, hn, hT⟩ := hS.small_range_fibre hF.toIsKappaCompleteFilterOn hr hwsmall
  let T := stationaryFiber r S n
  have hTS : T ⊆ˢ S := sep_subset
  have hsize : ∀ x, x ∈ˢ T → cardinality hAC (value g x) = n := by
    intro x hx
    have he := (mem_stationaryFiber.mp hx).2
    rwa [show value r x = cardinality hAC (value g x) from value_graph_on S _ (hTS x hx)] at he
  obtain ⟨U, hUT, hU, d, hd⟩ := finitePositive_constant_size hF hk hA hn T hT (value g)
    (fun x hx => hvalues x (hTS x hx)) hsize
  refine ⟨U, Subset.trans hUT hTS, hU, d, ?_, hd⟩
  obtain ⟨x, hx⟩ := hU.inhabited hF.toIsFilterOn
  have hxS := hTS x (hUT x hx)
  have hv := mem_finiteSubsets.mp (hvalues x hxS)
  rw [hd x hx] at hv
  exact mem_finiteSubsets.mpr
    ⟨Subset.trans hv.1 ((mem_smallCardinalSubsets hAC).mp (hS.1 x hxS)).1, hv.2⟩

/-!
## Exercise 8.17: every fine normal filter contains the clubs

**Statement.** Every fine normal $\kappa$-complete filter on
$P_\kappa(A)$ contains every closed unbounded family.

<details class="proof" markdown="1">
<summary>Solution from the finite-support basis</summary>

It suffices to show that every closure-point club $C_f$ belongs
to the filter. Otherwise its complement is positive. At each
point $x$ in that complement choose a finite support
$e_x\subseteq x$ witnessing failure of closure:
$f(e_x)\not\subseteq x$.

Exercise 8.16 makes $e_x$ a fixed finite set $e$ on a positive
subfamily. But $f(e)$ is small, and the cone requiring all of
$f(e)$ is a filter member. It must meet that positive family,
contradicting the chosen closure failure. Thus $C_f$ belongs
to the filter, and Lemma 8.26 gives the conclusion for every club.

Consequently the generalized club filter is the least fine
normal filter with the source's completeness convention.

</details>
-/

/-- **Source:** Jech, Chapter 8, closure-point step in Exercise 8.17, p.104.
**Statement:** Every fine normal filter contains the closure points of each finite-support small-valued operation.
**Proof:** Choose a failing finite support on the positive complement, make that support constant using Exercise 8.16, and meet the cone above its small operation value.
**Formalization:** The failure selector is an actual graph into finiteSubsets A, and every positive-family and cone condition uses the same P_kappa(A) carrier. -/
theorem IsNormalSmallSubsetFilterOn.closurePoints_mem {hAC : AxiomOfChoice V} {F k A f : V}
    (hF : IsNormalSmallSubsetFilterOn hAC F k A) (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hf : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k)) :
    smallSubsetClosurePoints hAC k A f ∈ˢ F := by
  classical
  apply Classical.byContradiction
  intro hn
  let P := smallCardinalSubsets hAC A k
  let S := diff P (smallSubsetClosurePoints hAC k A f)
  have hS : IsSmallSubsetFilterPositive hAC F k A S := by
    refine ⟨sep_subset, ?_⟩
    intro hc
    rw [show diff P S = smallSubsetClosurePoints hAC k A f from relativeComplement_involution sep_subset] at hc
    exact hn hc
  have hex : ∀ x, x ∈ˢ S → ∃ e, e ∈ˢ finiteSubsets A ∧ e ∈ˢ finiteSubsets x ∧ ¬ value f e ⊆ˢ x := by
    intro x hx
    have hx' := mem_diff.mp hx
    apply Classical.byContradiction
    intro hnone
    apply hx'.2
    refine (mem_smallSubsetClosurePoints hAC).mpr ⟨hx'.1, ?_⟩
    intro e he
    apply Classical.byContradiction
    intro hbad
    have he' := mem_finiteSubsets.mp he
    exact hnone ⟨e, mem_finiteSubsets.mpr
      ⟨Subset.trans he'.1 ((mem_smallCardinalSubsets hAC).mp hx'.1).1, he'.2⟩, he, hbad⟩
  obtain ⟨g, hg, hbad⟩ := hAC.select S (finiteSubsets A)
    (fun x e => e ∈ˢ finiteSubsets x ∧ ¬ value f e ⊆ˢ x) hex
  obtain ⟨T, hTS, hT, e, heA, he⟩ := exercise_8_16 hAC hk hu hlarge hF hS
    ⟨hg.1, hg.2.1⟩ (fun x hx => (hbad x hx).1)
  obtain ⟨x, hxT, hxcone⟩ := hT.meets hF.toIsFilterOn
    (hF.cone_mem hk.1 (function_value_mem hf heA))
  have hfail := (hbad x (hTS x hxT)).2
  rw [he x hxT] at hfail
  exact hfail ((mem_smallSubsetCone hAC).mp hxcone).2

/-- **Source:** Jech, Chapter 8, Exercise 8.17, p.104.
**Statement:** Every fine normal k-complete filter on P_kappa(A) contains every club.
**Proof:** Refine the club to a finite-support closure-point club, prove that closure-point family is a filter member, and use upward closure.
**Formalization:** Consumes the actual basis theorem rather than assuming club membership as part of normality. -/
theorem exercise_8_17 (hAC : AxiomOfChoice V) {F k A C : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hF : IsNormalSmallSubsetFilterOn hAC F k A) (hC : IsClubOnSmallSubsets hAC k A C) : C ∈ˢ F := by
  obtain ⟨f, hf, hfC, _⟩ := lemma_8_26 hAC hk hu hlarge hC
  exact hF.upwards (hF.closurePoints_mem hk hu hlarge hf) hC.subset hfC

/-- **Source:** Jech, Chapter 8, leastness consequence of Exercise 8.17, p.104.
**Statement:** The generalized club filter is included in every fine normal k-complete filter on the same space.
**Proof:** Each club-filter member contains a club; Exercise 8.17 puts that club in the normal filter, and upward closure gives the member.
**Formalization:** Gives inclusion of the two actual filter-family sets. -/
theorem smallSubsetClubFilter_le_normal (hAC : AxiomOfChoice V) {F k A : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hF : IsNormalSmallSubsetFilterOn hAC F k A) : smallSubsetClubFilter hAC k A ⊆ˢ F := by
  intro X hX
  obtain ⟨hXP, C, hC, hCX⟩ := (mem_smallSubsetClubFilter hAC).mp hX
  exact hF.upwards (exercise_8_17 hAC hk hu hlarge hF hC) hXP hCX

end Jech.Chapter08
