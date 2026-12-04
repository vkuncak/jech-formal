import Jech.Chapter04.CantorSpace
import Jech.Chapter04.DyadicCylinderWeightsBridge
import Jech.Chapter10.AtomlessDivisibility
import Jech.Chapter10.MeasurePushforwards

/-!
# The Cantor-space measure from exact halving

Start with the whole carrier. At each node choose a subpart of exactly half
the mass and use its relative complement as the other child. In the printed
display on p.131 the last factor is the mass of a child. Both child masses
are one half of the **parent** mass. This makes the mass at a finite node of
length $n$ exactly $2^{-n}$.

<details class="proof" markdown="1">
<summary>Proof of the cylinder masses and null fibres</summary>

A point determines its branch by taking the unique half containing it at
each successive stage. A finite cylinder pulls back to exactly the set at
its corresponding node, by induction on the length of the prefix. A point
fibre lies in all of its finite prefix cells, whose masses tend to zero.
The pushforward of the original measure is therefore a nontrivial measure
on the full power set of Cantor space with the advertised cylinder masses.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private def IsExactHalf (m A C : V) : Prop := C ⊆ˢ A ∧
  value m C = realMul (dyadicOrdinalRadius empty) (value m A) ∧
  value m (diff A C) = realMul (dyadicOrdinalRadius empty) (value m A)

private noncomputable def chooseHalf (m A : V) : V := by
  classical
  exact if h : ∃ C, IsExactHalf m A C then Classical.choose h else empty

private theorem chooseHalf_spec (hAC : AxiomOfChoice V) {m S A : V}
    (hm : IsAtomlessMeasure m S) (hA : A ⊆ˢ S) : IsExactHalf m A (chooseHalf m A) := by
  classical
  have h : ∃ C, IsExactHalf m A C := atomless_exact_halves hAC hm hA
  rw [chooseHalf, dite_eq_left h]
  exact Classical.choose_spec h

private noncomputable def halfSide (m A d : V) : V := by
  classical
  exact if d = empty then chooseHalf m A else diff A (chooseHalf m A)

private noncomputable def halfCellRule (m S s h : V) : V := by
  classical
  exact if dom h = empty then S else halfSide m (value h (sUnion (dom h))) (value s (sUnion (dom h)))

private noncomputable def halfCellAt (m S s n : V) : V := ordinalRecursion (halfCellRule m S s) n

private theorem halfCellAt_zero (m S s : V) : halfCellAt m S s empty = S := by
  classical
  rw [halfCellAt, ordinalRecursion_equation _ ordinal_empty, halfCellRule, dom_graph, ite_eq_left rfl]

private theorem halfCellAt_succ (m S s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    halfCellAt m S s (vsucc n) = halfSide m (halfCellAt m S s n) (value s n) := by
  classical
  have ho := ordinal_natural hn
  rw [halfCellAt, ordinalRecursion_equation _ ho.succ, halfCellRule, dom_graph, ite_eq_right (vsucc_ne_empty n),
    ho.union_succ, value_graph_on _ _ (self_mem_vsucc n)]
  rfl

private theorem halfCellAt_congr (m S : V) {s t n : V} (hn : n ∈ˢ (omega : V))
    (he : ∀ i, i ∈ˢ n → value s i = value t i) : halfCellAt m S s n = halfCellAt m S t n := by
  apply natural_induction (fun n => (∀ i, i ∈ˢ n → value s i = value t i) →
    halfCellAt m S s n = halfCellAt m S t n) _ _ hn he
  · intro _
    rw [halfCellAt_zero, halfCellAt_zero]
  · intro i hi ih he
    rw [halfCellAt_succ _ _ _ hi, halfCellAt_succ _ _ _ hi,
      ih (fun j hj => he j (mem_vsucc.mpr (Or.inl hj))), he i (self_mem_vsucc i)]

private theorem halfSide_subset (hAC : AxiomOfChoice V) {m S A : V} (hm : IsAtomlessMeasure m S)
    (hA : A ⊆ˢ S) (d : V) : halfSide m A d ⊆ˢ A := by
  classical
  by_cases hd : d = empty
  · rw [halfSide, ite_eq_left hd]
    exact (chooseHalf_spec hAC hm hA).1
  · rw [halfSide, ite_eq_right hd]
    exact sep_subset

private theorem halfCellAt_properties (hAC : AxiomOfChoice V) {m S : V}
    (hm : IsAtomlessMeasure m S) (s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    halfCellAt m S s n ⊆ˢ S ∧ value m (halfCellAt m S s n) = dyadicCylinderCut n := by
  apply natural_induction (fun n => halfCellAt m S s n ⊆ˢ S ∧
      value m (halfCellAt m S s n) = dyadicCylinderCut n) _ _ hn
  · rw [halfCellAt_zero, dyadicCylinderCut_zero]
    exact ⟨Subset.refl _, hm.toIsNontrivialMeasure.whole_eq⟩
  · intro i hi ih
    classical
    rw [halfCellAt_succ _ _ _ hi]
    refine ⟨Subset.trans (halfSide_subset hAC hm ih.1 _) ih.1, ?_⟩
    have h := chooseHalf_spec hAC hm ih.1
    have hhalf : value m (halfSide m (halfCellAt m S s i) (value s i)) =
        realMul (dyadicOrdinalRadius empty) (value m (halfCellAt m S s i)) := by
      by_cases hd : value s i = empty
      · rw [halfSide, ite_eq_left hd]
        exact h.2.1
      · rw [halfSide, ite_eq_right hd]
        exact h.2.2
    rw [hhalf, ih.2, realMul_comm (dyadicOrdinalRadius_mem empty_mem_omega) (dyadicCylinderCut_mem hi),
      ← dyadicCylinderCut_succ (empty : V), dyadicCylinderCut_mul hi (vsucc_mem_omega empty_mem_omega),
      ordinalAdd_succ _ ordinal_empty, ordinalAdd_zero]

/-- **Source:** Jech, Chapter 10, the exact binary halving tree, p.131.
**Definition:** The halving tree is the graph assigning each finite binary sequence the corresponding cell reached by its successive bits.
**Rationale:** The immediate children are the chosen half and the relative complement.
**Formalization:** The tree is on actual internal finite function graphs and stores the corresponding carrier subsets. -/
noncomputable def exactHalvingTree (m S : V) : V :=
  graph (finiteSequences (vsucc (vsucc empty))) (fun s => halfCellAt m S s (dom s))

/-- **Source:** Jech, Chapter 10, the exact binary halving tree, p.131.
**Statement:** Each cell of the halving tree lies in the carrier and has the dyadic mass specified by its prefix length.
**Proof:** At each successor use the exact halves, and identify the product with the next dyadic cut.
**Formalization:** The graph domain is the full internal finite binary tree. -/
theorem exactHalvingTree_cell (hAC : AxiomOfChoice V) {m S s : V}
    (hm : IsAtomlessMeasure m S) (hs : s ∈ˢ finiteSequences (vsucc (vsucc empty))) :
    value (exactHalvingTree m S) s ⊆ˢ S ∧
      value m (value (exactHalvingTree m S) s) = dyadicCylinderCut (dom s) := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hs
  rw [exactHalvingTree, value_graph_on _ _ hs]
  exact halfCellAt_properties hAC hm s (hf.2.1.symm ▸ hn)

private noncomputable def halfBitRule (m S x h : V) : V := by
  classical
  exact if x ∈ˢ chooseHalf m (halfCellAt m S h (dom h)) then empty else vsucc empty

private noncomputable def halfBit (m S x n : V) : V := ordinalRecursion (halfBitRule m S x) n

private noncomputable def halfPath (m S x : V) : V := graph omega (halfBit m S x)

private theorem halfPath_mem (m S x : V) : halfPath m S x ∈ˢ (cantorSpace : V) := by
  classical
  apply mem_cantorSpace.mpr
  apply graph_isFunctionFrom
  intro n hn
  rw [halfBit, ordinalRecursion_equation _ (ordinal_natural hn), halfBitRule]
  split
  · exact mem_two_iff.mpr (Or.inl rfl)
  · exact mem_two_iff.mpr (Or.inr rfl)

private theorem halfPath_value (m S x : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    (by
      classical
      exact value (halfPath m S x) n = if x ∈ˢ chooseHalf m (halfCellAt m S (halfPath m S x) n)
        then empty else vsucc empty) := by
  classical
  rw [halfPath, value_graph_on _ _ hn, halfBit, ordinalRecursion_equation _ (ordinal_natural hn),
    halfBitRule, dom_graph]
  congr 3
  apply halfCellAt_congr m S hn
  intro i hi
  rw [value_graph_on _ _ hi, value_graph_on _ _ ((ordinal_omega (V := V)).subset_of_mem hn i hi)]
  rfl

private theorem halfPath_mem_cell {m S x n : V} (hx : x ∈ˢ S) (hn : n ∈ˢ (omega : V)) :
    x ∈ˢ halfCellAt m S (halfPath m S x) n := by
  classical
  apply natural_induction (fun n => x ∈ˢ halfCellAt m S (halfPath m S x) n) _ _ hn
  · rw [halfCellAt_zero]
    exact hx
  · intro i hi ih
    rw [halfCellAt_succ _ _ _ hi, halfPath_value m S x hi]
    by_cases hp : x ∈ˢ chooseHalf m (halfCellAt m S (halfPath m S x) i)
    · rw [ite_eq_left hp, halfSide, ite_eq_left rfl]
      exact hp
    · rw [ite_eq_right hp, halfSide, ite_eq_right (vsucc_ne_empty empty)]
      exact mem_diff.mpr ⟨ih, hp⟩

private theorem halfCellAt_path_agreement (hAC : AxiomOfChoice V) {m S x s n : V}
    (hm : IsAtomlessMeasure m S) (hn : n ∈ˢ (omega : V))
    (hbits : ∀ i, i ∈ˢ n → value s i ∈ˢ vsucc (vsucc empty))
    (hx : x ∈ˢ halfCellAt m S s n) : ∀ i, i ∈ˢ n → value s i = value (halfPath m S x) i := by
  classical
  apply natural_induction (fun n => (∀ i, i ∈ˢ n → value s i ∈ˢ vsucc (vsucc empty)) →
    x ∈ˢ halfCellAt m S s n → ∀ i, i ∈ˢ n → value s i = value (halfPath m S x) i) _ _ hn hbits hx
  · intro _ _ i hi
    exact (not_mem_empty i hi).elim
  · intro j hj ih hbits hx i hi
    rw [halfCellAt_succ _ _ _ hj] at hx
    have hh := halfSide_subset hAC hm (halfCellAt_properties hAC hm s hj).1 (value s j)
    have hp := ih (fun i hi => hbits i (mem_vsucc.mpr (Or.inl hi))) (hh x hx)
    rcases mem_vsucc.mp hi with hi | heIndex
    · exact hp i hi
    subst i
    rw [halfPath_value m S x hj, ← halfCellAt_congr m S hj hp]
    rcases mem_two_iff.mp (hbits j (self_mem_vsucc j)) with he | he
    · rw [he, halfSide, ite_eq_left rfl] at hx
      rw [he, ite_eq_left hx]
    · rw [he, halfSide, ite_eq_right (vsucc_ne_empty empty)] at hx
      rw [he, ite_eq_right (mem_diff.mp hx).2]

/-- **Source:** Jech, Chapter 10, branch labels in the exact binary splitting construction, p.131.
**Definition:** Send each carrier point to the binary sequence of halves containing it.
**Rationale:** The label records every finite cell that contains the point.
**Formalization:** The label is an internal graph whose bit rule uses its earlier actual graph. -/
noncomputable def halvingBranchMap (m S : V) : V := graph S (halfPath m S)

/-- **Source:** Jech, Chapter 10, the pushforward along binary branches, p.131.
**Statement:** The branch label map is a function into Cantor space and a finite cylinder pulls back to its halving cell exactly.
**Proof:** Membership forces each bit of the cell's prefix to agree with the label. Conversely, agreeing bits give identical cells, and the branch stays in its cells.
**Formalization:** Surjectivity is unnecessary because every target singleton is shown to have null fibre. -/
theorem halvingBranchMap_cylinder (hAC : AxiomOfChoice V) {m S : V} (hm : IsAtomlessMeasure m S) :
    IsFunctionFrom (halvingBranchMap m S) S cantorSpace ∧
      ∀ s, s ∈ˢ finiteSequences (vsucc (vsucc empty)) →
        inverseImage (halvingBranchMap m S) (cantorCylinder s) = value (exactHalvingTree m S) s := by
  have hf : IsFunctionFrom (halvingBranchMap m S) S cantorSpace :=
    graph_isFunctionFrom (fun x _ => halfPath_mem m S x)
  refine ⟨hf, ?_⟩
  intro s hs
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  have hdom : dom s ∈ˢ (omega : V) := hsn.2.1.symm ▸ hn
  rw [exactHalvingTree, value_graph_on _ _ hs]
  apply ext
  intro x
  rw [mem_inverseImage_iff_value hf.1, hf.2.1]
  constructor
  · rintro ⟨hx, hv⟩
    rw [show value (halvingBranchMap m S) x = halfPath m S x from value_graph_on _ _ hx] at hv
    have hsub := (mem_cantorCylinder.mp hv).2
    have he := ((function_subset_iff hsn.1 (mem_cantorSpace.mp (halfPath_mem m S x)).1).mp hsub).2
    rw [halfCellAt_congr m S hdom he]
    exact halfPath_mem_cell hx hdom
  · intro hx
    have hxS := (halfCellAt_properties hAC hm s hdom).1 x hx
    refine ⟨hxS, ?_⟩
    rw [show value (halvingBranchMap m S) x = halfPath m S x from value_graph_on _ _ hxS]
    apply mem_cantorCylinder.mpr
    refine ⟨halfPath_mem m S x, (function_subset_iff hsn.1
      (mem_cantorSpace.mp (halfPath_mem m S x)).1).mpr ⟨?_, ?_⟩⟩
    · rw [(mem_cantorSpace.mp (halfPath_mem m S x)).2.1]
      exact (ordinal_omega (V := V)).subset_of_mem hdom
    · exact halfCellAt_path_agreement hAC hm hdom
        (fun i hi => function_value_mem hsn (hsn.2.1 ▸ hi)) hx

/-- **Source:** Jech, Chapter 10, the corrected exact split equation on p.131.
**Statement:** A cell is the disjoint union of its two children, and each child has half the parent mass.
**Proof:** Appending a bit preserves the prior cell and selects the corresponding half; exact halving identifies both child masses.
**Formalization:** States the laws for actual values of the tree graph at the two appended internal sequences. -/
theorem exactHalvingTree_children (hAC : AxiomOfChoice V) {m S s : V}
    (hm : IsAtomlessMeasure m S) (hs : s ∈ˢ finiteSequences (vsucc (vsucc empty))) :
    let A := value (exactHalvingTree m S) s
    let C := value (exactHalvingTree m S) (sequenceAppend s (dom s) empty)
    let D := value (exactHalvingTree m S) (sequenceAppend s (dom s) (vsucc empty))
    binUnion C D = A ∧ DisjointSets C D ∧
      value m C = realMul (dyadicOrdinalRadius empty) (value m A) ∧
      value m D = realMul (dyadicOrdinalRadius empty) (value m A) := by
  classical
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hs
  have hdom : dom s ∈ˢ (omega : V) := hf.2.1.symm ▸ hn
  have hseq : IsSequence s (dom s) := ⟨ordinal_natural hdom, hf.1, rfl⟩
  let A := halfCellAt m S s (dom s)
  have heq : ∀ d, d ∈ˢ vsucc (vsucc empty) →
      value (exactHalvingTree m S) (sequenceAppend s (dom s) d) = halfSide m A d := by
    intro d hd
    have hd' : sequenceAppend s (dom s) d ∈ˢ finiteSequences (vsucc (vsucc empty)) :=
      binarySequence_append hs hd
    rw [exactHalvingTree, value_graph_on _ _ hd', (hseq.append d).2.2,
      halfCellAt_succ _ _ _ hdom, value_sequenceAppend_last hseq,
      halfCellAt_congr m S hdom (fun i hi => value_sequenceAppend_of_mem hseq d hi)]
  dsimp only
  rw [heq empty (mem_two_iff.mpr (Or.inl rfl)), heq (vsucc empty) (mem_two_iff.mpr (Or.inr rfl)),
    exactHalvingTree, value_graph_on _ _ hs]
  change binUnion (halfSide m A empty) (halfSide m A (vsucc empty)) = A ∧ _
  rw [halfSide, ite_eq_left rfl, halfSide, ite_eq_right (vsucc_ne_empty empty)]
  have hf := chooseHalf_spec hAC hm (halfCellAt_properties hAC hm s hdom).1
  refine ⟨?_, (fun x hx hy => (mem_diff.mp hy).2 hx), hf.2.1, hf.2.2⟩
  apply ext
  intro x
  rw [mem_binUnion, mem_diff]
  exact ⟨fun h => h.elim (hf.1 x) And.left, fun hx => (Classical.em (x ∈ˢ chooseHalf m A)).elim Or.inl
    (fun hn => Or.inr ⟨hx, hn⟩)⟩

private theorem halvingBranchMap_null (hAC : AxiomOfChoice V) {m S f : V}
    (hm : IsAtomlessMeasure m S) (hf : f ∈ˢ (cantorSpace : V)) :
    value m (inverseImage (halvingBranchMap m S) (sing f)) = realZero := by
  have hmap := halvingBranchMap_cylinder hAC hm
  let A := inverseImage (halvingBranchMap m S) (sing f)
  have hA : A ⊆ˢ S := preimage_subset hmap.1 (sing f)
  have hr := probability_value_real hm.toIsNontrivialMeasure.probability (mem_power.mpr hA)
  apply Classical.byContradiction
  intro hne
  have hpos : RealLT realZero (value m A) :=
    ⟨(probability_value_bounds hm.toIsNontrivialMeasure.probability (mem_power.mpr hA)).1,
      fun he => hne he.symm⟩
  obtain ⟨j, hj, hsmall⟩ := dyadicOrdinalRadius_small hr hpos
  let n := vsucc j
  let s := restrict f n
  have hn := vsucc_mem_omega hj
  have hff := mem_cantorSpace.mp hf
  have hseq : IsSequence f omega := ⟨ordinal_omega, hff.1, hff.2.1⟩
  have hsseq := hseq.restrict hn
  have hs : s ∈ˢ finiteSequences (vsucc (vsucc empty)) := by
    refine mem_finiteSequences.mpr ⟨n, hn, hsseq.2.1, hsseq.2.2, ?_⟩
    intro y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    exact hff.2.2 y (mem_ran.mpr ⟨i, restrict_subset _ _ _ hi⟩)
  have hi : A ⊆ˢ inverseImage (halvingBranchMap m S) (cantorCylinder s) := by
    intro x hx
    have hh := (mem_inverseImage_iff_value hmap.1.1).mp hx
    exact (mem_inverseImage_iff_value hmap.1.1).mpr ⟨hh.1,
      (mem_sing.mp hh.2).symm ▸ mem_cantorCylinder.mpr ⟨hf, restrict_subset f n⟩⟩
  rw [hmap.2 s hs] at hi
  have hle := measure_monotone hm.toIsNontrivialMeasure.toIsMeasureOn (mem_power.mpr hA)
    (mem_power.mpr (exactHalvingTree_cell hAC hm hs).1) hi
  rw [(exactHalvingTree_cell hAC hm hs).2, hsseq.2.2, dyadicCylinderCut_succ] at hle
  exact hsmall.2 (Subset.antisymm hsmall.1 hle)

/-- **Source:** Jech, Chapter 10, the atomless-measure construction on Cantor space, p.131.
**Statement:** An atomless measure induces a nontrivial measure on all subsets of Cantor space, with the exact dyadic masses on finite cylinders.
**Proof:** Push forward by the branch-label map. Every point fibre is null, and each cylinder pulls back to its cell.
**Formalization:** The witness is the actual measure pushforward of the explicit internal halving tree. -/
theorem exists_fairCantor_measure (hAC : AxiomOfChoice V) {m S : V} (hm : IsAtomlessMeasure m S) :
    ∃ nu, IsNontrivialMeasure nu (cantorSpace : V) ∧
      ∀ s, s ∈ˢ finiteSequences (vsucc (vsucc empty)) → value nu (cantorCylinder s) = dyadicCylinderCut (dom s) := by
  have hmap := halvingBranchMap_cylinder hAC hm
  refine ⟨measurePushforward m (halvingBranchMap m S) cantorSpace,
    (measurePushforward_nontrivial_iff hm.toIsNontrivialMeasure.probability hmap.1).mpr
      (fun _ hf => halvingBranchMap_null hAC hm hf), ?_⟩
  intro s hs
  rw [measurePushforward_value (fun _ hf => (mem_cantorCylinder.mp hf).1), hmap.2 s hs]
  exact (exactHalvingTree_cell hAC hm hs).2

end Jech.Chapter10
