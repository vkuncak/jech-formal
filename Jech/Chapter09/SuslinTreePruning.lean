import Jech.Chapter09.LargeTreeCones
import Jech.Chapter09.KurepaTraceFamilies
import Jech.Chapter05.FiniteLeast

/-!
# Pruning a Suslin tree

We retain just the nodes with uncountable strict upper cones. Every
predecessor of a retained node is retained, since its cone contains the
retained node's cone. The height of a retained node is therefore unchanged.

<details class="proof" markdown="1">
<summary>Existence of retained extensions and of infinite splitting levels</summary>

The original levels are countable antichains. There are $\omega_1$ levels,
so the whole tree has cardinality $\aleph_1$. For any full-sized cone,
remove the countable bounded initial levels. Assign the remaining nodes
their ancestor on the prescribed level. The countably many fibres cannot
all be countable. The node on that level with an uncountable fibre is
a retained extension.

For a retained node $x$, take a maximal branch through it in the pruned
tree. The branch is countable, so choose a level above all its nodes.
There are infinitely many extensions of $x$ on the chosen level.
Otherwise, each of the finitely many such extensions is incompatible
with some branch member by maximality. Choose those finitely many branch
members and take an upper bound of them and $x$ in the branch. An extension
of that upper bound to the chosen level cannot be one of the finitely
many candidates, a contradiction.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem suslin_omega_mem_omegaOne : (omega : V) ∈ˢ hartogs omega :=
  cardinalSuccessor_gt ordinal_omega

/-- **Source:** Jech, Chapter 9, the countable levels in Lemmas 9.13–9.14,
pp.115–116. **Statement:** Every countable family of countable ordinals
has a strict ordinal bound below omega one.
**Proof:** Regularity bounds the union below omega one, and its successor
strictly bounds each family member.
**Formalization:** The witness is the successor of the internal union. -/
theorem omegaOne_countable_strict_bound (hAC : AxiomOfChoice V) {A : V}
    (hA : A ⊆ˢ hartogs omega) (hc : AtMostCountable A) :
    ∃ b, b ∈ˢ hartogs omega ∧ ∀ a, a ∈ˢ A → a ∈ˢ b := by
  have hr := cardinalSuccessor_regular hAC (omega_isCardinal (V := V)) (Subset.refl omega)
  have hl : IsLimitOrdinal (hartogs (omega : V)) :=
    infinite_cardinal_isLimit hr.1 ((ordinal_infinite_iff_omega_subset hr.1.ordinal).mpr hr.2.1)
  have hlt : CardinalLT A (cofinality (hartogs (omega : V))) := by
    rw [show cofinality (hartogs (omega : V)) = hartogs omega from hr.2.2]
    exact cardinalLT_of_ordinal_bound (hartogs_cardinal omega) suslin_omega_mem_omegaOne hc.cardinalLE
  have hbu := (small_subset_bounded hl (ne_empty_of_mem suslin_omega_mem_omegaOne) hA hlt).2
  refine ⟨vsucc (sUnion A), hl.succ_mem hbu, ?_⟩
  intro a ha
  exact mem_vsucc.mpr (((hr.1.ordinal.mem (hA _ ha)).subset_iff
    (hr.1.ordinal.mem hbu)).mp (subset_union_of_mem ha) |>.elim Or.inr Or.inl)

private theorem suslin_level_small {r : V → V → Prop} {T a : V}
    (hT : IsSuslinTreeOn r T) : CardinalLT (treeLevel r T a) (hartogs omega) :=
  cardinalLT_of_ordinal_bound (hartogs_cardinal omega) suslin_omega_mem_omegaOne
    (hT.antichains _ (treeLevel_antichain hT.toIsTreeOn)).cardinalLE

/-- **Source:** Jech, Chapter 9, pruning in Lemma 9.13, p.115.
**Definition:** Keep the nodes with upper cones of cardinality aleph one.
**Rationale:** Nodes with countable upper cones cannot contribute to the
unbounded extension property.
**Formalization:** Reuse the internal large-cone carrier from the partition
proof, at the regular cardinal omega one. -/
noncomputable def suslinPrunedTree (r : V → V → Prop) (T : V) : V :=
  largeTreeCones r T T (hartogs omega)

private theorem pruned_downward {r : V → V → Prop} {T x y : V}
    (hT : IsTreeOn r T) (hsize : CardinalLE T (hartogs omega))
    (hx : x ∈ˢ suslinPrunedTree r T) (hy : y ∈ˢ T) (hyx : r y x) :
    y ∈ˢ suslinPrunedTree r T := by
  obtain ⟨hxT, hxCone⟩ := mem_sep.mp hx
  have hsub : treeSuccessorsIn r T x ⊆ˢ treeSuccessorsIn r T y := by
    intro z hz
    obtain ⟨hzT, hxz⟩ := mem_sep.mp hz
    exact mem_sep.mpr ⟨hzT, hT.trans hy hxT hzT hyx hxz⟩
  have hcard : CardinalLE (treeSuccessorsIn r T y) (hartogs omega) :=
    (cardinalLE_of_subset sep_subset).trans hsize
  exact mem_sep.mpr ⟨hy, cantor_bernstein hcard (hxCone.symm.cardinalLE.trans
    (cardinalLE_of_subset hsub))⟩

private theorem suslin_full_size (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hT : IsSuslinTreeOn r T) : EquinumerousSets T (hartogs omega) := by
  apply cantor_bernstein
    (countable_levels_cardinalLE_omegaOne hAC hT.height
      (fun _ => hT.antichains _ (treeLevel_antichain hT.toIsTreeOn)))
  have he : image (nodeHeight r T) T = hartogs omega :=
    (treeHeight_eq_image hT.toIsTreeOn).symm.trans hT.height
  rw [← he]
  exact (cardinality_le_iff hAC).mp (cardinality_image_le hAC T (nodeHeight r T))

/-- **Source:** Jech, Chapter 9, pruning in Lemma 9.13, p.115.
**Statement:** The retained tree is downward closed, meets every original
level, and each of its nodes has a retained strict extension on every
higher original level.
**Proof:** Use the full-cone fibre theorem on the original carrier and on
each retained node's upper cone. Cone inclusion preserves retention
under predecessors.
**Formalization:** The heights in the conclusion are those in the original
tree, and downward closure makes them unchanged by restriction. -/
theorem suslinPrunedTree_properties (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T : V} (hT : IsSuslinTreeOn r T) :
    IsDownwardClosedOn r T (suslinPrunedTree r T) ∧
      (∀ a, a ∈ˢ hartogs omega → ∃ x, x ∈ˢ suslinPrunedTree r T ∧ nodeHeight r T x = a) ∧
      ∀ x, x ∈ˢ suslinPrunedTree r T → ∀ a, a ∈ˢ hartogs omega → nodeHeight r T x ∈ˢ a →
        ∃ y, y ∈ˢ suslinPrunedTree r T ∧ nodeHeight r T y = a ∧ r x y := by
  have hk := cardinalSuccessor_regular hAC (omega_isCardinal (V := V)) (Subset.refl omega)
  have hsize := suslin_full_size hAC hT
  refine ⟨⟨sep_subset, fun _ hx _ hy hyx => pruned_downward hT.toIsTreeOn hsize.cardinalLE hx hy hyx⟩,
    ?_, ?_⟩
  · intro a ha
    exact largeTreeCones_meets_level hAC hk suslin_omega_mem_omegaOne hT.toIsTreeOn
      (Subset.refl T) hsize (fun _ _ => suslin_level_small hT) ha
  · intro x hx a ha hlt
    obtain ⟨hxT, hxCone⟩ := mem_sep.mp hx
    let H := treeSuccessorsIn r T x
    obtain ⟨y, hy, hya⟩ := largeTreeCones_meets_level hAC hk suslin_omega_mem_omegaOne
      hT.toIsTreeOn (show H ⊆ˢ T from sep_subset) hxCone (fun _ _ => suslin_level_small hT) ha
    obtain ⟨hyT, hyCone⟩ := mem_sep.mp hy
    have hsub : treeSuccessorsIn r H y ⊆ˢ treeSuccessorsIn r T y := by
      intro z hz
      exact mem_sep.mpr ⟨(mem_sep.mp (mem_sep.mp hz).1).1, (mem_sep.mp hz).2⟩
    have hy' : y ∈ˢ suslinPrunedTree r T := mem_sep.mpr ⟨hyT, cantor_bernstein
      ((cardinalLE_of_subset sep_subset).trans hsize.cardinalLE)
      (hyCone.symm.cardinalLE.trans (cardinalLE_of_subset hsub))⟩
    obtain ⟨e, hE⟩ := hyCone
    let z : V := value (inverse e) empty
    have hz := function_value_mem (inverse_isBijectionFrom hE).1
      ((hartogs_ordinal omega).transitive _ _ suslin_omega_mem_omegaOne empty_mem_omega)
    change z ∈ˢ treeSuccessorsIn r H y at hz
    have hzH := (mem_sep.mp hz).1
    have hzT := (mem_sep.mp hzH).1
    have hxz := (mem_sep.mp hzH).2
    have hyz := (mem_sep.mp hz).2
    have hc := (hT.predecessors z hzT).trichotomy
      (mem_initialSegment.mpr ⟨hxT, hxz⟩) (mem_initialSegment.mpr ⟨hyT, hyz⟩)
    have hh : nodeHeight r T x ∈ˢ nodeHeight r T y := hya.symm ▸ hlt
    rcases hc with hxy | he | hyx
    · exact ⟨y, hy', hya, hxy⟩
    · subst y
      exact ((nodeHeight_ordinal hT.toIsTreeOn hxT).not_mem_self hh).elim
    · exact ((nodeHeight_ordinal hT.toIsTreeOn hxT).not_mem_self
        ((nodeHeight_ordinal hT.toIsTreeOn hxT).transitive _ _
          (nodeHeight_lt hT.toIsTreeOn hyT hxT hyx) hh)).elim

private theorem branch_incomparable {r : V → V → Prop} {T B y : V}
    (hT : IsTreeOn r T) (hB : IsBranchOn r T B) (hy : y ∈ˢ T) (hyB : ¬ y ∈ˢ B) :
    ∃ t, t ∈ˢ B ∧ ¬ r t y ∧ ¬ r y t := by
  classical
  by_cases h : ∃ t, t ∈ˢ B ∧ ¬ r t y ∧ ¬ r y t
  · exact h
  · have hcomp : ∀ t, t ∈ˢ B → r t y ∨ t = y ∨ r y t := by
      intro t ht
      by_cases hty : r t y
      · exact Or.inl hty
      · by_cases hyt : r y t
        · exact Or.inr (Or.inr hyt)
        · exact (h ⟨t, ht, hty, hyt⟩).elim
    have hc := hB.1.adjoin hT.toIsStrictOrderOn hy hcomp
    have he := hB.2 _ hc (fun t ht => mem_binUnion.mpr (Or.inl ht))
    exact (hyB (he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))).elim

private theorem singleton_chain {r : V → V → Prop} {T x : V}
    (hT : IsTreeOn r T) (hx : x ∈ˢ T) : IsChainOn r T (sing x) := by
  have hm : sing x ⊆ˢ T := fun t ht => (mem_sing.mp ht).symm ▸ hx
  refine ⟨hm, ⟨hT.toIsStrictOrderOn.mono hm, ?_⟩⟩
  intro a b ha hb
  exact Or.inr (Or.inl ((mem_sing.mp ha).trans (mem_sing.mp hb).symm))

/-- **Source:** Jech, Chapter 9, attaining infinite splitting in Lemma 9.13,
p.115. **Statement:** Above each retained node some higher level contains
infinitely many of its retained strict extensions.
**Proof:** Choose a level above a branch through the node. Finitely many
extensions at that level would each miss some branch member, so one
branch member above all these obstructions would have no extension.
**Formalization:** The branch and the finite set of obstructing nodes are
actual internal sets. -/
theorem suslinPrunedTree_infinite_level (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T x : V} (hT : IsSuslinTreeOn r T)
    (hx : x ∈ˢ suslinPrunedTree r T) :
    ∃ a, a ∈ˢ hartogs omega ∧ nodeHeight r T x ∈ˢ a ∧
      InfiniteSet (sep (suslinPrunedTree r T) (fun y => nodeHeight r T y = a ∧ r x y)) := by
  let U := suslinPrunedTree r T
  obtain ⟨hU, _, hext⟩ := suslinPrunedTree_properties hAC hT
  have hUtree := hT.toIsTreeOn.mono hU.1
  obtain ⟨B, hB, hBx⟩ := chain_extension hAC hUtree.toIsStrictOrderOn (singleton_chain hUtree hx)
  have hxB := hBx x (mem_sing.mpr rfl)
  obtain ⟨C, hC, hBC⟩ := chain_extension hAC hT.toIsStrictOrderOn
    (show IsChainOn r T B from ⟨Subset.trans hB.1.1 hU.1, hB.1.2⟩)
  have hBcount := atMostCountable_subset (hT.branches _ hC) hBC
  obtain ⟨a, ha, haB⟩ := omegaOne_countable_strict_bound hAC
    (A := image (nodeHeight r T) B) (by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
      exact hT.height ▸ nodeHeight_mem_treeHeight (hU.1 _ (hB.1.1 _ ht)))
    (atMostCountable_image hBcount _)
  have hlt : ∀ t, t ∈ˢ B → nodeHeight r T t ∈ˢ a :=
    fun t ht => haB _ (mem_image.mpr ⟨t, ht, rfl⟩)
  refine ⟨a, ha, hlt _ hxB, ?_⟩
  let Y := sep U (fun y => nodeHeight r T y = a ∧ r x y)
  intro hfin
  obtain ⟨f, hf, hs⟩ := hAC.select Y B (fun y t => ¬ r t y ∧ ¬ r y t) (by
    intro y hy
    obtain ⟨hyU, hya, _⟩ := mem_sep.mp hy
    apply branch_incomparable hUtree hB hyU
    intro hyB
    exact ((hartogs_ordinal omega).mem ha).not_mem_self (hya ▸ hlt y hyB))
  let S := binUnion (image (value f) Y) (sing x)
  have hSfin : FiniteSet S := finiteSet_binUnion (finiteSet_image hfin _) (finiteSet_singleton x)
  have hSB : S ⊆ˢ B := by
    intro t ht
    rcases mem_binUnion.mp ht with h | h
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact function_value_mem hf hy
    · exact (mem_sing.mp h).symm ▸ hxB
  have hxS : x ∈ˢ S := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  have hrev : IsLinearOrderOn (fun t z => r z t) B := by
    refine ⟨⟨hB.1.2.irrefl, ?_⟩, ?_⟩
    · intro t z w ht hz hw htz hzw
      exact hB.1.2.trans hw hz ht hzw htz
    · intro t z ht hz
      rcases hB.1.2.trichotomy hz ht with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
  obtain ⟨t, ht⟩ := finite_subset_has_least hrev hSfin hSB ⟨x, hxS⟩
  have htB := hSB t ht.1
  obtain ⟨y, hy, hya, hty⟩ := hext t (hB.1.1 _ htB) a ha (hlt t htB)
  have hyT := hU.1 _ hy
  have htT := hU.1 _ (hB.1.1 _ htB)
  have hxy : r x y := by
    rcases ht.2 x hxS with he | hxt
    · exact he.symm ▸ hty
    · exact hT.trans (hU.1 _ hx) htT hyT hxt hty
  have hyY : y ∈ˢ Y := mem_sep.mpr ⟨hy, hya, hxy⟩
  have hvS : value f y ∈ˢ S := mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨y, hyY, rfl⟩))
  apply (hs y hyY).1
  rcases ht.2 _ hvS with he | hpre
  · exact he.symm ▸ hty
  · exact hT.trans (hU.1 _ (hB.1.1 _ (hSB _ hvS))) htT hyT hpre hty

end Jech.Chapter09
