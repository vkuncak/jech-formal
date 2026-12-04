import Jech.Chapter09.SuslinTreePruning

/-!
# Levels that split every retained history

At any fixed level of the pruned tree, the nodes are countable. For every
one of them a higher level contains infinitely many extensions, and this
continues at every later level: the ancestor map from the later level
covers the earlier extensions. Thus one common higher level works for
every node on the fixed level.

Use ordinal recursion through $\omega_1$ to sample original levels.
At stage $\alpha$, first bound all earlier sampled levels by the union of
their successors. Then sample a level above this bound that splits every
retained node at the bound. This gives room to extend every coded history
in infinitely many ways at the next step.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem omegaOneLimit : IsLimitOrdinal (hartogs (omega : V)) :=
  infinite_cardinal_isLimit (hartogs_cardinal omega)
    ((ordinal_infinite_iff_omega_subset (hartogs_ordinal omega)).mpr
      ((hartogs_ordinal omega).subset_of_mem (cardinalSuccessor_gt ordinal_omega)))

private theorem infinite_level_persists (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T x a b : V} (hT : IsSuslinTreeOn r T)
    (hx : x ∈ˢ T) (hb : b ∈ˢ hartogs omega) (hab : a ∈ˢ b)
    (hinf : InfiniteSet (sep (suslinPrunedTree r T) (fun y => nodeHeight r T y = a ∧ r x y))) :
    InfiniteSet (sep (suslinPrunedTree r T) (fun y => nodeHeight r T y = b ∧ r x y)) := by
  let U := suslinPrunedTree r T
  let A := sep U (fun y => nodeHeight r T y = a ∧ r x y)
  let B := sep U (fun y => nodeHeight r T y = b ∧ r x y)
  obtain ⟨hU, _, hext⟩ := suslinPrunedTree_properties hAC hT
  have ha := (hartogs_ordinal omega).mem ((hartogs_ordinal omega).transitive _ _ hb hab)
  have hsub : A ⊆ˢ image (fun z => treeAncestor r T z a) B := by
    intro y hy
    obtain ⟨hyU, hya, hxy⟩ := mem_sep.mp hy
    obtain ⟨z, hzU, hzb, hyz⟩ := hext y hyU b hb (hya.symm ▸ hab)
    have hzT := hU.1 _ hzU
    have hyT := hU.1 _ hyU
    have hzB : z ∈ˢ B := mem_sep.mpr ⟨hzU, hzb, hT.trans hx hyT hzT hxy hyz⟩
    exact mem_image.mpr ⟨z, hzB, treeAncestor_unique hT.toIsTreeOn hzT ha
      (hzb.symm ▸ ((hartogs_ordinal omega).mem hb).subset_of_mem hab) hyT (Or.inr hyz) hya⟩
  exact fun hf => hinf (finiteSet_subset (finiteSet_image hf _) hsub)

/-- **Source:** Jech, Chapter 9, passing to infinitely splitting levels in
Lemma 9.13, p.115. **Statement:** Above any given original level there is
one level which provides infinitely many retained strict extensions for
every retained node on the given level.
**Proof:** Choose an infinite-splitting level for each node of the given
countable level, then take a common strict bound. Earlier extensions are
ancestors of later ones, so countability bounds do not lose splitting.
**Formalization:** Choice selects a graph from the actual retained level
to the countable ordinals. -/
theorem suslin_common_splitting_level (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T a : V} (hT : IsSuslinTreeOn r T) (ha : a ∈ˢ hartogs omega) :
    ∃ b, b ∈ˢ hartogs omega ∧ a ∈ˢ b ∧
      ∀ x, x ∈ˢ suslinPrunedTree r T → nodeHeight r T x = a →
        InfiniteSet (sep (suslinPrunedTree r T) (fun y => nodeHeight r T y = b ∧ r x y)) := by
  let U := suslinPrunedTree r T
  let A := sep U (fun x => nodeHeight r T x = a)
  have hA : AtMostCountable A := atMostCountable_subset
    (hT.antichains _ (treeLevel_antichain hT.toIsTreeOn)) (by
      intro x hx
      obtain ⟨hxU, hxa⟩ := mem_sep.mp hx
      exact mem_treeLevel.mpr ⟨(mem_sep.mp hxU).1, hxa⟩)
  obtain ⟨f, hf, hs⟩ := hAC.select A (hartogs omega)
    (fun x b => nodeHeight r T x ∈ˢ b ∧
      InfiniteSet (sep U (fun y => nodeHeight r T y = b ∧ r x y))) (by
      intro x hx
      exact suslinPrunedTree_infinite_level hAC hT (mem_sep.mp hx).1)
  let C := binUnion (image (value f) A) (sing a)
  have hC : C ⊆ˢ hartogs omega := by
    intro c hc
    rcases mem_binUnion.mp hc with hc | hc
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      exact function_value_mem hf hx
    · exact (mem_sing.mp hc).symm ▸ ha
  have hcC := atMostCountable_binUnion (atMostCountable_image hA (value f))
    (Or.inl (finiteSet_singleton a))
  obtain ⟨b, hb, hbound⟩ := omegaOne_countable_strict_bound hAC hC hcC
  refine ⟨b, hb, hbound a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))), ?_⟩
  intro x hx hxa
  have hxA : x ∈ˢ A := mem_sep.mpr ⟨hx, hxa⟩
  exact infinite_level_persists hAC hT (mem_sep.mp hx).1 hb
    (hbound _ (mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨x, hxA, rfl⟩)))) (hs x hxA).2

/-- **Source:** Jech, Chapter 9, the level thinning in Lemma 9.13, p.115.
**Definition:** The past-level bound is the union of the successors of the
levels already chosen.
**Rationale:** Each earlier sampled level lies strictly below this bound.
**Formalization:** The history and the successor image are actual sets. -/
noncomputable def suslinHistoryBound (h : V) : V := sUnion (image vsucc (ran h))

private theorem suslinHistoryBound_mem {h a : V} (hf : IsFunction h) (ha : a ∈ˢ dom h) :
    value h a ∈ˢ suslinHistoryBound h :=
  mem_sUnion.mpr ⟨vsucc (value h a), mem_image.mpr ⟨_, value_mem_ran hf ha, rfl⟩, self_mem_vsucc _⟩

private theorem suslinHistoryBound_small (hAC : AxiomOfChoice V) {f a : V}
    (ha : a ∈ˢ hartogs omega) (hf : IsFunctionFrom f a (hartogs omega)) :
    suslinHistoryBound f ∈ˢ hartogs omega := by
  let S := image vsucc (ran f)
  have hcount : AtMostCountable a := atMostCountable_iff_cardinalLE_omega.mpr
    (mem_hartogs_iff.mp ha).2
  have hn : AtMostCountable (ran f) := atMostCountable_of_cover hcount (value f) (fun x hx =>
    value_mem_ran hf.1 (hf.2.1.symm ▸ hx)) (by
    intro y hy
    obtain ⟨x, hx⟩ := mem_ran.mp hy
    exact ⟨x, hf.2.1 ▸ mem_dom.mpr ⟨y, hx⟩, value_eq_of_pair hf.1 hx⟩)
  have hS : S ⊆ˢ hartogs omega := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact omegaOneLimit.succ_mem (hf.2.2 _ hx)
  obtain ⟨b, hb, hlim⟩ := omegaOne_countable_strict_bound hAC hS (atMostCountable_image hn vsucc)
  have hsub : suslinHistoryBound f ⊆ˢ b := by
    intro x hx
    obtain ⟨y, hyS, hxy⟩ := mem_sUnion.mp hx
    exact ((hartogs_ordinal omega).mem hb).transitive _ _ (hlim _ hyS) hxy
  have ho : IsOrdinal (suslinHistoryBound f) :=
    ordinal_union (fun y hy => (hartogs_ordinal omega).mem (hS y hy))
  rcases (ho.subset_iff ((hartogs_ordinal omega).mem hb)).mp hsub with h | h
  · exact h.symm ▸ hb
  · exact (hartogs_ordinal omega).transitive _ _ hb h

/-- **Source:** Jech, Chapter 9, level thinning in Lemma 9.13, p.115.
**Statement:** There is an internal sampled-level graph. At each stage it
chooses a level strictly above its past-level bound and splitting every
retained node at that bound.
**Proof:** Choose a common splitting level above each possible bound and
iterate that selection on earlier bounded graphs by ordinal recursion.
**Formalization:** The output itself is an actual function from omega one
to omega one. -/
theorem suslin_sample_levels (hAC : AxiomOfChoice V) {r : V → V → Prop} {T : V}
    (hT : IsSuslinTreeOn r T) :
    ∃ f, IsFunctionFrom f (hartogs omega) (hartogs omega) ∧
      ∀ a, a ∈ˢ hartogs omega →
        let b := suslinHistoryBound (restrict f a)
        b ∈ˢ hartogs omega ∧ b ∈ˢ value f a ∧
          ∀ x, x ∈ˢ suslinPrunedTree r T → nodeHeight r T x = b →
            InfiniteSet (sep (suslinPrunedTree r T)
              (fun y => nodeHeight r T y = value f a ∧ r x y)) := by
  let k : V := hartogs omega
  have hk : IsOrdinal k := hartogs_ordinal omega
  obtain ⟨g, hg, hs⟩ := hAC.select k k (fun a b => a ∈ˢ b ∧
    ∀ x, x ∈ˢ suslinPrunedTree r T → nodeHeight r T x = a →
      InfiniteSet (sep (suslinPrunedTree r T) (fun y => nodeHeight r T y = b ∧ r x y)))
    (fun _ ha => suslin_common_splitting_level hAC hT ha)
  let G := fun h => value g (suslinHistoryBound h)
  let f := recursionSequence G hk
  have hf := recursionSequence_solution G hk
  have hv : IsFunctionFrom f k k := recursion_solution_range hk hf
    (fun _ ha _ hh => function_value_mem hg (suslinHistoryBound_small hAC ha hh))
  refine ⟨f, hv, ?_⟩
  intro a ha
  have hh : IsFunctionFrom (restrict f a) a k :=
    ⟨restrict_isFunction hv.1 a, dom_restrict_eq_of_subset (hv.2.1.symm ▸ hk.subset_of_mem ha),
      Subset.trans (ran_mono (restrict_subset f a)) hv.2.2⟩
  have hb := suslinHistoryBound_small hAC ha hh
  refine ⟨hb, ?_⟩
  rw [hf.2.2 a ha]
  exact hs _ hb

/-- **Source:** Jech, Chapter 9, level thinning in Lemma 9.13, p.115.
**Statement:** Every earlier sampled level belongs to the past-level bound
at any later stage.
**Proof:** Evaluate the earlier restriction at the given index and apply
membership in the union of successors.
**Formalization:** Only the exact sampled function graph and domain laws
are used. -/
theorem suslin_sample_below_bound {f a b : V}
    (hf : IsFunctionFrom f (hartogs omega) (hartogs omega))
    (hb : b ∈ˢ hartogs omega) (hab : a ∈ˢ b) :
    value f a ∈ˢ suslinHistoryBound (restrict f b) := by
  have hdom := dom_restrict_eq_of_subset (hf.2.1.symm ▸ (hartogs_ordinal omega).subset_of_mem hb)
  have h := suslinHistoryBound_mem (restrict_isFunction hf.1 b) (hdom.symm ▸ hab)
  rwa [value_restrict hf.1 (hf.2.1.symm ▸ (hartogs_ordinal omega).transitive _ _ hb hab) hab] at h

end Jech.Chapter09
