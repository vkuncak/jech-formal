import Jech.Chapter09.SuslinIntervals
import Jech.Chapter09.LargeTreeCones

/-!
# Lemma 9.14(a) — From a Suslin line to a Suslin tree

Order the sampled intervals by strict reverse inclusion. Predecessors of
one interval overlap and are therefore nested. Their reverse-inclusion
order agrees with the well-order of their construction stages.

<details class="proof" markdown="1">
<summary>Countability of antichains and chains</summary>

Incomparable sampled intervals have disjoint nonempty open parts.
The interval countable chain condition therefore bounds every antichain.

In a chain, each interval except a possible greatest one has a next
interval in the chain order. The open gap between their strictly
increasing left endpoints gives a nonempty open interval. These open
gaps are pairwise disjoint, so the nodes with a next interval form an
at most countable set. Adding a possible greatest node keeps the chain
at most countable.

Every predecessor chain is countable, so every node height is below
$\omega_1$. The whole tree is uncountable because we chose distinct
intervals at all $\omega_1$ stages. If the tree height were countable,
the union of all its countable levels would be countable. Thus the tree
has height exactly $\omega_1$.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private structure IntervalSampling (r : V → V → Prop) (P f : V) : Prop where
  fn : IsFunctionFrom f (hartogs omega) (prod P P)
  ordered : ∀ i, i ∈ˢ hartogs omega → r (pairFirst (value f i)) (pairSecond (value f i))
  avoid : ∀ i j, j ∈ˢ hartogs omega → i ∈ˢ j →
    ¬ (OrderLE r (pairFirst (value f j)) (pairFirst (value f i)) ∧
      OrderLE r (pairFirst (value f i)) (pairSecond (value f j))) ∧
    ¬ (OrderLE r (pairFirst (value f j)) (pairSecond (value f i)) ∧
      OrderLE r (pairSecond (value f i)) (pairSecond (value f j)))

private theorem coords_mem {P I : V} (hI : I ∈ˢ prod P P) :
    pairFirst I ∈ˢ P ∧ pairSecond I ∈ˢ P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hI
  simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro ha hb

private theorem interval_code_open_nonempty {r : V → V → Prop} {P I : V}
    (hP : IsDenseOrderOn r P) (hI : I ∈ˢ prod P P) (hi : r (pairFirst I) (pairSecond I)) :
    ∃ x, x ∈ˢ suslinOpenInterval r P I := by
  obtain ⟨a, b⟩ := coords_mem hI
  obtain ⟨x, hx, hl, hr⟩ := hP.between a b hi
  exact ⟨x, mem_orderInterval.mpr ⟨hx, hl, hr⟩⟩

private theorem IntervalSampling.ran_at {r : V → V → Prop} {P f : V}
    (h : IntervalSampling r P f) {a : V} (ha : a ∈ˢ hartogs omega) :
    value f a ∈ˢ ran f :=
  value_mem_ran h.fn.1 (h.fn.2.1.symm ▸ ha)

private theorem IntervalSampling.ran_index {r : V → V → Prop} {P f x : V}
    (h : IntervalSampling r P f) (hx : x ∈ˢ ran f) :
    ∃ a, a ∈ˢ hartogs omega ∧ x = value f a := by
  obtain ⟨a, ha⟩ := mem_ran.mp hx
  exact ⟨a, h.fn.2.1 ▸ mem_dom.mpr ⟨x, ha⟩, (value_eq_of_pair h.fn.1 ha).symm⟩

private theorem IntervalSampling.ran_ordered {r : V → V → Prop} {P f x : V}
    (h : IntervalSampling r P f) (hx : x ∈ˢ ran f) : r (pairFirst x) (pairSecond x) := by
  obtain ⟨i, hi, rfl⟩ := h.ran_index hx
  exact h.ordered _ hi

private theorem IntervalSampling.open_nonempty {r : V → V → Prop} {P f x : V}
    (h : IntervalSampling r P f) (hP : IsDenseOrderOn r P) (hx : x ∈ˢ ran f) :
    ∃ y, y ∈ˢ suslinOpenInterval r P x :=
  interval_code_open_nonempty hP (h.fn.2.2 _ hx) (h.ran_ordered hx)

private theorem IntervalSampling.forward {r : V → V → Prop} {P f i j : V}
    (h : IntervalSampling r P f) (hP : IsLinearOrderOn r P)
    (hj : j ∈ˢ hartogs omega) (hij : i ∈ˢ j) :
    SuslinIntervalLT r (value f i) (value f j) ∨
      ∀ x, x ∈ˢ suslinOpenInterval r P (value f i) →
        ¬ x ∈ˢ suslinOpenInterval r P (value f j) := by
  have hi := (hartogs_ordinal omega).transitive _ _ hj hij
  exact suslin_interval_dichotomy hP (function_value_mem h.fn hi) (function_value_mem h.fn hj)
    (h.ordered _ hj) (h.avoid i j hj hij).1 (h.avoid i j hj hij).2

private theorem IntervalSampling.injection {r : V → V → Prop} {P f : V}
    (h : IntervalSampling r P f) : CardinalLE (hartogs omega) (ran f) := by
  refine ⟨graph (hartogs omega) (value f), graph_isInjectionFrom (fun _ ha => h.ran_at ha) ?_⟩
  intro i j hi hj he
  have contra : ∀ a b, b ∈ˢ hartogs omega → a ∈ˢ b → value f a = value f b → False := by
    intro a b hb hab hv
    exact (h.avoid a b hb hab).1 ⟨Or.inr (congrArg pairFirst hv).symm, Or.inl
      ((congrArg pairFirst hv).symm ▸ h.ordered b hb)⟩
  rcases ((hartogs_ordinal omega).mem hi).trichotomy ((hartogs_ordinal omega).mem hj) with hlt | hEq | hlt
  · exact (contra i j hj hlt he).elim
  · exact hEq
  · exact (contra j i hi hlt he.symm).elim

private theorem IntervalSampling.strict_order {r : V → V → Prop} {P f : V}
    (h : IntervalSampling r P f) (hP : IsLinearOrderOn r P) :
    IsStrictOrderOn (SuslinIntervalLT r) (ran f) := by
  refine ⟨?_, ?_⟩
  · intro x hx hx'
    exact hP.irrefl (coords_mem (h.fn.2.2 _ hx)).1 hx'.1
  · intro x y z hx hy hz hxy hyz
    obtain ⟨hxl, hxr⟩ := coords_mem (h.fn.2.2 _ hx)
    obtain ⟨hyl, hyr⟩ := coords_mem (h.fn.2.2 _ hy)
    obtain ⟨hzl, hzr⟩ := coords_mem (h.fn.2.2 _ hz)
    exact ⟨hP.trans hxl hyl hzl hxy.1 hyz.1, hP.trans hzr hyr hxr hyz.2 hxy.2⟩

private theorem IntervalSampling.tree {r : V → V → Prop} {P f : V}
    (h : IntervalSampling r P f) (hP : IsDenseOrderOn r P) :
    IsTreeOn (SuslinIntervalLT r) (ran f) := by
  let T := ran f
  let q := SuslinIntervalLT r
  let k : V := hartogs omega
  have hk : IsOrdinal k := hartogs_ordinal omega
  have hS := h.strict_order hP.toIsLinearOrderOn
  refine ⟨hS, ?_⟩
  intro t ht
  let B := initialSegment q T t
  have hsub : B ⊆ˢ T := fun _ hx => (mem_initialSegment.mp hx).1
  obtain ⟨z, hz⟩ := h.open_nonempty hP ht
  have hzB : ∀ x, x ∈ˢ B → z ∈ˢ suslinOpenInterval r P x := by
    intro x hx
    have hx' := mem_initialSegment.mp hx
    exact suslinOpenInterval_subset hP.toIsLinearOrderOn (h.fn.2.2 _ hx'.1)
      (h.fn.2.2 _ ht) hx'.2 _ hz
  have hcmp : ∀ i j, j ∈ˢ k → i ∈ˢ j → value f i ∈ˢ B → value f j ∈ˢ B →
      q (value f i) (value f j) := by
    intro i j hj hij hiB hjB
    rcases h.forward hP.toIsLinearOrderOn hj hij with hlt | hd
    · exact hlt
    · exact (hd z (hzB _ hiB) (hzB _ hjB)).elim
  refine ⟨⟨hS.mono hsub, ?_⟩, ?_⟩
  · intro x y hx hy
    obtain ⟨i, hi, rfl⟩ := h.ran_index (hsub x hx)
    obtain ⟨j, hj, rfl⟩ := h.ran_index (hsub y hy)
    rcases (hk.mem hi).trichotomy (hk.mem hj) with hij | he | hji
    · exact Or.inl (hcmp i j hj hij hx hy)
    · exact Or.inr (Or.inl (congrArg (value f) he))
    · exact Or.inr (Or.inr (hcmp j i hi hji hy hx))
  · intro D hD hne
    let L := sep k (fun i => value f i ∈ˢ D)
    have hLn : ∃ i, i ∈ˢ L := by
      obtain ⟨u, hu⟩ := hne
      obtain ⟨i, hi, rfl⟩ := h.ran_index (hsub _ (hD _ hu))
      exact ⟨i, mem_sep.mpr ⟨hi, hu⟩⟩
    obtain ⟨i, hi⟩ := hk.wellOrder.least L sep_subset hLn
    obtain ⟨hik, hiD⟩ := mem_sep.mp hi.1
    refine ⟨value f i, hiD, ?_⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := h.ran_index (hsub _ (hD _ hx))
    rcases hi.2 j (mem_sep.mpr ⟨hj, hx⟩) with he | hlt
    · exact Or.inl (congrArg (value f) he)
    · exact Or.inr (hcmp i j hj hlt (hD _ hiD) (hD _ hx))

private theorem disjoint_interval_assignments_countable {r : V → V → Prop} {P A : V}
    (hP : IsSuslinLineOn r P) (F : V → V)
    (hf : ∀ x, x ∈ˢ A → F x ∈ˢ intervalBasis r P P)
    (hne : ∀ x, x ∈ˢ A → F x ≠ empty)
    (hdis : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → x ≠ y → ∀ z, z ∈ˢ F x → ¬ z ∈ˢ F y) :
    AtMostCountable A := by
  have hc : AtMostCountable (image F A) := by
    apply hP.ccc
    · intro I hI
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      exact hf x hx
    · intro I J hI hJ hij z hzI hzJ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact hdis x hx y hy (fun h => hij (congrArg F h)) z hzI hzJ
    · intro I hI
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      exact hne x hx
  apply atMostCountable_iff_cardinalLE_omega.mpr
  refine CardinalLE.trans ?_ hc.cardinalLE
  refine ⟨graph A F, graph_isInjectionFrom (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) ?_⟩
  intro x y hx hy he
  apply Classical.byContradiction
  intro h
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr (hne x hx)
  exact hdis x hx y hy h z hz (he ▸ hz)

private theorem IntervalSampling.antichains {r : V → V → Prop} {P f A : V}
    (h : IntervalSampling r P f) (hP : IsSuslinLineOn r P)
    (hA : IsAntichainOn (SuslinIntervalLT r) (ran f) A) : AtMostCountable A := by
  apply disjoint_interval_assignments_countable hP (suslinOpenInterval r P)
  · intro x hx
    obtain ⟨hl, hr⟩ := coords_mem (h.fn.2.2 _ (hA.1 x hx))
    exact mem_intervalBasis.mpr ⟨_, hl, _, hr, rfl⟩
  · intro x hx
    exact nonempty_iff_ne_empty.mp (h.open_nonempty hP.toIsDenseOrderOn (hA.1 x hx))
  · intro x hx y hy hne z hz hz'
    obtain ⟨i, hi, rfl⟩ := h.ran_index (hA.1 x hx)
    obtain ⟨j, hj, rfl⟩ := h.ran_index (hA.1 y hy)
    rcases ((hartogs_ordinal omega).mem hi).trichotomy ((hartogs_ordinal omega).mem hj) with hij | he | hji
    · rcases h.forward hP.toIsLinearOrderOn hj hij with hlt | hd
      · exact hA.2 _ hx _ hy hne hlt
      · exact hd z hz hz'
    · exact hne (congrArg (value f) he)
    · rcases h.forward hP.toIsLinearOrderOn hi hji with hlt | hd
      · exact hA.2 _ hy _ hx (Ne.symm hne) hlt
      · exact hd z hz' hz

private theorem IntervalSampling.chains (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {P f B : V} (h : IntervalSampling r P f)
    (hP : IsSuslinLineOn r P) (hB : IsChainOn (SuslinIntervalLT r) (ran f) B) :
    AtMostCountable B := by
  classical
  let q := SuslinIntervalLT r
  let A := sep B (fun s => ∃ t, t ∈ˢ B ∧ q s t)
  have hW := (h.tree hP.toIsDenseOrderOn).chain_wellOrder hB
  obtain ⟨g, hg, hs⟩ := hAC.select A B
    (fun s t => q s t ∧ ∀ u, u ∈ˢ B → q s u → (u = t ∨ q t u))
    (by
      intro s hm
      obtain ⟨_, hne⟩ := mem_sep.mp hm
      let C := sep B (fun t => q s t)
      obtain ⟨t, ht⟩ := hW.least C sep_subset (by
        obtain ⟨u, hu, hsu⟩ := hne
        exact ⟨u, mem_sep.mpr ⟨hu, hsu⟩⟩)
      exact ⟨t, (mem_sep.mp ht.1).1, (mem_sep.mp ht.1).2,
        fun u hu hsu => ht.2 u (mem_sep.mpr ⟨hu, hsu⟩)⟩)
  let l : V → V := pairFirst
  let F := fun s => orderInterval r P (l s) (l (value g s))
  have hPt : ∀ s, s ∈ˢ B → l s ∈ˢ P :=
    fun s hB' => (coords_mem (h.fn.2.2 _ (hB.1 s hB'))).1
  have hAt : ∀ s, s ∈ˢ A → l s ∈ˢ P := fun _ hs' => hPt _ (mem_sep.mp hs').1
  have hGt : ∀ s, s ∈ˢ A → l (value g s) ∈ˢ P :=
    fun s hsa => hPt _ (function_value_mem hg hsa)
  have hne : ∀ s, s ∈ˢ A → F s ≠ empty := by
    intro s hsa
    obtain ⟨x, hx, hl, hr⟩ := hP.between (hAt s hsa) (hGt s hsa) (hs s hsa).1.1
    exact ne_empty_of_mem (mem_orderInterval.mpr ⟨hx, hl, hr⟩ : x ∈ˢ F s)
  have hdis : ∀ s, s ∈ˢ A → ∀ t, t ∈ˢ A → q s t →
      ∀ x, x ∈ˢ F s → ¬ x ∈ˢ F t := by
    intro s hsa t hta hst x hx hy
    obtain ⟨hxP, _, hxl⟩ := mem_orderInterval.mp hx
    have hly := (mem_orderInterval.mp hy).2.1
    rcases (hs s hsa).2 t (mem_sep.mp hta).1 hst with he | hlt
    · exact hP.toIsStrictOrderOn.asymm hxP (hGt s hsa) hxl (he ▸ hly)
    · exact hP.toIsStrictOrderOn.asymm hxP (hGt s hsa) hxl
        (hP.trans (hGt s hsa) (hAt t hta) hxP hlt.1 hly)
  have hAc := disjoint_interval_assignments_countable hP F
    (fun s hsa => mem_intervalBasis.mpr ⟨_, hAt s hsa, _, hGt s hsa, rfl⟩) hne (by
      intro s hsa t hta he x hx hy
      rcases hB.2.trichotomy (mem_sep.mp hsa).1 (mem_sep.mp hta).1 with hlt | hEq | hlt
      · exact hdis s hsa t hta hlt x hx hy
      · exact he hEq
      · exact hdis t hta s hsa hlt x hy hx)
  by_cases hmax : ∃ s, s ∈ˢ B ∧ ¬ s ∈ˢ A
  · obtain ⟨m, hmB, hmA⟩ := hmax
    have hcover : B ⊆ˢ binUnion A (sing m) := by
      intro s hsB
      by_cases hsA : s ∈ˢ A
      · exact mem_binUnion.mpr (Or.inl hsA)
      · rcases hB.2.trichotomy hsB hmB with hlt | he | hlt
        · exact (hsA (mem_sep.mpr ⟨hsB, m, hmB, hlt⟩)).elim
        · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
        · exact (hmA (mem_sep.mpr ⟨hmB, s, hsB, hlt⟩)).elim
    exact atMostCountable_subset (atMostCountable_binUnion hAc (Or.inl (finiteSet_singleton m))) hcover
  · exact atMostCountable_subset hAc (fun s hsB =>
      Classical.byContradiction (fun hnot => hmax ⟨s, hsB, hnot⟩))

/-- **Source:** Jech, Chapter 9, Lemma 9.14(a), pp.115–116.
**Statement:** A Suslin line yields a Suslin tree of actual closed
interval codes, ordered by reverse strict containment.
**Proof:** A countable-stage sequence of distinct intervals makes an
uncountable tree. The disjoint open parts of incomparable intervals
bound antichains; the gaps between successive left endpoints bound
chains. Countable predecessor chains bound the height by omega one,
and uncountability of the tree rules out every smaller height.
**Formalization:** The interval sequence is a set graph and the node
carrier is its exact range. -/
theorem suslin_tree_of_line (hAC : AxiomOfChoice V) {r : V → V → Prop} {P : V}
    (hP : IsSuslinLineOn r P) :
    ∃ f T, T = ran f ∧ IsFunctionFrom f (hartogs omega) (prod P P) ∧
      IsSuslinTreeOn (SuslinIntervalLT r) T := by
  obtain ⟨f, hf, ho, ha⟩ := suslin_sample_intervals hAC hP
  let h : IntervalSampling r P f := ⟨hf, ho, ha⟩
  let T := ran f
  let q := SuslinIntervalLT r
  let k : V := hartogs omega
  have hk : IsOrdinal k := hartogs_ordinal omega
  have hT := h.tree hP.toIsDenseOrderOn
  have hH := treeHeight_ordinal hT
  have hHk : treeHeight q T ⊆ˢ k := by
    intro a ha'
    obtain ⟨x, hx, rfl⟩ := (mem_treeHeight_iff hT).mp ha'
    let B := initialSegment q T x
    have hB : IsChainOn q T B := ⟨fun _ hy => (mem_initialSegment.mp hy).1,
      (hT.predecessors x hx).toLinearOrderOn⟩
    have hc := (h.chains hAC hP hB).cardinalLE
    have he : EquinumerousSets B (nodeHeight q T x) :=
      ⟨_, (orderTypeMap_isomorphism (hT.predecessors x hx)).1⟩
    exact mem_hartogs_iff.mpr ⟨nodeHeight_ordinal hT hx, he.symm.cardinalLE.trans hc⟩
  have hExact : treeHeight q T = k := by
    rcases (hH.subset_iff hk).mp hHk with he | hlt
    · exact he
    · have hr := cardinalSuccessor_regular hAC (omega_isCardinal (V := V)) (Subset.refl omega)
      have hlev : ∀ a, a ∈ˢ k → CardinalLT (treeLevel q T a) k := by
        intro a _
        exact cardinalLT_of_ordinal_bound (hartogs_cardinal omega) (cardinalSuccessor_gt ordinal_omega)
          (h.antichains hP (treeLevel_antichain hT)).cardinalLE
      have hsmall := treeInitialLevels_small hAC hr hlt hlev
      have hcover : T ⊆ˢ treeInitialLevels q T (treeHeight q T) := by
        intro x hx
        exact mem_sep.mpr ⟨hx, mem_vsucc.mpr (Or.inl (nodeHeight_mem_treeHeight hx))⟩
      exact (hsmall.2 (cantor_bernstein hsmall.1 (h.injection.trans (cardinalLE_of_subset hcover)))).elim
  exact ⟨f, T, rfl, hf, ⟨hT, hExact, fun _ hB => h.chains hAC hP hB.1,
    fun _ hA => h.antichains hP hA⟩⟩

end Jech.Chapter09
