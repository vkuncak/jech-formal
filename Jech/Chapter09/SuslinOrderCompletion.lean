import Jech.Chapter09.SpecialTrees
import Jech.Chapter05.FiniteLeast

/-!
# Removing endpoints and completing a Suslin line

A Suslin line in Definition 9.11 can have endpoints and need not be complete.
Delete any endpoints first. The remaining order is dense in the original:
every point strictly between two points is different from either endpoint.
It is itself nonempty and has no endpoints.

<details class="proof" markdown="1">
<summary>Preserving the countable chain condition and nonseparability</summary>

A dense suborder and its ambient order have the same separability and
interval countable chain condition. A dense subset of the suborder is dense
in the ambient order. Conversely, for every ordered pair of points from a
countable dense set of the ambient order, select a suborder point between
them. The selected points form a countable dense subset of the suborder.

A family of disjoint nonempty intervals in the suborder has a corresponding
family in the ambient order with the same endpoints. An ambient intersection
would contain a suborder point since the intersection of two overlapping
open intervals contains an open interval. In the other direction, choose a
smaller nonempty suborder interval inside each ambient interval. The
subintervals are disjoint, and their family counts the original family.

Dedekind completion of the endpoint-free suborder now gives an inhabited,
complete, dense order with no endpoints. It is ccc and nonseparable.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem strict_interval_nonempty {r : V → V → Prop} {P a b : V}
    (hP : IsDenseOrderOn r P) (ha : a ∈ˢ P) (hb : b ∈ˢ P) (hab : r a b) :
    orderInterval r P a b ≠ empty := by
  obtain ⟨x, hx, hax, hxb⟩ := hP.between ha hb hab
  exact ne_empty_of_mem (mem_orderInterval.mpr ⟨hx, hax, hxb⟩)

private theorem dense_restrict_order {r : V → V → Prop} {P D : V}
    (hP : IsLinearOrderOn r P) (hD : IsDenseSubset r P D) : IsDenseOrderOn r D :=
  ⟨hP.mono hD.1, fun ha hb hab => hD.2 _ (hD.1 _ ha) _ (hD.1 _ hb) hab⟩

/-- **Source:** Jech, Chapter 9, equivalent formulations of Suslin's problem,
p.114. **Statement:** The members with points on both sides form an internal
suborder that removes any endpoints.
**Rationale:** Endpoints are irrelevant to order density and separability.
**Formalization:** Bound the separation by the original order carrier. -/
noncomputable def endpointFreeCore (r : V → V → Prop) (P : V) : V :=
  sep P (fun x => (∃ a, a ∈ˢ P ∧ r a x) ∧ (∃ b, b ∈ˢ P ∧ r x b))

/-- **Source:** Jech, Chapter 9, equivalent formulations of Suslin's problem,
p.114. **Statement:** The endpoint-free core is dense in the original line,
and its induced order is dense and has no endpoints.
**Proof:** Any point strictly between two original points lies in the core.
To move below or above a core point use one of its exterior witnesses.
**Formalization:** No Choice is used to delete the endpoints. -/
theorem endpointFreeCore_properties {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) :
    IsDenseSubset r P (endpointFreeCore r P) ∧
      IsDenseOrderOn r (endpointFreeCore r P) ∧ HasNoEndpoints r (endpointFreeCore r P) := by
  have hcore : IsDenseSubset r P (endpointFreeCore r P) := by
    refine ⟨sep_subset, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, hax, hxb⟩ := hP.between ha hb hab
    exact ⟨x, mem_sep.mpr ⟨hx, ⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩, hax, hxb⟩
  refine ⟨hcore, dense_restrict_order hP.toIsLinearOrderOn hcore, ?_⟩
  constructor
  · intro x hx
    obtain ⟨hxp, ⟨a, ha, hax⟩, _⟩ := mem_sep.mp hx
    obtain ⟨y, hy, _, hyx⟩ := hcore.2 a ha x hxp hax
    exact ⟨y, hy, hyx⟩
  · intro x hx
    obtain ⟨hxp, _, ⟨b, hb, hxb⟩⟩ := mem_sep.mp hx
    obtain ⟨y, hy, hxy, _⟩ := hcore.2 x hxp b hb hxb
    exact ⟨y, hy, hxy⟩

private theorem dense_suborder_ccc (hAC : AxiomOfChoice V) {r : V → V → Prop} {P D : V}
    (hP : IsLinearOrderOn r P) (hD : IsDenseSubset r P D)
    (hccc : HasCountableChainCondition r P) : HasCountableChainCondition r D := by
  intro S hS hd hn
  obtain ⟨f, hf, hs⟩ := hAC.select S (intervalBasis r P D)
    (fun U W => sep W (fun x => x ∈ˢ D) = U) (by
      intro U hU
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp (hS U hU)
      refine ⟨orderInterval r P a b, mem_intervalBasis.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
      apply ext
      intro x
      exact ⟨fun h => mem_orderInterval.mpr
        ⟨(mem_sep.mp h).2, (mem_orderInterval.mp (mem_sep.mp h).1).2⟩,
        fun h => mem_sep.mpr ⟨mem_orderInterval.mpr
          ⟨hD.1 _ (mem_orderInterval.mp h).1, (mem_orderInterval.mp h).2⟩,
          (mem_orderInterval.mp h).1⟩⟩)
  have hc : AtMostCountable (image (value f) S) := by
    apply hccc
    · intro U hU
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hU
      obtain ⟨a, ha, b, hb, he⟩ := mem_intervalBasis.mp (function_value_mem hf hW)
      exact mem_intervalBasis.mpr ⟨a, hD.1 _ ha, b, hD.1 _ hb, he⟩
    · intro U W hU hW hne x hxU hxW
      obtain ⟨U', hU', rfl⟩ := mem_image.mp hU
      obtain ⟨W', hW', rfl⟩ := mem_image.mp hW
      have hne' : U' ≠ W' := fun h => hne (congrArg (value f) h)
      obtain ⟨a, ha, b, hb, hu⟩ := mem_intervalBasis.mp (function_value_mem hf hU')
      obtain ⟨c, hc, d, hd', hw⟩ := mem_intervalBasis.mp (function_value_mem hf hW')
      rw [hu] at hxU
      rw [hw] at hxW
      have hx := (mem_orderInterval.mp hxU).1
      have hax := (mem_orderInterval.mp hxU).2.1
      have hxb := (mem_orderInterval.mp hxU).2.2
      have hcx := (mem_orderInterval.mp hxW).2.1
      have hxd := (mem_orderInterval.mp hxW).2.2
      have hl : ∃ l, l ∈ˢ P ∧ r l x ∧ ∀ y, y ∈ˢ P → r l y → r a y ∧ r c y := by
        rcases hP.trichotomy (hD.1 _ ha) (hD.1 _ hc) with hac | he | hca
        · exact ⟨c, hD.1 _ hc, hcx, fun _ hy hcy =>
            ⟨hP.trans (hD.1 _ ha) (hD.1 _ hc) hy hac hcy, hcy⟩⟩
        · subst c
          exact ⟨a, hD.1 _ ha, hax, fun _ _ hay => ⟨hay, hay⟩⟩
        · exact ⟨a, hD.1 _ ha, hax, fun _ hy hay =>
            ⟨hay, hP.trans (hD.1 _ hc) (hD.1 _ ha) hy hca hay⟩⟩
      obtain ⟨l, hl, hlx, hl'⟩ := hl
      obtain ⟨y, hy, hly, hyx⟩ := hD.2 l hl x hx hlx
      obtain ⟨hay, hcy⟩ := hl' y (hD.1 _ hy) hly
      apply hd U' W' hU' hW' hne' y
      · rw [← hs U' hU', hu]
        exact mem_sep.mpr ⟨mem_orderInterval.mpr ⟨hD.1 _ hy, hay,
          hP.trans (hD.1 _ hy) hx (hD.1 _ hb) hyx hxb⟩, hy⟩
      · rw [← hs W' hW', hw]
        exact mem_sep.mpr ⟨mem_orderInterval.mpr ⟨hD.1 _ hy, hcy,
          hP.trans (hD.1 _ hy) hx (hD.1 _ hd') hyx hxd⟩, hy⟩
    · intro U hU
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hU
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hn W hW)
      rw [← hs W hW] at hx
      exact ne_empty_of_mem (mem_sep.mp hx).1
  apply atMostCountable_iff_cardinalLE_omega.mpr
  refine CardinalLE.trans ?_ hc.cardinalLE
  refine ⟨graph S (value f), graph_isInjectionFrom (fun U hU => mem_image.mpr ⟨U, hU, rfl⟩) ?_⟩
  intro U W hU hW he
  exact (hs U hU).symm.trans ((congrArg (fun X => sep X (fun x => x ∈ˢ D)) he).trans (hs W hW))

private theorem dense_superorder_ccc (hAC : AxiomOfChoice V) {r : V → V → Prop} {P D : V}
    (hP : IsLinearOrderOn r P) (hD : IsDenseSubset r P D)
    (hccc : HasCountableChainCondition r D) : HasCountableChainCondition r P := by
  intro S hS hd hn
  obtain ⟨f, hf, hs⟩ := hAC.select S (intervalBasis r D D)
    (fun U W => W ⊆ˢ U ∧ W ≠ empty) (by
      intro U hU
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp (hS U hU)
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hn _ hU)
      obtain ⟨_, hax, hxb⟩ := mem_orderInterval.mp hx
      have hab := hP.trans ha (mem_orderInterval.mp hx).1 hb hax hxb
      obtain ⟨c, hc, hac, hcb⟩ := hD.2 a ha b hb hab
      obtain ⟨d, hd', hcd, hdb⟩ := hD.2 c (hD.1 _ hc) b hb hcb
      refine ⟨orderInterval r D c d, mem_intervalBasis.mpr ⟨c, hc, d, hd', rfl⟩, ?_,
        strict_interval_nonempty (dense_restrict_order hP hD) hc hd' hcd⟩
      intro y hy
      obtain ⟨hyD, hcy, hyd⟩ := mem_orderInterval.mp hy
      have hyP := hD.1 _ hyD
      exact mem_orderInterval.mpr ⟨hyP, hP.trans ha (hD.1 _ hc) hyP hac hcy,
        hP.trans hyP (hD.1 _ hd') hb hyd hdb⟩)
  have hc : AtMostCountable (image (value f) S) := by
    apply hccc
    · intro W hW
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hW
      exact function_value_mem hf hU
    · intro W W' hW hW' hne x hx hx'
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hW
      obtain ⟨U', hU', rfl⟩ := mem_image.mp hW'
      exact hd U U' hU hU' (fun h => hne (congrArg (value f) h)) x
        ((hs U hU).1 x hx) ((hs U' hU').1 x hx')
    · intro W hW
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hW
      exact (hs U hU).2
  apply atMostCountable_iff_cardinalLE_omega.mpr
  refine CardinalLE.trans ?_ hc.cardinalLE
  refine ⟨graph S (value f), graph_isInjectionFrom (fun U hU => mem_image.mpr ⟨U, hU, rfl⟩) ?_⟩
  intro U W hU hW he
  apply Classical.byContradiction
  intro hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hs U hU).2
  exact hd U W hU hW hne x ((hs U hU).1 x hx) ((hs W hW).1 x (he ▸ hx))

/-- **Source:** Jech, Chapter 9, equivalent formulations of Suslin's problem,
p.114. **Statement:** A dense suborder satisfies interval ccc exactly when
the full order does.
**Proof:** Transfer disjoint families using the same endpoints into the full
order, and select a nonempty subinterval in the suborder for the reverse.
**Formalization:** All selected families are actual internal graph images. -/
theorem denseSuborder_ccc_iff (hAC : AxiomOfChoice V) {r : V → V → Prop} {P D : V}
    (hP : IsLinearOrderOn r P) (hD : IsDenseSubset r P D) :
    HasCountableChainCondition r D ↔ HasCountableChainCondition r P :=
  ⟨dense_superorder_ccc hAC hP hD, dense_suborder_ccc hAC hP hD⟩

/-- **Source:** Jech, Chapter 9, equivalent formulations of Suslin's problem,
p.114. **Statement:** A dense suborder is separable exactly when the full
order is separable.
**Proof:** Compose dense subsets in one direction. In the other, choose
one suborder point between each ordered pair of points of a countable
dense subset of the full order.
**Formalization:** The countable pair carrier and selection function are sets. -/
theorem denseSuborder_separable_iff (hAC : AxiomOfChoice V) {r : V → V → Prop} {P D : V}
    (hP : IsLinearOrderOn r P) (hD : IsDenseSubset r P D) :
    IsOrderSeparableOn r D ↔ IsOrderSeparableOn r P := by
  constructor
  · rintro ⟨E, hc, he⟩
    exact ⟨E, hc, hD.trans hP he⟩
  · rintro ⟨E, hc, he⟩
    let Q := sep (prod E E) (fun p => r (pairFirst p) (pairSecond p))
    obtain ⟨f, hf, hs⟩ := hAC.select Q D
      (fun p x => r (pairFirst p) x ∧ r x (pairSecond p)) (by
        intro p hp
        obtain ⟨hp', hlt⟩ := mem_sep.mp hp
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp'
        simp only [pairFirst_kpair, pairSecond_kpair] at hlt ⊢
        exact hD.2 a (he.1 _ ha) b (he.1 _ hb) hlt)
    refine ⟨image (value f) Q, atMostCountable_image
      (atMostCountable_subset (atMostCountable_prod hc hc) (show Q ⊆ˢ prod E E from sep_subset)) _,
      ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact function_value_mem hf hp
    · intro a ha b hb hab
      obtain ⟨c, hc', hac, hcb⟩ := he.2 a (hD.1 _ ha) b (hD.1 _ hb) hab
      obtain ⟨d, hd, hcd, hdb⟩ := he.2 c (he.1 _ hc') b (hD.1 _ hb) hcb
      have hp : kpair c d ∈ˢ Q := mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hc', hd⟩, by
        simpa only [pairFirst_kpair, pairSecond_kpair] using hcd⟩
      have hv := function_value_mem hf hp
      have hsel := hs _ hp
      simp only [pairFirst_kpair, pairSecond_kpair] at hsel
      exact ⟨value f (kpair c d), mem_image.mpr ⟨_, hp, rfl⟩,
        hP.trans (hD.1 _ ha) (he.1 _ hc') (hD.1 _ hv) hac hsel.1,
        hP.trans (hD.1 _ hv) (he.1 _ hd) (hD.1 _ hb) hsel.2 hdb⟩

private theorem interval_basis_order_agreement {r s : V → V → Prop} {P : V}
    (he : ∀ a, a ∈ˢ P → ∀ b, b ∈ˢ P → (r a b ↔ s a b)) :
    intervalBasis r P P = intervalBasis s P P := by
  have hv : ∀ a, a ∈ˢ P → ∀ b, b ∈ˢ P → orderInterval r P a b = orderInterval s P a b := by
    intro a ha b hb
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hm, ha', hb'⟩ := mem_orderInterval.mp hx
      exact mem_orderInterval.mpr ⟨hm, (he a ha x hm).mp ha', (he x hm b hb).mp hb'⟩
    · intro hx
      obtain ⟨hm, ha', hb'⟩ := mem_orderInterval.mp hx
      exact mem_orderInterval.mpr ⟨hm, (he a ha x hm).mpr ha', (he x hm b hb).mpr hb'⟩
  apply ext
  intro U
  simp only [mem_intervalBasis]
  exact ⟨fun ⟨a, ha, b, hb, hp⟩ => ⟨a, ha, b, hb, hp.trans (hv a ha b hb)⟩,
    fun ⟨a, ha, b, hb, hp⟩ => ⟨a, ha, b, hb, hp.trans (hv a ha b hb).symm⟩⟩

private theorem order_density_agreement {r s : V → V → Prop} {P D : V}
    (he : ∀ a, a ∈ˢ P → ∀ b, b ∈ˢ P → (r a b ↔ s a b))
    (hD : IsDenseSubset r P D) : IsDenseSubset s P D := by
  refine ⟨hD.1, ?_⟩
  intro a ha b hb hab
  obtain ⟨d, hd, had, hdb⟩ := hD.2 a ha b hb ((he a ha b hb).mpr hab)
  exact ⟨d, hd, (he a ha d (hD.1 d hd)).mp had, (he d (hD.1 d hd) b hb).mp hdb⟩

private theorem order_complete_agreement {r s : V → V → Prop} {P : V}
    (he : ∀ a, a ∈ˢ P → ∀ b, b ∈ˢ P → (r a b ↔ s a b))
    (hr : IsCompleteOrderOn r P) : IsCompleteOrderOn s P := by
  have hu : ∀ {X b}, X ⊆ˢ P → (IsUpperBoundOf r P X b ↔ IsUpperBoundOf s P X b) := by
    intro X b hX
    constructor
    · intro hb
      exact ⟨hb.1, fun x hx => (hb.2 x hx).imp id ((he x (hX x hx) b hb.1).mp)⟩
    · intro hb
      exact ⟨hb.1, fun x hx => (hb.2 x hx).imp id ((he x (hX x hx) b hb.1).mpr)⟩
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_, supremum := ?_ }
  · intro x hx h
    exact hr.irrefl hx ((he x hx x hx).mpr h)
  · intro x y z hx hy hz hxy hyz
    exact (he x hx z hz).mp (hr.trans hx hy hz ((he x hx y hy).mpr hxy)
      ((he y hy z hz).mpr hyz))
  · intro x y hx hy
    exact (hr.trichotomy hx hy).imp ((he x hx y hy).mp) (Or.imp id ((he y hy x hx).mp))
  · rintro X hX hn ⟨b, hb⟩
    obtain ⟨t, ht⟩ := hr.supremum X hX hn ⟨b, (hu hX).mpr hb⟩
    refine ⟨t, (hu hX).mp ht.1, ?_⟩
    intro z hz
    exact (ht.2 z ((hu hX).mpr hz)).imp id ((he t ht.1.1 z hz.1).mp)

/-- **Source:** Jech, Chapter 9, p.114, and Chapter 4, Suslin's problem,
p.39. **Statement:** Every Suslin line yields a nonempty complete dense
Suslin line without endpoints.
**Proof:** Remove endpoints, then complete the result. Order density
preserves both ccc and separability along these two passages.
**Formalization:** The final order is an internal bounded relation graph. -/
theorem suslin_line_complete_noEndpoints (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {P : V} (hP : IsSuslinLineOn r P) :
    ∃ C R : V, IsRelationOn R C ∧ IsSuslinLineOn (RelationHolds R) C ∧
      IsCompleteOrderOn (RelationHolds R) C ∧ HasNoEndpoints (RelationHolds R) C ∧
      (∃ c, c ∈ˢ C) := by
  let D := endpointFreeCore r P
  obtain ⟨hD, hd, hno⟩ := endpointFreeCore_properties hP.toIsDenseOrderOn
  have hDn : ∃ d, d ∈ˢ D := by
    apply Classical.byContradiction
    intro hn
    have he : D = empty := eq_empty (fun d hd' => hn ⟨d, hd'⟩)
    exact hP.nonseparable ⟨D, Or.inl (he ▸ empty_finiteSet), hD⟩
  obtain ⟨C, s, _, hCn, hC, hnC, hDC, he⟩ := dedekind_completion hd hno hDn
  have hDcc := (denseSuborder_ccc_iff hAC hP.toIsLinearOrderOn hD).mpr hP.ccc
  have hDcc' : HasCountableChainCondition s D := by
    unfold HasCountableChainCondition at hDcc ⊢
    rwa [← interval_basis_order_agreement he]
  have hCcc := (denseSuborder_ccc_iff hAC hC.toIsLinearOrderOn hDC).mp hDcc'
  have hnsep : ¬ IsOrderSeparableOn s C := by
    intro hh
    obtain ⟨E, hc, hE⟩ := (denseSuborder_separable_iff hAC hC.toIsLinearOrderOn hDC).mpr hh
    apply hP.nonseparable
    exact ⟨E, hc, hD.trans hP.toIsLinearOrderOn
      (order_density_agreement (fun a ha b hb => (he a ha b hb).symm) hE)⟩
  let R := relationGraph s C
  have hEq : ∀ a, a ∈ˢ C → ∀ b, b ∈ˢ C → (s a b ↔ RelationHolds R a b) :=
    fun a ha b hb => ⟨fun h => relationHolds_graph.mpr ⟨ha, hb, h⟩,
      fun h => (relationHolds_graph.mp h).2.2⟩
  have hCR := order_complete_agreement hEq hC
  have hdC : IsDenseSubset s C C := ⟨Subset.refl C, fun _ ha _ hb h => hDC.denseOrder
    hC.toIsLinearOrderOn |>.between ha hb h⟩
  refine ⟨C, R, relationGraph_isRelationOn s C, ⟨(order_density_agreement hEq hdC).denseOrder
    hCR.toIsLinearOrderOn, ?_, ?_⟩, hCR, ⟨?_, ?_⟩, hCn⟩
  · unfold HasCountableChainCondition at hCcc ⊢
    rwa [← interval_basis_order_agreement hEq]
  · rintro ⟨E, hc, hE⟩
    exact hnsep ⟨E, hc, order_density_agreement (fun a ha b hb => (hEq a ha b hb).symm) hE⟩
  · intro a ha
    obtain ⟨b, hb, hba⟩ := hnC.below a ha
    exact ⟨b, hb, (hEq _ hb _ ha).mp hba⟩
  · intro a ha
    obtain ⟨b, hb, hab⟩ := hnC.above a ha
    exact ⟨b, hb, (hEq _ ha _ hb).mp hab⟩

/-- **Source:** Jech, Chapter 9, p.114, and Chapter 4, Suslin's problem,
p.39. **Statement:** The Chapter 4 Suslin hypothesis holds exactly when there
are no Suslin lines in the sense of Chapter 9.
**Proof:** A complete bounded-graph counterexample cannot be separable by
the real-order characterization. In the other direction normalize a Suslin
line and transport the rational dense subset of the reals back if the
resulting order were isomorphic to the reals.
**Formalization:** The Chapter 4 relation convention and its nonempty
and endpoint-free premises are used verbatim. -/
theorem suslinHypothesis_iff_no_suslin_lines (hAC : AxiomOfChoice V) :
    SuslinHypothesis (V := V) ↔ ¬ ∃ P : V, ∃ r : V → V → Prop, IsSuslinLineOn r P := by
  constructor
  · intro h
    rintro ⟨P, r, hp⟩
    obtain ⟨C, R, hR, hL, hC, hn, hne⟩ := suslin_line_complete_noEndpoints hAC hp
    obtain ⟨f, hf⟩ := h C R hR hC hL.toIsDenseOrderOn hn hne hL.ccc
    exact hL.nonseparable ⟨_, atMostCountable_image (Or.inr rationalRealImage_countable) _,
      orderIsomorphism_denseSubset_image hf.inverse rationalRealImage_dense⟩
  · intro h P R _ hC hd hn hne hc
    let s := RelationHolds R
    apply Classical.byContradiction
    intro hni
    apply h
    refine ⟨P, s, hd, hc, ?_⟩
    rintro ⟨D, hDcount, hD⟩
    have hDne : ∃ d, d ∈ˢ D := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hy, hxy⟩ := hn.above x hx
      obtain ⟨d, hd', _⟩ := hD.2 x hx y hy hxy
      exact ⟨d, hd'⟩
    have hInf : InfiniteSet D := by
      intro hfin
      obtain ⟨a, ha⟩ := finite_subset_has_least hC.toIsLinearOrderOn hfin hD.1 hDne
      obtain ⟨b, hb, hba⟩ := hD.below hn (hD.1 _ ha.1)
      rcases ha.2 b hb with he | hab
      · exact hC.irrefl (hD.1 _ ha.1) (he ▸ hba)
      · exact hC.toIsStrictOrderOn.asymm (hD.1 _ hb) (hD.1 _ ha.1) hba hab
    have hdc := countable_iff_atMostCountable_and_infinite.mpr ⟨hDcount, hInf⟩
    obtain ⟨f, hf⟩ := complete_countable_dense_order_isomorphic_reals hC hn hD hdc
    exact hni ⟨_, hf.inverse⟩

end Jech.Chapter09
