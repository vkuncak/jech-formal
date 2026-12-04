import Jech.Chapter04.OrderTopology

/-!
# Closed intervals and nested intersections

## A compactness argument from order completeness

A closed interval includes its two endpoints. When its left endpoint is
no larger than its right endpoint, it is nonempty. A decreasing sequence
of such intervals has a common point in a complete order, provided the
endpoints remain in the carrier. To see the idea, collect all the left
endpoints and take their supremum. Every right endpoint bounds all of
them, so the supremum lies in every interval.

The sequence here is an actual function on omega. We form its set of
left endpoints by Replacement, and completeness supplies a supremum
of that bounded nonempty set. The proof does not presume the existence
of an external real type or of a limit operation.

<details class="proof" markdown="1">
<summary>Proof of the nested interval assertion</summary>

Two stages have a later common stage. Its left endpoint is above the
left endpoint of the first interval and below the right endpoint of
the second. Consequently every left endpoint is below every right
endpoint. In particular, the first right endpoint bounds the set of
all left endpoints. That set is nonempty because the zeroth left
endpoint belongs to it.

Let $x$ be its supremum. The upper-bound condition puts $x$ above each
left endpoint. Each right endpoint is also an upper bound, so the
least-upper-bound condition puts $x$ below it. Thus $x$ belongs to
every closed interval. Shrinking diameters would be needed to deduce
uniqueness; existence alone uses the nesting and completeness stated
here.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, closed intervals in Theorems 4.1, 4.5, 4.8,
pp.37–41. **Definition:** A closed interval consists of carrier points
between its endpoints in the non-strict order.
**Rationale:** Including endpoints makes nested completeness usable.
**Formalization:** The interval is an internal Separation subset. -/
noncomputable def closedOrderInterval (r : V → V → Prop) (P a b : V) : V :=
  sep P (fun x => OrderLE r a x ∧ OrderLE r x b)

/-- **Source:** Jech, Chapter 4, closed intervals, pp.37–41.
**Statement:** Closed-interval membership is carrier membership and both
non-strict endpoint comparisons. **Proof:** Apply Separation membership.
**Formalization:** Uses the Chapter 2 strict-or-equality convention. -/
theorem mem_closedOrderInterval {r : V → V → Prop} {P a b x : V} :
    x ∈ˢ closedOrderInterval r P a b ↔ x ∈ˢ P ∧ OrderLE r a x ∧ OrderLE r x b := mem_sep

/-- **Source:** Jech, Chapter 4, interval endpoints, pp.37–41.
**Statement:** The left endpoint belongs to a closed interval when the endpoints are ordered.
**Proof:** Combine reflexivity with the supplied endpoint comparison.
**Formalization:** Carrier membership of the left endpoint is explicit. -/
theorem closedOrderInterval_left {r : V → V → Prop} {P a b : V}
    (ha : a ∈ˢ P) (hab : OrderLE r a b) : a ∈ˢ closedOrderInterval r P a b :=
  mem_closedOrderInterval.mpr ⟨ha, Or.inr rfl, hab⟩

/-- **Source:** Jech, Chapter 4, interval endpoints, pp.37–41.
**Statement:** The right endpoint belongs to a closed interval when the endpoints are ordered.
**Proof:** Combine the supplied comparison with reflexivity.
**Formalization:** Carrier membership of the right endpoint is explicit. -/
theorem closedOrderInterval_right {r : V → V → Prop} {P a b : V}
    (hb : b ∈ˢ P) (hab : OrderLE r a b) : b ∈ˢ closedOrderInterval r P a b :=
  mem_closedOrderInterval.mpr ⟨hb, hab, Or.inr rfl⟩

/-- **Source:** Jech, Chapter 4, open and closed intervals, pp.37–41.
**Statement:** An open interval is contained in the corresponding closed interval.
**Proof:** Strict inequalities imply the non-strict inequalities.
**Formalization:** No linear-order assumption is needed. -/
theorem orderInterval_subset_closed (r : V → V → Prop) (P a b : V) :
    orderInterval r P a b ⊆ˢ closedOrderInterval r P a b := by
  intro x hx
  obtain ⟨hxP, hax, hxb⟩ := mem_orderInterval.mp hx
  exact mem_closedOrderInterval.mpr ⟨hxP, Or.inl hax, Or.inl hxb⟩

/-- **Source:** Jech, Chapter 4, shrinking rational intervals in Theorem 4.8, p.41.
**Statement:** A nonempty open set contains a nondegenerate closed interval
whose endpoints belong to the specified order-dense subset.
**Proof:** Find an open interval around one point, then choose dense-subset
endpoints strictly inside it on opposite sides of that point.
**Formalization:** This is an existential step; later recursion uses least codes. -/
theorem open_contains_closed_dense_interval {r : V → V → Prop} {P D U : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hU : U ∈ˢ orderTopology r P) (hne : U ≠ empty) :
    ∃ a, a ∈ˢ D ∧ ∃ b, b ∈ˢ D ∧ r a b ∧ closedOrderInterval r P a b ⊆ˢ U := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨I, hI, hxI, hIU⟩ := (intervals_basis_orderTopology hP hno).2.2 U hU x hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_intervalBasis.mp hI
  obtain ⟨hxP, hcx, hxd⟩ := mem_orderInterval.mp hxI
  obtain ⟨a, ha, hca, hax⟩ := hD.2 c hc x hxP hcx
  obtain ⟨b, hb, hxb, hbd⟩ := hD.2 x hxP d hd hxd
  refine ⟨a, ha, b, hb, hP.trans (hD.1 a ha) hxP (hD.1 b hb) hax hxb, ?_⟩
  intro z hz
  obtain ⟨hzP, haz, hzb⟩ := mem_closedOrderInterval.mp hz
  have hcz : r c z := by
    rcases haz with h | h
    · exact hP.trans hc (hD.1 a ha) hzP hca h
    · exact h ▸ hca
  have hzd : r z d := by
    rcases hzb with h | h
    · exact hP.trans hzP (hD.1 b hb) hd h hbd
    · exact h ▸ hbd
  exact hIU z (mem_orderInterval.mpr ⟨hzP, hcz, hzd⟩)

/-- **Source:** Jech, Chapter 4, coded endpoint pairs in Theorems 4.1 and 4.8,
pp.37,41. **Statement:** The two coordinates of a pair in a carrier square
belong to that carrier. **Proof:** Decode the product membership witness.
**Formalization:** Proved for the internal pair decoders used by interval sequences. -/
theorem interval_pair_coordinates {P p : V} (hp : p ∈ˢ prod P P) :
    pairFirst p ∈ˢ P ∧ pairSecond p ∈ˢ P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
  simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro ha hb

/-- **Source:** Jech, Chapter 4, decreasing sequences of closed intervals, pp. 37, 41.
**Statement:** A family that decreases at each successor decreases along inclusion of natural ordinals.
**Proof:** Induct on the later index and compare the earlier ordinal with its predecessor.
**Formalization:** Both indices remain in the internal set `omega`. -/
theorem omega_family_antitone (I : V → V)
    (hstep : ∀ n, n ∈ˢ (omega : V) → I (vsucc n) ⊆ˢ I n)
    {i j : V} (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V)) (hij : i ⊆ˢ j) : I j ⊆ˢ I i := by
  apply natural_induction (fun j => ∀ i, i ∈ˢ (omega : V) → i ⊆ˢ j → I j ⊆ˢ I i) ?_ ?_ hj i hi hij
  · intro i _ hi
    have he : i = empty := eq_empty_iff.mpr (fun z hz => not_mem_empty z (hi z hz))
    rw [he]
    exact Subset.refl _
  · intro j hj ih i hi hij
    rcases ((ordinal_natural hi).subset_iff (ordinal_natural (vsucc_mem_omega hj))).mp hij with rfl | h
    · exact Subset.refl _
    · apply Subset.trans (hstep j hj)
      rcases mem_vsucc.mp h with h | rfl
      · exact ih i hi ((ordinal_natural hj).subset_of_mem h)
      · exact Subset.refl _

/-- **Source:** Jech, Chapter 4, nested intervals in Theorems 4.1 and 4.8,
pp.37,41. **Statement:** A decreasing omega sequence of nonempty closed
intervals in a complete linear order has a common point.
**Proof:** All left endpoints lie below all right endpoints; take the
supremum of the internal set of left endpoints.
**Formalization:** The sequence is an actual omega-domain graph of endpoint pairs. -/
theorem nested_closed_intervals {r : V → V → Prop} {P F : V}
    (hP : IsCompleteOrderOn r P) (hF : IsFunctionFrom F omega (prod P P))
    (hord : ∀ n, n ∈ˢ (omega : V) →
      OrderLE r (pairFirst (value F n)) (pairSecond (value F n)))
    (hstep : ∀ n, n ∈ˢ (omega : V) →
      closedOrderInterval r P (pairFirst (value F (vsucc n))) (pairSecond (value F (vsucc n))) ⊆ˢ
      closedOrderInterval r P (pairFirst (value F n)) (pairSecond (value F n))) :
    ∃ x, x ∈ˢ P ∧ ∀ n, n ∈ˢ (omega : V) →
      x ∈ˢ closedOrderInterval r P (pairFirst (value F n)) (pairSecond (value F n)) := by
  let L := fun n => pairFirst (value F n)
  let R := fun n => pairSecond (value F n)
  let I := fun n => closedOrderInterval r P (L n) (R n)
  have hmem : ∀ n, n ∈ˢ (omega : V) → L n ∈ˢ P ∧ R n ∈ˢ P :=
    fun _ hn => interval_pair_coordinates (function_value_mem hF hn)
  have hl : ∀ n, n ∈ˢ (omega : V) → L n ∈ˢ I n :=
    fun n hn => closedOrderInterval_left (hmem n hn).1 (hord n hn)
  have hcross : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → OrderLE r (L n) (R m) := by
    intro n hn m hm
    have hstep' : ∀ j, j ∈ˢ (omega : V) → I (vsucc j) ⊆ˢ I j := hstep
    rcases (ordinal_natural hn).trichotomy (ordinal_natural hm) with h | rfl | h
    · have hmI := (mem_closedOrderInterval.mp (omega_family_antitone I hstep' hn hm
        ((ordinal_natural hm).subset_of_mem h) _ (hl _ hm))).2.1
      exact hP.toIsStrictOrderOn.le_trans (hmem n hn).1 (hmem m hm).1 (hmem m hm).2 hmI (hord m hm)
    · exact hord n hn
    · exact (mem_closedOrderInterval.mp (omega_family_antitone I hstep' hm hn
        ((ordinal_natural hn).subset_of_mem h) _ (hl _ hn))).2.2
  let A := image L omega
  have hAP : A ⊆ˢ P := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact (hmem n hn).1
  have hAne : ∃ x, x ∈ˢ A := ⟨L empty, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩⟩
  have hbound : ∀ m, m ∈ˢ (omega : V) → IsUpperBoundOf r P A (R m) := by
    intro m hm
    refine ⟨(hmem m hm).2, ?_⟩
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact (hcross n hn m hm).elim Or.inr Or.inl
  obtain ⟨x, hx⟩ := hP.supremum A hAP hAne ⟨R empty, hbound empty empty_mem_omega⟩
  refine ⟨x, hx.1.1, ?_⟩
  intro n hn
  refine mem_closedOrderInterval.mpr ⟨hx.1.1, ?_, ?_⟩
  · exact (hx.1.2 (L n) (mem_image.mpr ⟨n, hn, rfl⟩)).elim Or.inr Or.inl
  · exact (hx.2 (R n) (hbound n hn)).elim Or.inr Or.inl


/-- **Source:** Jech, Chapter 4, nested-interval containment in Theorems 4.1 and 4.5,
pp.37,40. **Statement:** Moving the left endpoint right and the right endpoint
left produces a contained closed interval.
**Proof:** Compose the non-strict endpoint comparisons by transitivity.
**Formalization:** All four endpoints belong to the stated order carrier. -/
theorem closedOrderInterval_mono {r : V → V → Prop} {P a b c d : V}
    (hP : IsStrictOrderOn r P) (ha : a ∈ˢ P) (hb : b ∈ˢ P)
    (hc : c ∈ˢ P) (hd : d ∈ˢ P) (hac : OrderLE r a c) (hdb : OrderLE r d b) :
    closedOrderInterval r P c d ⊆ˢ closedOrderInterval r P a b := by
  intro x hx
  obtain ⟨hxP, hcx, hxd⟩ := mem_closedOrderInterval.mp hx
  exact mem_closedOrderInterval.mpr ⟨hxP, hP.le_trans ha hc hxP hac hcx,
    hP.le_trans hxP hd hb hxd hdb⟩

/-- **Source:** Jech, Chapter 4, canonical limits in the nested-interval constructions, pp. 37–41.
**Statement:** The union of the left endpoints of nested intervals of Dedekind cuts belongs to every interval.
**Proof:** The common point bounds all left endpoints, so their union is the least upper bound.
**Formalization:** The base order may be any internal linear order and both endpoints of each interval are cuts. -/
theorem dedekindCuts_nested_interval_supremum {r : V → V → Prop} {P F : V}
    (hP : IsLinearOrderOn r P)
    (hF : IsFunctionFrom F omega (prod (dedekindCuts r P) (dedekindCuts r P)))
    (hord : ∀ n, n ∈ˢ (omega : V) →
      OrderLE CutLT (pairFirst (value F n)) (pairSecond (value F n)))
    (hstep : ∀ n, n ∈ˢ (omega : V) →
      closedOrderInterval CutLT (dedekindCuts r P) (pairFirst (value F (vsucc n))) (pairSecond (value F (vsucc n))) ⊆ˢ
      closedOrderInterval CutLT (dedekindCuts r P) (pairFirst (value F n)) (pairSecond (value F n))) :
    let A := image (fun n => pairFirst (value F n)) omega
    IsSupremumOf CutLT (dedekindCuts r P) A (sUnion A) ∧
      ∀ n, n ∈ˢ (omega : V) → sUnion A ∈ˢ
        closedOrderInterval CutLT (dedekindCuts r P) (pairFirst (value F n)) (pairSecond (value F n)) := by
  let L := fun n => pairFirst (value F n)
  let R := fun n => pairSecond (value F n)
  let A := image L omega
  have hC := dedekindCuts_complete hP
  obtain ⟨x, hxR, hx⟩ := nested_closed_intervals hC hF hord hstep
  have hcoords : ∀ n, n ∈ˢ (omega : V) → L n ∈ˢ (dedekindCuts r P) ∧ R n ∈ˢ (dedekindCuts r P) :=
    fun _ hn => interval_pair_coordinates (function_value_mem hF hn)
  have hA : A ⊆ˢ (dedekindCuts r P) := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    exact (hcoords n hn).1
  have hne : ∃ a, a ∈ˢ A := ⟨L empty, mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩⟩
  have hbound : ∀ m, m ∈ˢ (omega : V) → IsUpperBoundOf CutLT (dedekindCuts r P) A (R m) := by
    intro m hm
    refine ⟨(hcoords m hm).2, ?_⟩
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    have hnle := (mem_closedOrderInterval.mp (hx n hn)).2.1
    have hmle := (mem_closedOrderInterval.mp (hx m hm)).2.2
    exact (hC.toIsStrictOrderOn.le_trans (hcoords n hn).1 hxR
      (hcoords m hm).2 hnle hmle).elim Or.inr Or.inl
  have hs : IsSupremumOf CutLT (dedekindCuts r P) A (sUnion A) :=
    dedekindCuts_union_supremum hA hne (hbound empty empty_mem_omega)
  refine ⟨hs, ?_⟩
  intro n hn
  exact mem_closedOrderInterval.mpr ⟨hs.1.1,
    (hs.1.2 (L n) (mem_image.mpr ⟨n, hn, rfl⟩)).elim Or.inr Or.inl,
    (hs.2 (R n) (hbound n hn)).elim Or.inr Or.inl⟩

/-- **Source:** Jech, Chapter 4, canonical limits in the nested-interval constructions,
pp.37–41. **Statement:** For nested closed real intervals, the union of their
left-endpoint cuts is their left-endpoint supremum and belongs to every interval.
**Proof:** The common-point theorem bounds the left endpoints. The cut union
is their exact supremum, which lies below every right endpoint.
**Formalization:** This specifies a unique result by Union, without choosing
an arbitrary point from each interval intersection. -/
theorem real_nested_interval_supremum {F : V}
    (hF : IsFunctionFrom F omega (prod realSet realSet))
    (hord : ∀ n, n ∈ˢ (omega : V) →
      OrderLE RealLT (pairFirst (value F n)) (pairSecond (value F n)))
    (hstep : ∀ n, n ∈ˢ (omega : V) →
      closedOrderInterval RealLT realSet (pairFirst (value F (vsucc n))) (pairSecond (value F (vsucc n))) ⊆ˢ
      closedOrderInterval RealLT realSet (pairFirst (value F n)) (pairSecond (value F n))) :
    let A := image (fun n => pairFirst (value F n)) omega
    IsSupremumOf RealLT realSet A (sUnion A) ∧
      ∀ n, n ∈ˢ (omega : V) → sUnion A ∈ˢ
        closedOrderInterval RealLT realSet (pairFirst (value F n)) (pairSecond (value F n)) :=
  dedekindCuts_nested_interval_supremum rational_linearOrder hF hord hstep

end Jech.Chapter04
