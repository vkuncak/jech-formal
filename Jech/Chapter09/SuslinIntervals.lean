import Jech.Chapter09.SpecialTrees
import Jech.Chapter02.Recursion

/-!
# Sampled closed intervals of a Suslin line

On a Suslin line, choose a nondegenerate closed interval at each countable
ordinal stage. Choose the interval disjoint from all earlier endpoints.
The endpoints form a countable set, so nonseparability gives an open
interval missing them. Density supplies two ordered points strictly
inside that open interval. The closed interval between them still misses
all earlier endpoints.

As a result, a later interval is strictly inside an earlier one or the
two intervals are disjoint. Order the interval codes by strict reverse
inclusion. We record an interval by the internal ordered pair of its
endpoints, which determines its open and closed parts.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Lemma 9.14(a), p.115.
**Definition:** One interval precedes another when the second lies strictly
inside both boundaries of the first.
**Rationale:** Avoiding earlier endpoints forces strict containment of
comparable sampled intervals.
**Formalization:** The endpoints are coordinates of actual internal pairs. -/
def SuslinIntervalLT (r : V → V → Prop) (I J : V) : Prop :=
  r (pairFirst I) (pairFirst J) ∧ r (pairSecond J) (pairSecond I)

/-- **Source:** Jech, Chapter 9, Lemma 9.14(a), pp.115–116.
**Definition:** An interval code determines the open interval between
its actual two endpoints.
**Rationale:** The interval ccc applies to the open parts of the tree
nodes.
**Formalization:** Reuse Chapter 4's bounded interval separation. -/
noncomputable def suslinOpenInterval (r : V → V → Prop) (P I : V) : V :=
  orderInterval r P (pairFirst I) (pairSecond I)

private noncomputable def intervalEndpointSet (h : V) : V :=
  binUnion (image pairFirst (ran h)) (image pairSecond (ran h))

private def AvoidsClosedInterval (r : V → V → Prop) (E I : V) : Prop :=
  ∀ x, x ∈ˢ E → ¬ (OrderLE r (pairFirst I) x ∧ OrderLE r x (pairSecond I))

private theorem pair_coords_mem {P I : V} (hI : I ∈ˢ prod P P) :
    pairFirst I ∈ˢ P ∧ pairSecond I ∈ˢ P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hI
  simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro ha hb

private theorem avoidance_gap {r : V → V → Prop} {P E : V}
    (hP : IsSuslinLineOn r P) (hEP : E ⊆ˢ P) (hc : AtMostCountable E) :
    ∃ I, I ∈ˢ prod P P ∧ r (pairFirst I) (pairSecond I) ∧ AvoidsClosedInterval r E I := by
  classical
  have hg : ∃ a, a ∈ˢ P ∧ ∃ b, b ∈ˢ P ∧ r a b ∧
      ∀ x, x ∈ˢ E → ¬ (r a x ∧ r x b) := by
    apply Classical.byContradiction
    intro hn
    apply hP.nonseparable
    refine ⟨E, hc, hEP, ?_⟩
    intro a ha b hb hab
    apply Classical.byContradiction
    intro hn'
    exact hn ⟨a, ha, b, hb, hab, fun x hx h => hn' ⟨x, hx, h⟩⟩
  obtain ⟨a, ha, b, hb, hab, hg⟩ := hg
  obtain ⟨u, hu, hau, hub⟩ := hP.between ha hb hab
  obtain ⟨v, hv, huv, hvb⟩ := hP.between hu hb hub
  refine ⟨kpair u v, kpair_mem_prod.mpr ⟨hu, hv⟩, ?_, ?_⟩
  · simpa only [pairFirst_kpair, pairSecond_kpair] using huv
  · intro x hx h
    have hxP := hEP x hx
    simp only [pairFirst_kpair, pairSecond_kpair] at h
    apply hg x hx
    constructor
    · rcases h.1 with hu' | re
      · exact hP.trans ha hu hxP hau hu'
      · exact re ▸ hau
    · rcases h.2 with hv' | re
      · exact hP.trans hxP hv hb hv' hvb
      · exact re.symm ▸ hvb

private theorem endpointSet_countable {P h a : V} (ha : a ∈ˢ hartogs omega)
    (hf : IsFunctionFrom h a (prod P P)) :
    intervalEndpointSet h ⊆ˢ P ∧ AtMostCountable (intervalEndpointSet h) := by
  have hc := atMostCountable_iff_cardinalLE_omega.mpr (mem_hartogs_iff.mp ha).2
  have hr : AtMostCountable (ran h) := atMostCountable_of_cover hc (value h)
    (fun _ hi => value_mem_ran hf.1 (hf.2.1.symm ▸ hi)) (by
      intro y hy
      obtain ⟨i, hi⟩ := mem_ran.mp hy
      exact ⟨i, hf.2.1 ▸ mem_dom.mpr ⟨y, hi⟩, value_eq_of_pair hf.1 hi⟩)
  refine ⟨?_, atMostCountable_binUnion (atMostCountable_image hr _) (atMostCountable_image hr _)⟩
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (pair_coords_mem (hf.2.2 p hp)).1
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (pair_coords_mem (hf.2.2 p hp)).2

/-- **Source:** Jech, Chapter 9, Lemma 9.14(a), p.115.
**Statement:** There is an internal sequence of nondegenerate closed
interval codes indexed by omega one, with all earlier endpoints outside
each later interval.
**Proof:** Nonseparability supplies an interval for every countable history.
Select an interval for each bounded history and form the ordinal recursion
graph for that selection.
**Formalization:** The output is an actual function into the square of
the ordered carrier, and avoidance tests both closed endpoints. -/
theorem suslin_sample_intervals (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {P : V} (hP : IsSuslinLineOn r P) :
    ∃ f, IsFunctionFrom f (hartogs omega) (prod P P) ∧
      (∀ i, i ∈ˢ hartogs omega → r (pairFirst (value f i)) (pairSecond (value f i))) ∧
      ∀ i j, j ∈ˢ hartogs omega → i ∈ˢ j →
        ¬ (OrderLE r (pairFirst (value f j)) (pairFirst (value f i)) ∧
          OrderLE r (pairFirst (value f i)) (pairSecond (value f j))) ∧
        ¬ (OrderLE r (pairFirst (value f j)) (pairSecond (value f i)) ∧
          OrderLE r (pairSecond (value f i)) (pairSecond (value f j))) := by
  let k : V := hartogs omega
  let Q := prod P P
  have hk : IsOrdinal k := hartogs_ordinal omega
  obtain ⟨g, hg, hsel⟩ := hAC.select (sequenceSpace Q k) Q
    (fun h p => r (pairFirst p) (pairSecond p) ∧ AvoidsClosedInterval r (intervalEndpointSet h) p)
    (by
      intro h hh
      obtain ⟨a, ha, hf⟩ := mem_sequenceSpace.mp hh
      obtain ⟨hP', hc⟩ := endpointSet_countable ha hf
      exact avoidance_gap hP hP' hc)
  let G := value g
  let f := recursionSequence G hk
  have hrs := recursionSequence_solution G hk
  have hf : IsFunctionFrom f k Q := recursion_solution_range hk hrs
    (fun _ ha _ hh => function_value_mem hg (mem_sequenceSpace.mpr ⟨_, ha, hh⟩))
  have hrestrict : ∀ i, i ∈ˢ k → IsFunctionFrom (restrict f i) i Q := by
    intro i hi
    exact ⟨restrict_isFunction hf.1 i, dom_restrict_eq_of_subset (hf.2.1.symm ▸ hk.subset_of_mem hi),
      Subset.trans (ran_mono (restrict_subset f i)) hf.2.2⟩
  have hspec : ∀ i, i ∈ˢ k →
      r (pairFirst (value f i)) (pairSecond (value f i)) ∧
        AvoidsClosedInterval r (intervalEndpointSet (restrict f i)) (value f i) := by
    intro i hi
    rw [hrs.2.2 i hi]
    exact hsel _ (mem_sequenceSpace.mpr ⟨i, hi, hrestrict i hi⟩)
  refine ⟨f, hf, fun i hi => (hspec i hi).1, ?_⟩
  intro i j hj hij
  have hR := hrestrict j hj
  have hvR : value f i ∈ˢ ran (restrict f j) := by
    rw [← value_restrict hf.1 (hf.2.1.symm ▸ hk.transitive _ _ hj hij) hij]
    exact value_mem_ran hR.1 (hR.2.1.symm ▸ hij)
  exact ⟨(hspec j hj).2 _ (mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨_, hvR, rfl⟩))),
    (hspec j hj).2 _ (mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨_, hvR, rfl⟩)))⟩

private theorem outside_endpoints {r : V → V → Prop} {P a b z : V}
    (hP : IsLinearOrderOn r P) (ha : a ∈ˢ P) (hb : b ∈ˢ P) (hz : z ∈ˢ P)
    (hab : r a b) (hout : ¬ (OrderLE r a z ∧ OrderLE r z b)) :
    r z a ∨ r b z := by
  rcases hP.trichotomy hz ha with hza | h | haz
  · exact Or.inl hza
  · subst z
    exact (hout ⟨Or.inr rfl, Or.inl hab⟩).elim
  · rcases hP.trichotomy hz hb with hzb | h | hbz
    · exact (hout ⟨Or.inl haz, Or.inl hzb⟩).elim
    · exact (hout ⟨Or.inl haz, Or.inr h⟩).elim
    · exact Or.inr hbz

/-- **Source:** Jech, Chapter 9, Lemma 9.14(a), p.115.
**Statement:** When both earlier endpoints lie outside a later closed
interval, the later interval lies strictly inside the earlier one,
or the open parts are disjoint.
**Proof:** Each earlier endpoint lies strictly to the left or strictly
to the right of the later interval. In the containment case the
earlier left endpoint is to the left and the earlier right endpoint is
to the right. In every other case the open parts are disjoint.
**Formalization:** Disjointness is expressed directly on the corresponding
internal open sets. -/
theorem suslin_interval_dichotomy {r : V → V → Prop} {P I J : V}
    (hP : IsLinearOrderOn r P) (hI : I ∈ˢ prod P P) (hJ : J ∈ˢ prod P P)
    (hj : r (pairFirst J) (pairSecond J))
    (hL : ¬ (OrderLE r (pairFirst J) (pairFirst I) ∧ OrderLE r (pairFirst I) (pairSecond J)))
    (hR : ¬ (OrderLE r (pairFirst J) (pairSecond I) ∧ OrderLE r (pairSecond I) (pairSecond J))) :
    SuslinIntervalLT r I J ∨ ∀ x, x ∈ˢ suslinOpenInterval r P I → ¬ x ∈ˢ suslinOpenInterval r P J := by
  obtain ⟨ha, hb⟩ := pair_coords_mem hI
  obtain ⟨hc, hd⟩ := pair_coords_mem hJ
  rcases outside_endpoints hP hc hd ha hj hL with hac | hda
  · rcases outside_endpoints hP hc hd hb hj hR with hbc | hdb
    · right
      intro x hx hx'
      obtain ⟨hxP, _, hxb⟩ := mem_orderInterval.mp hx
      have hcx := (mem_orderInterval.mp hx').2.1
      exact hP.toIsStrictOrderOn.asymm hxP hc (hP.trans hxP hb hc hxb hbc) hcx
    · exact Or.inl ⟨hac, hdb⟩
  · right
    intro x hx hx'
    obtain ⟨hxP, hax, _⟩ := mem_orderInterval.mp hx
    have hxd := (mem_orderInterval.mp hx').2.2
    exact hP.toIsStrictOrderOn.asymm hd hxP (hP.trans hd ha hxP hda hax) hxd

/-- **Source:** Jech, Chapter 9, Lemma 9.14(a), p.115.
**Statement:** Strict containment of interval codes puts the inner open
part inside the outer open part.
**Proof:** Transitivity transfers the two endpoint comparisons.
**Formalization:** The conclusion is literal inclusion of the open sets. -/
theorem suslinOpenInterval_subset {r : V → V → Prop} {P I J : V}
    (hP : IsLinearOrderOn r P) (hI : I ∈ˢ prod P P) (hJ : J ∈ˢ prod P P)
    (h : SuslinIntervalLT r I J) : suslinOpenInterval r P J ⊆ˢ suslinOpenInterval r P I := by
  obtain ⟨ha, hb⟩ := pair_coords_mem hI
  obtain ⟨hc, hd⟩ := pair_coords_mem hJ
  intro x hx
  obtain ⟨hxP, hcx, hxd⟩ := mem_orderInterval.mp hx
  exact mem_orderInterval.mpr ⟨hxP, hP.trans ha hc hxP h.1 hcx, hP.trans hxP hd hb hxd h.2⟩

end Jech.Chapter09
