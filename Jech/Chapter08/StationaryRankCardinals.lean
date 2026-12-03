import Jech.Chapter08.StationaryRankCofinality

/-!
# Cardinal orders and the first large-cardinal thresholds

## Exercise 8.14

**Statement.** For a regular uncountable cardinal $\kappa$,
$o(\kappa)\geq\kappa$ if and only if $\kappa$ is weakly
inaccessible, and $o(\kappa)\geq\kappa+1$ if and only if
$\kappa$ is weakly Mahlo.

The successor in the second inequality is the **ordinal**
successor. The result concerns the height of the stationary
reflection relation, rather than cardinal exponentiation or a
successor cardinal.

Every regular cofinality below $\kappa$ supplies a stationary
set whose order is its regular-cardinal index. Thus the index
of $\kappa$ is always a lower bound for its stationary order.
When the smaller regular cardinals are nonstationary, this lower
bound is exact. On a stationary set of positive limit ordinals
avoiding regular cardinals, cofinality is regressive. Fodor's
theorem therefore finds a stationary part of constant
cofinality, and Exercise 8.13 bounds the order of the original
set by the index of that smaller regular cardinal.

<details class="proof" markdown="1">
<summary>Solution and the role of regular reflection points</summary>

At a successor cardinal, the smaller regular cardinals are
bounded by its predecessor cardinal. Their enumeration index
is therefore strictly below the successor cardinal. The exact
nonstationary-regular calculation makes the stationary order
strictly smaller as well.

At a weakly inaccessible cardinal, successor alephs are
unbounded below it and are regular. Hence the smaller regular
cardinals have order type $\kappa$, giving the first threshold.
If they are themselves stationary, every smaller regular
cofinality class precedes them in the reflection relation:
above that fixed cofinality, a regular point has larger
cofinality. Their order is therefore at least $\kappa$, so
the height is at least $\kappa+1$.

Conversely, if the regular points are nonstationary, the exact
height calculation gives at most $\kappa$, ruling out the
second threshold. This proves both equivalences. Nothing here
asserts that either kind of large cardinal exists.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem rankCardinals_limit {k : V} (hk : IsRegularCardinal k) : IsLimitOrdinal k :=
  infinite_cardinal_isLimit hk.1 ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)

private theorem rankCardinals_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 8, first inequality in Exercise 8.14, p.104.
**Statement:** The index of the regular cardinals below a regular uncountable cardinal is at most its stationary order.
**Proof:** Every index in that ordinal is the attained rank of its corresponding stationary cofinality class.
**Formalization:** The lower bound is ordinal inclusion into the actual rank-range height. -/
theorem regularCardinalIndex_le_stationaryOrder (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    regularCardinalIndex k ⊆ˢ stationaryCardinalOrder hAC k := by
  intro a ha
  obtain ⟨l, hl, hlr, he⟩ := (mem_regularCardinalIndex hk.1.ordinal).mp ha
  have h := stationaryRank_lt_cardinalOrder hAC hk hu (isStationary_cofinalityClass hk hlr hl)
  rw [stationaryRank_cofinality hAC hk hu hlr hl] at h
  exact he.symm ▸ h

/-- **Source:** Jech, Chapter 8, pressing-down argument for Exercise 8.14, p.104.
**Statement:** If the smaller regular cardinals are nonstationary, every stationary set has a stationary part of some constant infinite regular cofinality.
**Proof:** Intersect with a club avoiding regular cardinals and the positive-limit club; cofinality is then strictly below the argument, so its actual graph has a stationary constant fibre by Fodor.
**Formalization:** Retains the subset witness, regularity of the selected cofinality, and exact membership in its cofinality class. -/
theorem stationary_constant_cofinality_of_regulars_nonstationary (hAC : AxiomOfChoice V)
    {k S : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hn : ¬ IsStationary k (regularCardinalsBelow k)) (hS : IsStationary k S) :
    ∃ l, l ∈ˢ k ∧ IsRegularCardinal l ∧
      ∃ T, IsStationary k T ∧ T ⊆ˢ S ∧ T ⊆ˢ cofinalityClass k l := by
  obtain ⟨D, hD, hav⟩ := (nonstationary_iff_avoidingClub (sep_subset : regularCardinalsBelow k ⊆ˢ k)).mp hn
  have hL := isClub_limitPoints hk hu (isClub_whole (rankCardinals_limit hk)).unbounded
  let A := inter (inter S D) (limitPoints k k)
  have hA : IsStationary k A := (hS.inter_club hD hk hu).inter_club hL hk hu
  have hprops : ∀ a, a ∈ˢ A → IsRegularCardinal (cofinality a) ∧ cofinality a ∈ˢ a := by
    intro a ha
    have hd := mem_inter.mp ha
    have hp := (mem_limitPoints.mp hd.2).2
    have hr := cofinality_regular hp.1 hp.2.1
    refine ⟨hr, hr.1.ordinal.mem_of_subset_of_ne hp.1.1 (cofinality_le hp.1 hp.2.1) ?_⟩
    intro he
    exact hav a (mem_regularCardinalsBelow.mpr ⟨hA.subset a ha, he ▸ hr⟩) (mem_inter.mp hd.1).2
  have hf : IsRegressiveOn (graph A cofinality) A := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [value_graph_on _ _ ha]
      exact (hprops a ha).1.1.ordinal
    · intro a ha _
      rw [value_graph_on _ _ ha]
      exact (hprops a ha).2
  obtain ⟨l, hl, hT⟩ := fodor_fibre hAC hk hu hA hf
  obtain ⟨a, ha⟩ := hT.inhabited (rankCardinals_limit hk)
  have hd := mem_stationaryFiber.mp ha
  have he : cofinality a = l := (value_graph_on A cofinality hd.1).symm.trans hd.2
  refine ⟨l, hl, he ▸ (hprops a hd.1).1, stationaryFiber (graph A cofinality) A l, hT, ?_, ?_⟩
  · intro x hx
    exact (mem_inter.mp (mem_inter.mp (mem_stationaryFiber.mp hx).1).1).1
  · intro x hx
    have hp := mem_stationaryFiber.mp hx
    exact mem_cofinalityClass.mpr ⟨hA.subset x hp.1,
      (value_graph_on A cofinality hp.1).symm.trans hp.2⟩

/-- **Source:** Jech, Chapter 8, rank bound when regular points are nonstationary, p.104.
**Statement:** Under that nonstationarity hypothesis, every stationary set has order strictly below the regular-cardinal index of the ambient cardinal.
**Proof:** Restrict to the stationary constant-cofinality part and apply the exact cofinality-class rank theorem.
**Formalization:** Uses rank antitonicity under stationary subset restriction. -/
theorem stationaryRank_lt_regularIndex_of_nonstationary_regulars (hAC : AxiomOfChoice V)
    {k S : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hn : ¬ IsStationary k (regularCardinalsBelow k)) (hS : IsStationary k S) :
    stationaryRank hAC hk hu S ∈ˢ regularCardinalIndex k := by
  obtain ⟨l, hl, hlr, T, hT, hTS, hTE⟩ :=
    stationary_constant_cofinality_of_regulars_nonstationary hAC hk hu hn hS
  have hle := stationaryRank_antitone hAC hk hu hT hS hTS
  rw [stationaryRank_cofinality_subset hAC hk hu hlr hl hT hTE] at hle
  exact rankCardinals_le_lt (stationaryRank_ordinal hAC hk hu hS)
    (regularCardinalIndex_ordinal hlr.1.ordinal) (regularCardinalIndex_ordinal hk.1.ordinal)
    hle (regularCardinalIndex_lt hlr hk.1.ordinal hl)

/-- **Source:** Jech, Chapter 8, height calculation in Exercise 8.14, p.104.
**Statement:** If the smaller regular cardinals are nonstationary, the stationary order equals their enumeration order type.
**Proof:** The cofinality classes give the lower bound; every stationary rank lies strictly below the index, giving the reverse inclusion in the height recursion.
**Formalization:** Establishes an exact equality between the two independently constructed ordinals. -/
theorem stationaryOrder_eq_regularIndex_of_nonstationary_regulars (hAC : AxiomOfChoice V)
    {k : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hn : ¬ IsStationary k (regularCardinalsBelow k)) :
    stationaryCardinalOrder hAC k = regularCardinalIndex k := by
  apply Subset.antisymm ?_ (regularCardinalIndex_le_stationaryOrder hAC hk hu)
  rw [stationaryCardinalOrder_equation hAC hk hu]
  intro a ha
  obtain ⟨b, hb, hab⟩ := mem_sUnion.mp ha
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hb
  exact (IsOrdinal.succ_subset_iff (regularCardinalIndex_ordinal hk.1.ordinal)).mpr
    (stationaryRank_lt_regularIndex_of_nonstationary_regulars hAC hk hu hn
      (mem_stationarySubsets.mp hS)) _ hab

/-- **Source:** Jech, Chapter 8, successor-cardinal case of Exercise 8.14, p.104.
**Statement:** Every regular cardinal below a cardinal successor is at most its predecessor cardinal, so the regular set is bounded by that predecessor's ordinal successor.
**Proof:** Hartogs membership gives an injection into the predecessor; initial-cardinal comparison turns it into ordinal inclusion.
**Formalization:** Distinguishes the ordinal successor bounding the set from the larger cardinal successor. -/
theorem regularCardinalsBelow_successor_bound {l : V} (hl : IsCardinal l) :
    regularCardinalsBelow (cardinalSuccessor l) ⊆ˢ vsucc l := by
  intro m hm
  have hd := mem_regularCardinalsBelow.mp hm
  have hle := (cardinalLE_iff_subset_of_cardinals hd.2.1 hl).mp (mem_hartogs_iff.mp hd.1).2
  rcases (hd.2.1.ordinal.subset_iff hl.ordinal).mp hle with he | hml
  · exact he.symm ▸ self_mem_vsucc l
  · exact mem_vsucc.mpr (Or.inl hml)

/-- **Source:** Jech, Chapter 8, no stationary regular set below a successor cardinal, p.104.
**Statement:** The smaller regular cardinals are nonstationary below every infinite successor cardinal.
**Proof:** The club tail strictly above the predecessor cardinal avoids all smaller regular cardinals.
**Formalization:** Produces the avoiding club directly. -/
theorem regularCardinalsBelow_successor_nonstationary {l : V} (hl : IsCardinal l)
    (hω : (omega : V) ⊆ˢ l) :
    ¬ IsStationary (cardinalSuccessor l) (regularCardinalsBelow (cardinalSuccessor l)) := by
  have hs := cardinalSuccessor_isCardinal l
  have hls := cardinalSuccessor_gt hl.ordinal
  have hlim := infinite_cardinal_isLimit hs ((ordinal_infinite_iff_omega_subset hs.ordinal).mpr
    (Subset.trans hω (hs.ordinal.subset_of_mem hls)))
  apply (nonstationary_iff_avoidingClub sep_subset).mpr
  refine ⟨finalSegment (cardinalSuccessor l) l, isClub_finalSegment hlim hls, ?_⟩
  intro m hm htail
  have hbound := regularCardinalsBelow_successor_bound hl m hm
  have hlm := (mem_finalSegment.mp htail).2
  rcases mem_vsucc.mp hbound with hml | he
  · exact hl.ordinal.mem_asymm hml hlm
  · exact hl.ordinal.not_mem_self (he ▸ hlm)

/-- **Source:** Jech, Chapter 8, successor height is below its cardinal, p.104.
**Statement:** The regular-cardinal index of an infinite cardinal successor is strictly below that successor.
**Proof:** Its regular set lies in the predecessor's ordinal successor; this ordinal is still strictly below the infinite successor cardinal.
**Formalization:** Uses the inherited order-type bound rather than identifying cardinal and ordinal successor. -/
theorem regularCardinalIndex_successor_lt {l : V} (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    regularCardinalIndex (cardinalSuccessor l) ∈ˢ cardinalSuccessor l := by
  have hs := cardinalSuccessor_isCardinal l
  have hls := cardinalSuccessor_gt hl.ordinal
  have hlim := infinite_cardinal_isLimit hs ((ordinal_infinite_iff_omega_subset hs.ordinal).mpr
    (Subset.trans hω (hs.ordinal.subset_of_mem hls)))
  have hle : regularCardinalIndex (cardinalSuccessor l) ⊆ˢ vsucc l :=
    orderType_subset_ordinal_le hl.ordinal.succ (regularCardinalsBelow_successor_bound hl)
  exact rankCardinals_le_lt (regularCardinalIndex_ordinal hs.ordinal) hl.ordinal.succ hs.ordinal
    hle (hlim.succ_mem hls)

/-- **Source:** Jech, Chapter 8, weak-inaccessible case of Exercise 8.14, p.104.
**Statement:** The smaller regular cardinals are unbounded below a weakly inaccessible cardinal.
**Proof:** The cardinal is an aleph fixed point; successor alephs at smaller indices remain below it, are regular by Choice, and exceed those indices.
**Formalization:** Uses explicit successor-regularity and an actual cofinal-subset predicate. -/
theorem regularCardinalsBelow_cofinal (hAC : AxiomOfChoice V) {k : V} (hk : IsWeaklyInaccessible k) :
    IsCofinalSubset (regularCardinalsBelow k) k := by
  apply (cofinalSubset_iff_above hk.1.1.ordinal sep_subset).mpr
  intro a ha
  have hao := hk.1.1.ordinal.mem ha
  have hsa := (rankCardinals_limit hk.1).succ_mem ha
  have hbound := aleph_strict hao.succ hk.1.1.ordinal hsa
  rw [weaklyInaccessible_aleph_fixed hk] at hbound
  exact ⟨aleph (vsucc a), mem_regularCardinalsBelow.mpr
    ⟨hbound, aleph_succ_regular hAC hao⟩,
    aleph_extensive hao.succ a (self_mem_vsucc a)⟩

/-- **Source:** Jech, Chapter 8, weak-inaccessible enumeration index, p.104.
**Statement:** A weakly inaccessible cardinal is its own index in the infinite regular-cardinal enumeration.
**Proof:** Its regular-cardinal set is cofinal and hence equinumerous with it, while the inherited order type is at most it; initiality excludes a smaller type.
**Formalization:** The cofinal-set and order-type bijections are actual internal graphs. -/
theorem regularCardinalIndex_weaklyInaccessible (hAC : AxiomOfChoice V) {k : V}
    (hk : IsWeaklyInaccessible k) : regularCardinalIndex k = k := by
  have hW : IsWellOrderOn Mem (regularCardinalsBelow k) := hk.1.1.ordinal.wellOrder.mono sep_subset
  have he : EquinumerousSets (regularCardinalIndex k) k :=
    (show EquinumerousSets (regularCardinalsBelow k) (regularCardinalIndex k) from
      ⟨orderTypeMap Mem (regularCardinalsBelow k), (orderTypeMap_isomorphism hW).1⟩).symm.trans
      (regular_unbounded_equinumerous hk.1 (regularCardinalsBelow_cofinal hAC hk))
  rcases ((regularCardinalIndex_ordinal hk.1.1.ordinal).subset_iff hk.1.1.ordinal).mp
      (regularCardinalIndex_le hk.1.1.ordinal) with h | h
  · exact h
  · exact (hk.1.1.2 _ h he.symm).elim

/-- **Source:** Jech, Chapter 8, first equivalence in Exercise 8.14, p.104.
**Statement:** A regular uncountable cardinal has stationary order at least itself exactly when it is weakly inaccessible.
**Proof:** A successor cardinal has nonstationary bounded regular points and hence smaller order; at a weakly inaccessible, its full regular index supplies the lower bound.
**Formalization:** The limit/successor cardinal dichotomy is proved from the aleph enumeration. -/
theorem stationaryOrder_ge_self_iff_weaklyInaccessible (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    k ⊆ˢ stationaryCardinalOrder hAC k ↔ IsWeaklyInaccessible k := by
  constructor
  · intro hle
    refine ⟨hk, hu, ?_⟩
    rcases infinite_cardinal_successor_or_limit hk.1 hk.2.1 with hs | hl
    · obtain ⟨a, ha, he⟩ := hs
      have he' : k = cardinalSuccessor (aleph a) := he.trans (aleph_succ ha)
      have hn := regularCardinalsBelow_successor_nonstationary (aleph_cardinal ha) (omega_subset_aleph ha)
      rw [← he'] at hn
      have hheight := stationaryOrder_eq_regularIndex_of_nonstationary_regulars hAC hk hu hn
      rw [hheight] at hle
      have hlt := regularCardinalIndex_successor_lt (aleph_cardinal ha) (omega_subset_aleph ha)
      rw [← he'] at hlt
      exact ((regularCardinalIndex_ordinal hk.1.ordinal).not_mem_self (hle _ hlt)).elim
    · exact hl
  · intro hi
    have h := regularCardinalIndex_le_stationaryOrder hAC hk hu
    rw [regularCardinalIndex_weaklyInaccessible hAC hi] at h
    exact h

/-- **Source:** Jech, Chapter 8, regular points as an upper stationary set in Exercise 8.14, p.104.
**Statement:** Every smaller regular cofinality class precedes the stationary set of smaller regular cardinals.
**Proof:** On the club tail above the fixed cofinality, each regular point has strictly larger cofinality and therefore belongs to the computed trace.
**Formalization:** Gives the exact club-witnessed stationary comparison. -/
theorem cofinalityClass_below_regulars {k l : V} (hk : IsRegularCardinal k)
    (hl : IsRegularCardinal l) (hlk : l ∈ˢ k)
    (hR : IsStationary k (regularCardinalsBelow k)) :
    StationaryBelow k (cofinalityClass k l) (regularCardinalsBelow k) := by
  apply stationaryBelow_iff_club.mpr
  refine ⟨isStationary_cofinalityClass hk hl hlk, hR,
    finalSegment k l, isClub_finalSegment (rankCardinals_limit hk) hlk, ?_⟩
  intro a ha ht
  have hd := mem_regularCardinalsBelow.mp ha
  apply (mem_trace_cofinalityClass_iff hk.1.ordinal hl).mpr
  exact ⟨hd.1, hd.2.2.2.symm ▸ (mem_finalSegment.mp ht).2⟩

/-- **Source:** Jech, Chapter 8, second threshold in Exercise 8.14, p.104.
**Statement:** A regular uncountable cardinal has stationary order at least its ordinal successor exactly when it is weakly Mahlo.
**Proof:** Stationary regular points have rank at least the full regular index at a weakly inaccessible; conversely a nonstationary regular set makes the height at most the ambient cardinal.
**Formalization:** The successor is vsucc, and both large-cardinal definitions remain conditional predicates. -/
theorem stationaryOrder_ge_successor_iff_weaklyMahlo (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    vsucc k ⊆ˢ stationaryCardinalOrder hAC k ↔ IsWeaklyMahlo k := by
  classical
  constructor
  · intro hle
    have hi := (stationaryOrder_ge_self_iff_weaklyInaccessible hAC hk hu).mp
      (Subset.trans (fun x hx => mem_vsucc.mpr (Or.inl hx)) hle)
    refine ⟨hi, ?_⟩
    apply Classical.byContradiction
    intro hn
    have hheight := stationaryOrder_eq_regularIndex_of_nonstationary_regulars hAC hk hu hn
    have hmem := hle k (self_mem_vsucc k)
    rw [hheight] at hmem
    exact hk.1.ordinal.not_mem_self (regularCardinalIndex_le hk.1.ordinal _ hmem)
  · intro hm
    have hbound : regularCardinalIndex k ⊆ˢ stationaryRank hAC hk hu (regularCardinalsBelow k) := by
      intro a ha
      obtain ⟨l, hl, hlr, he⟩ := (mem_regularCardinalIndex hk.1.ordinal).mp ha
      have hlt := stationaryRank_strict hAC hk hu (cofinalityClass_below_regulars hk hlr hl hm.2)
      rw [stationaryRank_cofinality hAC hk hu hlr hl] at hlt
      exact he.symm ▸ hlt
    rw [regularCardinalIndex_weaklyInaccessible hAC hm.1] at hbound
    apply (IsOrdinal.succ_subset_iff (stationaryCardinalOrder_ordinal hAC k)).mpr
    exact rankCardinals_le_lt hk.1.ordinal (stationaryRank_ordinal hAC hk hu hm.2)
      (stationaryCardinalOrder_ordinal hAC k) hbound
      (stationaryRank_lt_cardinalOrder hAC hk hu hm.2)

/-- **Source:** Jech, Chapter 8, complete Exercise 8.14, p.104.
**Statement:** The two stationary-order thresholds characterize weak inaccessibility and weak Mahloness, respectively.
**Proof:** Combine the two separately proved equivalences.
**Formalization:** States both source clauses together with the ambient regular uncountable hypotheses. -/
theorem exercise_8_14 (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    (k ⊆ˢ stationaryCardinalOrder hAC k ↔ IsWeaklyInaccessible k) ∧
      (vsucc k ⊆ˢ stationaryCardinalOrder hAC k ↔ IsWeaklyMahlo k) :=
  ⟨stationaryOrder_ge_self_iff_weaklyInaccessible hAC hk hu,
    stationaryOrder_ge_successor_iff_weaklyMahlo hAC hk hu⟩

/-!
## The first orders

The regular-cardinal enumeration begins with $\omega$ and
$\omega_1$. Their indices are zero and one. More generally,
when $\lambda$ is regular, passing to its cardinal successor
adjoins exactly one regular-cardinal position: $\lambda$
itself. No cardinal lies strictly between the two.

The earlier calculation already gave $o(E^\kappa_\omega)=0$.
It now also gives $o(E^\kappa_{\omega_1})=1$ whenever
$\omega_1<\kappa$. At the first two uncountable cardinals,
the regular points are nonstationary, so their stationary
orders equal their regular indices:

$$o(\aleph_1)=1,\qquad o(\aleph_2)=2.$$

<details class="proof" markdown="1">
<summary>Computing the initial values</summary>

There is no infinite regular cardinal below $\omega$, so its
index is empty. For a regular $\lambda$, every regular
cardinal below $\lambda^+$ is either below $\lambda$ or
equal to it. The exact membership description of regular
indices therefore identifies the new index with the ordinal
successor of the old one. Apply this once and twice, and use
the exact successor-cardinal height formula.

</details>
-/

/-- **Source:** Jech, Chapter 8, zero order and regular-enumeration convention, pp.100,104.
**Statement:** Omega has regular-cardinal index zero.
**Proof:** An infinite regular cardinal below omega would both contain omega and belong to it.
**Formalization:** Proves emptiness through the exact index membership characterization. -/
theorem regularCardinalIndex_omega : regularCardinalIndex (omega : V) = empty := by
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨l, hl, hlr, _⟩ := (mem_regularCardinalIndex ordinal_omega).mp ha
    exact (hlr.1.ordinal.not_mem_self (hlr.2.1 l hl)).elim
  · intro ha
    exact (not_mem_empty a ha).elim

/-- **Source:** Jech, Chapter 8, initial stationary-order examples, p.100.
**Statement:** The cardinal successor of a regular cardinal has regular index equal to the ordinal successor of that regular cardinal's index.
**Proof:** Its smaller regular cardinals are precisely the previously smaller regulars together with the predecessor cardinal itself.
**Formalization:** Follows both directions of the actual ordinal-index membership test. -/
theorem regularCardinalIndex_successor {l : V} (hl : IsRegularCardinal l) :
    regularCardinalIndex (cardinalSuccessor l) = vsucc (regularCardinalIndex l) := by
  have hs := cardinalSuccessor_isCardinal l
  have hls := cardinalSuccessor_gt hl.1.ordinal
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨m, hm, hmr, he⟩ := (mem_regularCardinalIndex hs.ordinal).mp ha
    have hle := (cardinalLE_iff_subset_of_cardinals hmr.1 hl.1).mp (mem_hartogs_iff.mp hm).2
    rcases (hmr.1.ordinal.subset_iff hl.1.ordinal).mp hle with heml | hml
    · exact mem_vsucc.mpr (Or.inr (he.trans (congrArg regularCardinalIndex heml)))
    · exact mem_vsucc.mpr (Or.inl ((mem_regularCardinalIndex hl.1.ordinal).mpr ⟨m, hml, hmr, he⟩))
  · intro ha
    rcases mem_vsucc.mp ha with hm | he
    · obtain ⟨m, hml, hmr, he⟩ := (mem_regularCardinalIndex hl.1.ordinal).mp hm
      exact (mem_regularCardinalIndex hs.ordinal).mpr
        ⟨m, hs.ordinal.transitive l m hls hml, hmr, he⟩
    · exact (mem_regularCardinalIndex hs.ordinal).mpr ⟨l, hls, hl, he⟩

/-- **Source:** Jech, Chapter 8, successor-cardinal order examples, p.100.
**Statement:** The stationary order of an infinite cardinal successor equals its regular-cardinal index.
**Proof:** Choice gives regularity of the successor, and its smaller regular points are nonstationary by the explicit predecessor bound.
**Formalization:** Applies the exact nonstationary-regular height theorem with all ambient hypotheses derived. -/
theorem stationaryOrder_cardinalSuccessor (hAC : AxiomOfChoice V) {l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    stationaryCardinalOrder hAC (cardinalSuccessor l) = regularCardinalIndex (cardinalSuccessor l) := by
  have hs := cardinalSuccessor_regular hAC hl hω
  have hu := rankCardinals_le_lt ordinal_omega hl.ordinal hs.1.ordinal hω (cardinalSuccessor_gt hl.ordinal)
  exact stationaryOrder_eq_regularIndex_of_nonstationary_regulars hAC hs hu
    (regularCardinalsBelow_successor_nonstationary hl hω)

private theorem rankCardinals_alephOne : aleph (vnat 1 : V) = cardinalSuccessor (omega : V) := by
  change aleph (vsucc (empty : V)) = cardinalSuccessor omega
  rw [aleph_succ ordinal_empty, aleph_zero]

private theorem rankCardinals_alephTwo :
    aleph (vnat 2 : V) = cardinalSuccessor (aleph (vnat 1 : V)) := by
  change aleph (vsucc (vnat 1 : V)) = cardinalSuccessor (aleph (vnat 1 : V))
  exact aleph_succ (ordinal_natural (vnat_mem_omega 1))

/-- **Source:** Jech, Chapter 8, example o(E of cofinality omega one)=1, p.100.
**Statement:** In any regular cardinal above aleph one, the stationary cofinality-aleph-one class has order one.
**Proof:** Its order is the regular index of aleph one, obtained by taking the successor of omega's zero index.
**Formalization:** The cofinality class and the output natural ordinal are actual sets. -/
theorem stationaryRank_cofinality_omegaOne (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hone : aleph (vnat 1 : V) ∈ˢ k) :
    stationaryRank hAC hk hu (cofinalityClass k (aleph (vnat 1 : V))) = vnat 1 := by
  have hr : IsRegularCardinal (aleph (vnat 1 : V)) := aleph_succ_regular hAC ordinal_empty
  rw [stationaryRank_cofinality hAC hk hu hr hone, rankCardinals_alephOne,
    regularCardinalIndex_successor (show IsRegularCardinal (omega : V) from
      ⟨omega_isCardinal, Subset.refl _, cofinality_omega⟩), regularCardinalIndex_omega]
  rfl

/-- **Source:** Jech, Chapter 8, example o(aleph one)=1, p.100.
**Statement:** Aleph one has stationary order one.
**Proof:** Its order is its regular index; exactly omega precedes it among infinite regular cardinals.
**Formalization:** Uses proved successor regularity with explicit Choice and computes the internal ordinal height. -/
theorem stationaryCardinalOrder_aleph_one (hAC : AxiomOfChoice V) :
    stationaryCardinalOrder hAC (aleph (vnat 1 : V)) = vnat 1 := by
  rw [rankCardinals_alephOne, stationaryOrder_cardinalSuccessor hAC omega_isCardinal (Subset.refl _),
    regularCardinalIndex_successor (show IsRegularCardinal (omega : V) from
      ⟨omega_isCardinal, Subset.refl _, cofinality_omega⟩), regularCardinalIndex_omega]
  rfl

/-- **Source:** Jech, Chapter 8, example o(aleph two)=2, p.100.
**Statement:** Aleph two has stationary order two.
**Proof:** Its regular index is the successor of aleph one's index, and its stationary order equals that index because it is a successor cardinal.
**Formalization:** Computes two ordinal successors of the internal empty set, preserving the source's distinction from cardinal successor. -/
theorem stationaryCardinalOrder_aleph_two (hAC : AxiomOfChoice V) :
    stationaryCardinalOrder hAC (aleph (vnat 2 : V)) = vnat 2 := by
  have h1o := ordinal_natural (vnat_mem_omega (V := V) 1)
  have h1r : IsRegularCardinal (aleph (vnat 1 : V)) := aleph_succ_regular hAC ordinal_empty
  rw [rankCardinals_alephTwo, stationaryOrder_cardinalSuccessor hAC (aleph_cardinal h1o)
    (omega_subset_aleph h1o), regularCardinalIndex_successor h1r,
    rankCardinals_alephOne, regularCardinalIndex_successor (show IsRegularCardinal (omega : V) from
      ⟨omega_isCardinal, Subset.refl _, cofinality_omega⟩), regularCardinalIndex_omega]
  rfl

end Jech.Chapter08
