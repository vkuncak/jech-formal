import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter10.MeasureContinuity
import Jech.Chapter10.RealValuedMeasurable

/-!
# Scales and the measure obstruction

A scale is a graph indexed by a cardinal whose values are functions from
$\omega$ to $\omega$. Its order is strict at all indices past some finite
ordinal, and every function on $\omega$ is eventually strictly dominated
by an entry of the scale.

In (10.15), row $n$ is the partition according to the value at coordinate $n$.
Choose a finite initial segment of each row missing mass at most $2^{-n-2}$.
The intersection of those initial segments has mass at least one half and
supplies pointwise boundedness on a set of indices of full cardinality.

<details class="proof" markdown="1">
<summary>Proof of the cutoff estimate and Lemma 10.16</summary>

The row is exhaustive, so continuity of the measure of its finite prefixes
supplies each cutoff. Take the least eligible cutoff in the order of $\omega$.
Countable subadditivity bounds the complement of the intersection by the sum
of the dyadic budgets, whose finite sums plus their last remaining radius equal
one half. Thus the intersection is positive. The cutoffs form a function $g$.
On an index in the intersection the scale function is at most $g$ everywhere.
But eventually every scale function above a fixed index is strictly greater
than $g$. A positive family has full cardinality and therefore cannot lie
below that index.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, strict eventual domination before Lemma 10.16, p.133.
**Definition:** The values of f are strictly below those of g at every coordinate at or past an internal natural cutoff.
**Rationale:** The exceptional coordinates form a finite initial segment.
**Formalization:** Coordinates and their values are members of internal omega. -/
def StrictEventuallyBelow (f g : V) : Prop :=
  ∃ i, i ∈ˢ (omega : V) ∧ ∀ n, n ∈ˢ (omega : V) → i ⊆ˢ n → value f n ∈ˢ value g n

/-- **Source:** Jech, Chapter 10, the scale definition before Lemma 10.16, p.133.
**Definition:** A scale is a cardinal-indexed strictly increasing and cofinal graph of natural sequences for eventual domination.
**Rationale:** Cofinality tests every natural sequence against the graph.
**Formalization:** The family and its members are internal function graphs. -/
structure IsDominatingScale (F k : V) : Prop where
  /-- Every entry is an internal natural sequence. -/
  function : IsFunctionFrom F k (functionSet omega omega)
  /-- Later entries eventually strictly dominate earlier entries. -/
  increasing : ∀ a, a ∈ˢ k → ∀ b, b ∈ˢ k → a ∈ˢ b → StrictEventuallyBelow (value F a) (value F b)
  /-- Every internal natural sequence is eventually strictly dominated. -/
  cofinal : ∀ g, IsFunctionFrom g omega omega → ∃ a, a ∈ˢ k ∧ StrictEventuallyBelow g (value F a)

/-- **Source:** Jech, Chapter 10, equation (10.15), p.133.
**Definition:** The row n and column j contain exactly the indices whose scale value at n equals j.
**Rationale:** Each row is a partition by a natural function value.
**Formalization:** Separation takes place on the actual cardinal of indices. -/
noncomputable def scaleMatrixEntry (F k n j : V) : V :=
  sep k (fun a => value (value F a) n = j)

/-- **Source:** Jech, Chapter 10, equation (10.15), p.133.
**Definition:** The scale matrix is the internal omega-sequence of its omega-indexed rows.
**Rationale:** Each row may be used directly in countable additivity and finite truncation.
**Formalization:** Both row and matrix are actual graphs. -/
noncomputable def scaleMatrix (F k : V) : V :=
  graph omega (fun n => graph omega (scaleMatrixEntry F k n))

/-- **Source:** Jech, Chapter 10, the rows of equation (10.15), p.133.
**Statement:** Each matrix row is a countable disjoint sequence of subsets whose union is the index carrier.
**Proof:** Every index has one natural value at the specified coordinate, hence lies in a unique entry of the row.
**Formalization:** Uses the rows evaluated in the actual graph. -/
theorem scaleMatrix_row {F k n : V} (hF : IsFunctionFrom F k (functionSet omega omega))
    (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (value (scaleMatrix F k) n) omega (power k) ∧
      IsDisjointSetSequence (value (scaleMatrix F k) n) ∧
      sUnion (ran (value (scaleMatrix F k) n)) = k := by
  rw [scaleMatrix, value_graph_on _ _ hn]
  refine ⟨graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset), ?_, ?_⟩
  · intro i hi j hj hne a ha hb
    rw [value_graph_on _ _ hi] at ha
    rw [value_graph_on _ _ hj] at hb
    exact hne ((mem_sep.mp ha).2.symm.trans (mem_sep.mp hb).2)
  · rw [ran_graph_eq_image]
    apply ext
    intro a
    constructor
    · intro ha
      obtain ⟨E, hE, haE⟩ := mem_sUnion.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hE
      exact (mem_sep.mp haE).1
    · intro ha
      have hj := function_value_mem (mem_functionSet.mp (function_value_mem hF ha)) hn
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨_, hj, rfl⟩, mem_sep.mpr ⟨ha, rfl⟩⟩

/-- **Source:** Jech, Chapter 10, equation (10.15), p.133.
**Statement:** A finite prefix union of a row consists of the indices whose coordinate is below the prefix length.
**Proof:** Expand membership in a prefix union, and use the defining equality in its unique matrix entry.
**Formalization:** The length belongs to omega; using a successor length gives the inclusive row cutoff in the source. -/
theorem mem_scaleMatrix_prefix {F k n l a : V} (hn : n ∈ˢ (omega : V)) (hl : l ∈ˢ (omega : V)) :
    a ∈ˢ setPrefixUnion (value (scaleMatrix F k) n) l ↔ a ∈ˢ k ∧ value (value F a) n ∈ˢ l := by
  rw [scaleMatrix, value_graph_on _ _ hn]
  constructor
  · intro ha
    obtain ⟨j, hj, haj⟩ := mem_setPrefixUnion.mp ha
    rw [value_graph_on _ _ ((ordinal_omega (V := V)).subset_of_mem hl j hj)] at haj
    obtain ⟨hak, he⟩ := mem_sep.mp haj
    exact ⟨hak, he.symm ▸ hj⟩
  · rintro ⟨ha, hl'⟩
    refine mem_setPrefixUnion.mpr ⟨_, hl', ?_⟩
    rw [value_graph_on _ _ ((ordinal_omega (V := V)).subset_of_mem hl _ hl')]
    exact mem_sep.mpr ⟨ha, rfl⟩

private theorem budget_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicOrdinalRadius n ∈ˢ (ennrealSet : V) :=
  mem_ennrealSet.mpr (Or.inl ⟨dyadicOrdinalRadius_mem hn, (dyadicOrdinalRadius_pos hn).1⟩)

private theorem geometric_budget {V : Type u} [SetTheory V] :
    ennSum (graph (omega : V) (fun n => dyadicOrdinalRadius (vsucc n))) ⊆ˢ dyadicOrdinalRadius empty := by
  let g := graph (omega : V) (fun n => dyadicOrdinalRadius (vsucc n))
  have hg : IsFunctionFrom g omega ennrealSet :=
    graph_isFunctionFrom (fun _ hn => budget_mem (vsucc_mem_omega hn))
  have he : ∀ n, n ∈ˢ (omega : V) → ennAdd (ennPartialSum g n) (dyadicOrdinalRadius n) =
      dyadicOrdinalRadius (empty : V) := by
    intro n hn
    apply natural_induction (fun n => ennAdd (ennPartialSum g n) (dyadicOrdinalRadius n) =
      dyadicOrdinalRadius empty) _ _ hn
    · rw [ennPartialSum_zero, ennZero_add (budget_mem empty_mem_omega)]
    · intro i hi ih
      rw [ennPartialSum_succ _ hi, ennAdd_assoc, show value g i = dyadicOrdinalRadius (vsucc i)
        from value_graph_on _ _ hi]
      change ennAdd (ennPartialSum g i)
        (realAdd (dyadicOrdinalRadius (vsucc i)) (dyadicOrdinalRadius (vsucc i))) = _
      rw [dyadicOrdinalRadius_double hi, ih]
  apply (ennSum_subset_iff (budget_mem empty_mem_omega)).mpr
  intro n hn
  rw [← he n hn]
  exact subset_ennAdd_left (ennPartialSum_mem hg hn) (budget_mem hn)

private theorem row_can_truncate {m S F n : V} (hm : IsNontrivialMeasure m S)
    (hF : IsFunctionFrom F S (functionSet omega omega)) (hn : n ∈ˢ (omega : V)) :
    ∃ j, j ∈ˢ (omega : V) ∧ value m (diff S (setPrefixUnion (value (scaleMatrix F S) n) (vsucc j)))
      ⊆ˢ dyadicOrdinalRadius (vsucc n) := by
  let e := dyadicOrdinalRadius (vsucc n)
  let b := realSub realOne e
  have he := dyadicOrdinalRadius_mem (vsucc_mem_omega hn)
  have eb := dyadicOrdinalRadius_le_one (vsucc_mem_omega hn)
  have hp := dyadicOrdinalRadius_pos (vsucc_mem_omega hn)
  have hb := realSub_mem_realSet real_zero_one_mem.2 he
  have hz : (realZero : V) ⊆ˢ b := by
    apply (realAdd_subset_iff real_zero_one_mem.1 hb he).mp
    rw [realZero_add he, realSub_add_cancel real_zero_one_mem.2 he]
    exact eb
  have hlt : RealLT b (realOne : V) := by
    apply (realSub_lt_iff_add real_zero_one_mem.2 he real_zero_one_mem.2).mpr
    have h := (realAdd_lt_iff real_zero_one_mem.1 he real_zero_one_mem.2).mpr hp
    rw [realZero_add real_zero_one_mem.2, realAdd_comm e] at h
    exact h
  have hrow := scaleMatrix_row hF hn
  have hbelow : ¬ value m (sUnion (ran (value (scaleMatrix F S) n))) ⊆ˢ b := by
    rw [hrow.2.2, hm.whole_eq]
    exact fun h => hlt.2 (Subset.antisymm hlt.1 h)
  obtain ⟨j, hj, hreach⟩ := total_measure_finite_prefix_reaches hm.toIsMeasureOn hrow.1
    (mem_ennrealSet.mpr (Or.inl ⟨hb, hz⟩)) hbelow
  let A := setPrefixUnion (value (scaleMatrix F S) n) (vsucc j)
  have hA := setPrefixUnion_subset hrow.1 (vsucc_mem_omega hj)
  have hAreal := probability_value_real hm.probability (mem_power.mpr hA)
  have hDreal := probability_value_real hm.probability (mem_power.mpr (sep_subset (a := S)
    (p := fun x => ¬ x ∈ˢ A)))
  refine ⟨j, hj, ?_⟩
  apply (realAdd_subset_iff hDreal he hAreal).mp
  change realAdd (value m (diff S A)) (value m A) ⊆ˢ realAdd e (value m A)
  rw [realAdd_comm (value m (diff S A)), probability_complement_add_eq_one hm.probability hA]
  have hjA : setPrefixUnion (value (scaleMatrix F S) n) j ⊆ˢ A := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_setPrefixUnion.mp hx
    exact mem_setPrefixUnion.mpr ⟨i, mem_vsucc.mpr (Or.inl hi), hxi⟩
  have hba := Subset.trans hreach (measure_monotone hm.toIsMeasureOn
    (mem_power.mpr (setPrefixUnion_subset hrow.1 hj)) (mem_power.mpr hA) hjA)
  rw [realAdd_comm e, ← realSub_add_cancel real_zero_one_mem.2 he]
  exact realAdd_mono_right hba

private noncomputable def scaleCutoff (m F S n : V) : V := by
  classical
  exact if h : ∃ j, j ∈ˢ (omega : V) ∧ value m (diff S (setPrefixUnion
      (value (scaleMatrix F S) n) (vsucc j))) ⊆ˢ dyadicOrdinalRadius (vsucc n) then
    Classical.choose (ordinal_class_least _ (fun _ hj => ordinal_natural hj.1) h) else empty

private theorem cutoff_spec {m F S n : V} (hm : IsNontrivialMeasure m S)
    (hF : IsFunctionFrom F S (functionSet omega omega)) (hn : n ∈ˢ (omega : V)) :
    scaleCutoff m F S n ∈ˢ (omega : V) ∧
    value m (diff S (setPrefixUnion (value (scaleMatrix F S) n) (vsucc (scaleCutoff m F S n))))
      ⊆ˢ dyadicOrdinalRadius (vsucc n) := by
  classical
  have he := row_can_truncate hm hF hn
  rw [scaleCutoff, dite_eq_left he]
  exact (Classical.choose_spec (ordinal_class_least _ (fun _ hj => ordinal_natural hj.1) he)).1

/-- **Source:** Jech, Chapter 10, the positive bounded intersection in the proof of Lemma 10.16, p.133.
**Statement:** The coordinate cutoffs of a scale family yield a set of measure at least one half on which the cutoffs bound every coordinate.
**Proof:** Each row misses at most its dyadic budget. Subadditivity and the geometric bound give mass at most one half to the complement of the intersection.
**Formalization:** Returns an internal cutoff graph and the actual separated intersection. No choice of arbitrary representatives is needed because the row cutoffs are least. -/
theorem scale_positive_bounded_set {m F S : V} (hm : IsNontrivialMeasure m S)
    (hF : IsFunctionFrom F S (functionSet omega omega)) :
    ∃ g B, IsFunctionFrom g omega omega ∧ B ⊆ˢ S ∧ dyadicOrdinalRadius empty ⊆ˢ value m B ∧
      ∀ a, a ∈ˢ B → ∀ n, n ∈ˢ (omega : V) → value (value F a) n ⊆ˢ value g n := by
  let c := scaleCutoff m F S
  let g := graph omega c
  let R := fun n => setPrefixUnion (value (scaleMatrix F S) n) (vsucc (c n))
  let B := sep S (fun a => ∀ n, n ∈ˢ (omega : V) → a ∈ˢ R n)
  let D := graph omega (fun n => diff S (R n))
  have hC : ∀ n, n ∈ˢ (omega : V) → c n ∈ˢ (omega : V) := fun _ hn => (cutoff_spec hm hF hn).1
  have hD : IsFunctionFrom D omega (power S) := graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset)
  have hcompl : sUnion (ran D) = diff S B := by
    rw [ran_graph_eq_image]
    apply ext
    intro a
    constructor
    · intro ha
      obtain ⟨X, hX, haX⟩ := mem_sUnion.mp ha
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hX
      obtain ⟨has, hnot⟩ := mem_diff.mp haX
      exact mem_diff.mpr ⟨has, fun hB => hnot ((mem_sep.mp hB).2 n hn)⟩
    · intro ha
      obtain ⟨has, hnot⟩ := mem_diff.mp ha
      have he : ∃ n, n ∈ˢ (omega : V) ∧ ¬ a ∈ˢ R n := by
        apply Classical.byContradiction
        intro hnone
        exact hnot (mem_sep.mpr ⟨has, fun n hn => Classical.byContradiction
          (fun hna => hnone ⟨n, hn, hna⟩)⟩)
      obtain ⟨n, hn, hna⟩ := he
      exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, mem_diff.mpr ⟨has, hna⟩⟩
  have hsub := (total_measure_isOuterMeasure hm.toIsMeasureOn).countable_subadd D hD
  rw [hcompl] at hsub
  have hbound : value m (diff S B) ⊆ˢ dyadicOrdinalRadius empty := by
    refine Subset.trans hsub (Subset.trans (ennSum_mono
      (graph_isFunctionFrom (fun _ hn => budget_mem (vsucc_mem_omega hn))) ?_) geometric_budget)
    intro n hn
    change value (graph omega (fun i => value m (value D i))) n ⊆ˢ
      value (graph omega (fun i => dyadicOrdinalRadius (vsucc i))) n
    simpa only [D, value_graph_on _ _ hn] using (cutoff_spec hm hF hn).2
  have hh := dyadicOrdinalRadius_mem (empty_mem_omega (V := V))
  have hB : B ⊆ˢ S := sep_subset
  have hBr := probability_value_real hm.probability (mem_power.mpr hB)
  have hmass : dyadicOrdinalRadius empty ⊆ˢ value m B := by
    apply (realAdd_subset_iff hh hBr hh).mp
    rw [dyadicOrdinalRadius_first_double]
    rw [← probability_complement_add_eq_one hm.probability hB]
    exact realAdd_mono (Subset.refl _) hbound
  refine ⟨g, B, graph_isFunctionFrom hC, hB, hmass, ?_⟩
  intro a ha n hn
  rw [show value g n = c n from value_graph_on _ _ hn]
  have hx := (mem_scaleMatrix_prefix hn (vsucc_mem_omega (hC n hn))).mp ((mem_sep.mp ha).2 n hn)
  rcases mem_vsucc.mp hx.2 with h | h
  · exact (ordinal_natural (hC n hn)).subset_of_mem h
  · exact h ▸ Subset.refl _

private theorem eventualBelow_trans {f g h : V}
    (hh : IsFunctionFrom h omega omega) (hfg : StrictEventuallyBelow f g)
    (hgh : StrictEventuallyBelow g h) : StrictEventuallyBelow f h := by
  obtain ⟨i, hi, hif⟩ := hfg
  obtain ⟨j, hj, hjg⟩ := hgh
  have hc : ∃ d, d ∈ˢ (omega : V) ∧ i ⊆ˢ d ∧ j ⊆ˢ d := by
    rcases (ordinal_natural hi).subset_total (ordinal_natural hj) with h | h
    · exact ⟨j, hj, h, Subset.refl _⟩
    · exact ⟨i, hi, Subset.refl _, h⟩
  obtain ⟨d, hd, hid, hjd⟩ := hc
  refine ⟨d, hd, fun n hn hdn => ?_⟩
  exact (ordinal_natural (function_value_mem hh hn)).transitive _ _
    (hjg n hn (Subset.trans hjd hdn)) (hif n hn (Subset.trans hid hdn))

/-- **Source:** Jech, Chapter 10, Lemma 10.16 (Banach–Kuratowski), p.133.
**Statement:** A cardinal admitting a strict eventual-domination scale is not real-valued measurable.
**Proof:** The positive cutoff intersection has full size, so it contains an index at or beyond the first scale entry eventually dominating the cutoff function. Pointwise boundedness at that index contradicts strict eventual domination.
**Formalization:** Uses the actual row matrix and cutoff intersection, and the exact cardinal-complete measure hypothesis. -/
theorem lemma_10_16 {F k : V} (hF : IsDominatingScale F k) : ¬ IsRealValuedMeasurableCardinal k := by
  intro hk
  obtain ⟨m, hm⟩ := hk.2.2
  obtain ⟨g, B, hg, hB, hmass, hpoint⟩ := scale_positive_bounded_set hm.toIsNontrivialMeasure hF.function
  have hpositive := (dyadicOrdinalRadius_pos (empty_mem_omega (V := V))).of_lt_of_subset hmass
  have hbig := hm.positive_equinumerous hk.1 hB hpositive
  obtain ⟨a, ha, hga⟩ := hF.cofinal g hg
  have hb : ∃ b, b ∈ˢ B ∧ ¬ b ∈ˢ a := by
    apply Classical.byContradiction
    intro hnone
    apply hk.1.not_cardinalLE_smaller ha
    exact hbig.symm.cardinalLE.trans (cardinalLE_of_subset (fun b hb =>
      Classical.byContradiction (fun h => hnone ⟨b, hb, h⟩)))
  obtain ⟨b, hb, hba⟩ := hb
  have hb' := hB b hb
  have hgb : StrictEventuallyBelow g (value F b) := by
    rcases (hk.1.ordinal.mem ha).trichotomy (hk.1.ordinal.mem hb') with hab | he | hbmem
    · exact eventualBelow_trans (mem_functionSet.mp (function_value_mem hF.function hb')) hga (hF.increasing a ha b hb' hab)
    · exact he ▸ hga
    · exact (hba hbmem).elim
  obtain ⟨i, hi, hgi⟩ := hgb
  exact (ordinal_natural (function_value_mem hg hi)).not_mem_self
    (hpoint b hb i hi _ (hgi i hi (Subset.refl _)))

end Jech.Chapter10
