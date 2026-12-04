import Jech.Chapter09.OrdinalSequenceTrees
import Jech.Chapter09.TreeRationalOrder
import Jech.Chapter04.RealOrdinalCutsBridge

/-!
# Rational sequences with room to extend

The Aronszajn construction builds a tree whose nodes are bounded
increasing sequences of rational numbers. Merely saying that every
entry is less than a rational $q$ is not enough to append $q$ strictly
above the supremum: an increasing sequence might already converge to
$q$. We therefore keep an explicit **gap**. A gap below $q$ means that
some rational $r<q$ bounds every earlier value.

We use positive rational entries and include zero when taking the
supremum of an empty sequence. This is a harmless refinement of the
existence construction: it supplies the root with value zero, and it
will make the real-valued map in Exercise 9.8 defined and strictly
increasing at the root as well as at all other nodes. No assertion
about an undefined real supremum of the empty set is needed.

At every position of a node, the new rational lies strictly above a
common bound for its entire earlier prefix. In particular the sequence
is strictly increasing. More importantly, this stronger property
survives restrictions and unions of compatible nodes. At a successor
step we can append a rational while retaining a gap below any prescribed
rational which is strictly above the old supremum.

<details class="proof" markdown="1">
<summary>Why the gap invariant is preserved</summary>

If all old entries lie below $r<q$, choose $v,w$ with
$r<v<w<q$. Appending $v$ leaves the old comparisons unchanged,
and the last position has the required gap witnessed by $r$.
All entries of the new sequence lie below $w$, so it still has
a gap below $q$. For a restriction, the same upper bound works
and restricting an earlier prefix twice changes nothing.

The values at two different positions are different because ordinal
positions are comparable and the corresponding rational values are
strictly ordered. Thus each node already gives an actual injection
from its length into the rational carrier. These elementary facts are
proved before selecting any levels; they consume no Choice.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the rational bounds in the proof of Theorem 9.16, pp.116–117.
**Definition:** A positive rational upper bound is strictly above every value at a position in the actual graph domain.
**Rationale:** The zero bound for the root is handled by requiring positive bounds.
**Formalization:** This is a predicate on the internal graph and the internal rational carrier, without asserting functionality. -/
def IsRationalSequenceUpper (s q : V) : Prop :=
  q ∈ˢ rationalOrdinalSet ∧ TreeRationalLT rationalOrdinalZero q ∧
    ∀ i, i ∈ˢ dom s → TreeRationalLT (value s i) q

/-- **Source:** Jech, Chapter 9, the strict supremum bound in equations (9.10)–(9.11).
**Definition:** A sequence has a gap below a rational when a strictly smaller positive rational already bounds every entry.
**Rationale:** A pointwise strict bound alone need not be strictly above a limit supremum.
**Formalization:** Both rational witnesses and every sequence value remain internal sets; the exact real-supremum interpretation is established separately. -/
def HasRationalSequenceGap (s q : V) : Prop :=
  q ∈ˢ rationalOrdinalSet ∧ ∃ r, IsRationalSequenceUpper s r ∧ TreeRationalLT r q

/-- **Source:** Jech, Chapter 9, rational gap invariant for Theorem 9.16.
**Statement:** A rational above a sequence gap is itself a positive pointwise upper bound.
**Proof:** Compose each comparison with the strict comparison from the gap witness to the proposed bound.
**Formalization:** Only rational order transitivity is used. -/
theorem HasRationalSequenceGap.upper {s q : V} (h : HasRationalSequenceGap s q) :
    IsRationalSequenceUpper s q := by
  obtain ⟨hq, r, hr, hrq⟩ := h
  refine ⟨hq, ?_, ?_⟩
  · exact treeRationalLT_trans hr.2.1 hrq
  · exact fun i hi => treeRationalLT_trans (hr.2.2 i hi) hrq

/-- **Source:** Jech, Chapter 9, bounded prefixes in Theorem 9.16.
**Statement:** An actual subfunction inherits every positive pointwise upper bound of the larger graph.
**Proof:** Graph inclusion identifies each old value with the larger graph's value at the same position.
**Formalization:** Both functionality hypotheses are explicit, so arbitrary sets are not silently evaluated as functions. -/
theorem IsRationalSequenceUpper.of_subset {s t q : V}
    (hs : IsFunction s) (ht : IsFunction t) (hst : s ⊆ˢ t)
    (h : IsRationalSequenceUpper t q) : IsRationalSequenceUpper s q := by
  have hsub := (function_subset_iff hs ht).mp hst
  refine ⟨h.1, h.2.1, ?_⟩
  intro i hi
  rw [hsub.2 i hi]
  exact h.2.2 i (hsub.1 i hi)

/-- **Source:** Jech, Chapter 9, bounded prefixes in equations (9.10)–(9.11).
**Statement:** A subfunction retains the same rational gap.
**Proof:** Keep the original intermediate rational and restrict its upper-bound property.
**Formalization:** The graph inclusion and both function proofs are retained. -/
theorem HasRationalSequenceGap.of_subset {s t q : V}
    (hs : IsFunction s) (ht : IsFunction t) (hst : s ⊆ˢ t)
    (h : HasRationalSequenceGap t q) : HasRationalSequenceGap s q := by
  obtain ⟨hq, r, hr, hrq⟩ := h
  exact ⟨hq, r, hr.of_subset hs ht hst, hrq⟩

/-- **Source:** Jech, Chapter 9, nodes in the construction of Theorem 9.16, pp.116–117.
**Definition:** A rational tree sequence has an ordinal domain, rational values, and a gap between each value and the supremum of its preceding prefix.
**Rationale:** This records the stronger invariant supplied by the source's successor construction, which later gives a strictly increasing real supremum map.
**Formalization:** The sequence is an actual set-coded graph; boundedness of the full sequence is specified separately. -/
structure IsRationalTreeSequence (s a : V) : Prop where
  /-- The length is an actual ordinal. -/
  ordinal : IsOrdinal a
  /-- The graph has exactly that length and rational values. -/
  function : IsFunctionFrom s a rationalOrdinalSet
  /-- Every new value is separated from all earlier values by a rational bound. -/
  gaps : ∀ i, i ∈ˢ a → HasRationalSequenceGap (restrict s i) (value s i)

/-- **Source:** Jech, Chapter 9, sequence lengths in Theorem 9.16.
**Statement:** A rational tree sequence is an ordinal-length sequence in the previously defined graph sense.
**Proof:** Read the ordinal, function, and exact-domain fields.
**Formalization:** No new representation of transfinite sequences is introduced. -/
theorem IsRationalTreeSequence.sequence {s a : V} (h : IsRationalTreeSequence s a) :
    IsSequence s a := ⟨h.ordinal, h.function.1, h.function.2.1⟩

/-- **Source:** Jech, Chapter 9, the positive normalization of the construction of Theorem 9.16.
**Statement:** Every entry of a rational tree sequence is positive.
**Proof:** The gap above its earlier prefix gives positivity of the entry itself.
**Formalization:** The normalization includes the empty-prefix case. -/
theorem IsRationalTreeSequence.positive {s a i : V}
    (h : IsRationalTreeSequence s a) (hi : i ∈ˢ a) : TreeRationalLT rationalOrdinalZero (value s i) :=
  (h.gaps i hi).upper.2.1

/-- **Source:** Jech, Chapter 9, increasing rational nodes in Theorem 9.16.
**Statement:** Earlier positions have strictly smaller rational values.
**Proof:** The earlier value lies below the upper bound for the later prefix, and that bound lies below the later value.
**Formalization:** Ordinal position membership is related to the exact restricted graph domain. -/
theorem IsRationalTreeSequence.strict {s a i j : V}
    (h : IsRationalTreeSequence s a) (hi : i ∈ˢ a) (hj : j ∈ˢ a) (hij : i ∈ˢ j) :
    TreeRationalLT (value s i) (value s j) := by
  have hib : i ∈ˢ dom (restrict s j) := mem_dom_restrict.mpr
    ⟨h.function.2.1.symm ▸ hi, hij⟩
  have hv := (h.gaps j hj).upper.2.2 i hib
  rwa [value_restrict h.function.1 (h.function.2.1.symm ▸ hi) hij] at hv

/-- **Source:** Jech, Chapter 9, countability of the length of an increasing rational sequence.
**Statement:** A rational tree sequence is an actual injection from its ordinal domain into the rationals.
**Proof:** Distinct ordinal positions are comparable, and strict increase excludes equality of their values.
**Formalization:** Injectivity is proved directly for the internal ordered-pair graph. -/
theorem IsRationalTreeSequence.injection {s a : V} (h : IsRationalTreeSequence s a) :
    IsInjectionFrom s a rationalOrdinalSet := by
  refine ⟨h.function, ?_⟩
  intro i j z hiz hjz
  have hi : i ∈ˢ a := h.function.2.1 ▸ mem_dom.mpr ⟨z, hiz⟩
  have hj : j ∈ˢ a := h.function.2.1 ▸ mem_dom.mpr ⟨z, hjz⟩
  have he : value s i = value s j :=
    (value_eq_of_pair h.function.1 hiz).trans (value_eq_of_pair h.function.1 hjz).symm
  rcases h.ordinal.wellOrder.trichotomy hi hj with hij | heq | hji
  · have hv := h.strict hi hj hij
    rw [he] at hv
    exact (treeRationalLT_irrefl (value s j) hv).elim
  · exact heq
  · have hv := h.strict hj hi hji
    rw [he] at hv
    exact (treeRationalLT_irrefl (value s j) hv).elim

/-- **Source:** Jech, Chapter 9, countable ordinal lengths of rational nodes in Theorem 9.16.
**Statement:** The domain of every rational tree sequence is at most countable.
**Proof:** Compose its actual injection into the rationals with the checked rational countability bijection.
**Formalization:** This consequence uses no Choice. -/
theorem IsRationalTreeSequence.countable_domain {s a : V}
    (h : IsRationalTreeSequence s a) : AtMostCountable a :=
  atMostCountable_iff_cardinalLE_omega.mpr
    ((show CardinalLE a rationalOrdinalSet from ⟨s, h.injection⟩).trans treeRational_countable.cardinalLE)

/-- **Source:** Jech, Chapter 9, closure under initial segments in Theorem 9.16.
**Statement:** Restriction to any smaller ordinal is again a rational tree sequence.
**Proof:** Restriction preserves values, and two nested restrictions collapse to the earlier one.
**Formalization:** The result includes restriction to the whole domain and to zero. -/
theorem IsRationalTreeSequence.prefix {s a b : V}
    (h : IsRationalTreeSequence s a) (hb : IsOrdinal b) (hba : b ⊆ˢ a) :
    IsRationalTreeSequence (restrict s b) b := by
  refine ⟨hb, ⟨restrict_isFunction h.function.1 b, ?_, ?_⟩, ?_⟩
  · exact dom_restrict_eq_of_subset (h.function.2.1.symm ▸ hba)
  · exact fun x hx => h.function.2.2 x (ran_mono (restrict_subset s b) x hx)
  · intro i hi
    rw [restrict_restrict_subset s (hb.subset_of_mem hi),
      value_restrict h.function.1 (h.function.2.1.symm ▸ hba i hi) hi]
    exact h.gaps i (hba i hi)

/-- **Source:** Jech, Chapter 9, prefixes of successor nodes in Theorem 9.16.
**Statement:** Restricting an appended ordinal sequence to its old domain recovers the original graph.
**Proof:** The old function is a subgraph of the append and has exactly the old domain.
**Formalization:** The equality is literal graph equality. -/
theorem sequenceAppend_restrict_domain {s a : V} (hs : IsSequence s a) (q : V) :
    restrict (sequenceAppend s a q) a = s := by
  have he := function_eq_restrict_of_subset hs.2.1 (hs.append q).2.1
    (subset_binUnion_left s (sing (kpair a q)))
  rw [hs.2.2] at he
  exact he.symm

/-- **Source:** Jech, Chapter 9, successor step in Theorem 9.16, p.117.
**Statement:** Appending a rational strictly above a gap preserves the rational tree sequence invariant.
**Proof:** Old prefixes and values are unchanged; the new last prefix is exactly the old graph.
**Formalization:** The appended object is the literal union with one ordered pair. -/
theorem IsRationalTreeSequence.append {s a q : V}
    (h : IsRationalTreeSequence s a) (hq : HasRationalSequenceGap s q) :
    IsRationalTreeSequence (sequenceAppend s a q) (vsucc a) := by
  have happ := h.sequence.append q
  refine ⟨h.ordinal.succ, ⟨happ.2.1, happ.2.2, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    rcases kpair_mem_sequenceAppend.mp hi with hi | ⟨_, rfl⟩
    · exact h.function.2.2 x (mem_ran.mpr ⟨i, hi⟩)
    · exact hq.1
  · intro i hi
    rcases mem_vsucc.mp hi with hi | rfl
    · have hres : restrict (sequenceAppend s a q) i = restrict s i := by
        exact (restrict_restrict_subset (sequenceAppend s a q)
          (h.ordinal.subset_of_mem hi)).symm.trans
          (congrArg (fun t => restrict t i) (sequenceAppend_restrict_domain h.sequence q))
      rw [hres, value_sequenceAppend_of_mem h.sequence q hi]
      exact h.gaps i hi
    · rw [sequenceAppend_restrict_domain h.sequence q, value_sequenceAppend_last h.sequence q]
      exact hq

/-- **Source:** Jech, Chapter 9, preservation of the extension invariant (9.10) at successors.
**Statement:** A bounded rational tree sequence can be extended by one entry while retaining a gap below any prescribed rational with an old gap.
**Proof:** Insert two rationals between the old common bound and the prescribed one; append the first and use the second as the new bound.
**Formalization:** The witness is an actual rational append, and no simultaneous choice is made. -/
theorem rationalTreeSequence_append_below {s a q : V}
    (hs : IsRationalTreeSequence s a) (hq : HasRationalSequenceGap s q) :
    ∃ v, v ∈ˢ rationalOrdinalSet ∧
      IsRationalTreeSequence (sequenceAppend s a v) (vsucc a) ∧
      HasRationalSequenceGap (sequenceAppend s a v) q := by
  obtain ⟨hqm, r, hr, hrq⟩ := hq
  obtain ⟨v, hv, hrv, hvq⟩ := treeRational_between hr.1 hqm hrq
  obtain ⟨w, hw, hvw, hwq⟩ := treeRational_between hv hqm hvq
  have hgap : HasRationalSequenceGap s v := ⟨hv, r, hr, hrv⟩
  have ha := hs.append hgap
  refine ⟨v, hv, ha, hqm, w, ⟨hw, ?_, ?_⟩, hwq⟩
  · exact treeRationalLT_trans (treeRationalLT_trans hr.2.1 hrv) hvw
  · intro i hi
    have hia : i ∈ˢ vsucc a := ha.function.2.1 ▸ hi
    rcases mem_vsucc.mp hia with hi | rfl
    · rw [value_sequenceAppend_of_mem hs.sequence v hi]
      exact treeRationalLT_trans (treeRationalLT_trans (hr.2.2 i (hs.function.2.1.symm ▸ hi)) hrv) hvw
    · rw [value_sequenceAppend_last hs.sequence v]
      exact hvw

private theorem rational_empty_graph :
    graph (empty : V) (fun _ => (rationalOrdinalZero : V)) = empty := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨i, hi, _⟩ := Jech.Chapter01.mem_graph.mp hp
    exact (not_mem_empty i hi).elim
  · exact fun hp => (not_mem_empty p hp).elim

/-- **Source:** Jech, Chapter 9, the initial level in Theorem 9.16, p.117.
**Statement:** The empty graph is a rational tree sequence of length zero.
**Proof:** Its function graph is the graph of an assignment on the empty carrier, and the gap requirements have no positions.
**Formalization:** The root is literally the internal empty set. -/
theorem empty_rationalTreeSequence : IsRationalTreeSequence (empty : V) empty := by
  have hf : IsFunctionFrom (graph (empty : V) (fun _ => (rationalOrdinalZero : V))) empty rationalOrdinalSet :=
    graph_isFunctionFrom (fun i hi => (not_mem_empty i hi).elim)
  rw [rational_empty_graph] at hf
  exact ⟨ordinal_empty, hf, fun i hi => (not_mem_empty i hi).elim⟩

/-- **Source:** Jech, Chapter 9, the root bound in the construction of Theorem 9.16.
**Statement:** The empty graph has a gap below exactly the positive rationals.
**Proof:** A gap implies positivity; conversely a rational between zero and the proposed positive bound witnesses the empty gap.
**Formalization:** This states the explicit zero normalization for the empty prefix. -/
theorem empty_rationalSequenceGap_iff {q : V} :
    HasRationalSequenceGap empty q ↔ q ∈ˢ rationalOrdinalSet ∧ TreeRationalLT rationalOrdinalZero q := by
  constructor
  · exact fun h => ⟨h.1, h.upper.2.1⟩
  · rintro ⟨hq, hpos⟩
    obtain ⟨r, hr, h0r, hrq⟩ := treeRational_between rationalOrdinalZero_mem hq hpos
    refine ⟨hq, r, ⟨hr, h0r, ?_⟩, hrq⟩
    intro i hi
    exact (not_mem_empty i ((empty_rationalTreeSequence (V := V)).function.2.1 ▸ hi)).elim

/-- **Source:** Jech, Chapter 9, bounded rational sequence nodes in Theorem 9.16.
**Definition:** The candidate level at an ordinal consists of its rational tree sequence graphs with some rational gap above their full range.
**Rationale:** The function-space bound makes the candidate collection an actual set before any countable sublevel is chosen.
**Formalization:** The whole candidate level may be uncountable; the later level construction proves the countability of its selected subsets. -/
noncomputable def rationalTreeSequences (a : V) : V :=
  sep (functionSet a rationalOrdinalSet)
    (fun s => IsRationalTreeSequence s a ∧ ∃ q, HasRationalSequenceGap s q)

/-- **Source:** Jech, Chapter 9, bounded node carriers in Theorem 9.16.
**Statement:** Membership in a candidate level is exactly the rational sequence and full-range gap conditions.
**Proof:** The sequence's function field discharges the bounding function-space membership.
**Formalization:** The characterization retains the exact ordinal length. -/
theorem mem_rationalTreeSequences {s a : V} :
    s ∈ˢ rationalTreeSequences a ↔
      IsRationalTreeSequence s a ∧ ∃ q, HasRationalSequenceGap s q := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · exact fun h => mem_sep.mpr ⟨mem_functionSet.mpr h.1.function, h⟩

/-- **Source:** Jech, Chapter 9, boundedness at the successor step of Theorem 9.16.
**Statement:** Appending any rational with an old gap gives a bounded candidate at the successor level.
**Proof:** A rational above the appended last value bounds the whole new sequence; choose one further rational to witness a full-range gap.
**Formalization:** The result applies to every permitted append, not just to one specially selected extension. -/
theorem rationalTreeSequence_append_mem {s a q : V}
    (hs : IsRationalTreeSequence s a) (hq : HasRationalSequenceGap s q) :
    sequenceAppend s a q ∈ˢ rationalTreeSequences (vsucc a) := by
  obtain ⟨r, hr, hqr⟩ := treeRational_above hq.1
  obtain ⟨p, hp, hrp⟩ := treeRational_above hr
  have ht := hs.append hq
  refine mem_rationalTreeSequences.mpr ⟨ht, p, hp, r, ⟨hr, ?_, ?_⟩, hrp⟩
  · exact treeRationalLT_trans hq.upper.2.1 hqr
  · intro i hi
    have hia : i ∈ˢ vsucc a := ht.function.2.1 ▸ hi
    rcases mem_vsucc.mp hia with hi | rfl
    · rw [value_sequenceAppend_of_mem hs.sequence q hi]
      exact treeRationalLT_trans (hq.upper.2.2 i (hs.function.2.1.symm ▸ hi)) hqr
    · rw [value_sequenceAppend_last hs.sequence q]
      exact hqr

/-- **Source:** Jech, Chapter 9, initial-segment closure for the construction of Theorem 9.16.
**Statement:** Every ordinal prefix of a bounded candidate node belongs to the corresponding candidate level.
**Proof:** Restrict the sequence invariant and keep a full-range gap from the original graph.
**Formalization:** This is closure of the actual bounded graph carriers. -/
theorem rationalTreeSequences_prefix {s a b : V} (hs : s ∈ˢ rationalTreeSequences a)
    (hb : IsOrdinal b) (hba : b ⊆ˢ a) : restrict s b ∈ˢ rationalTreeSequences b := by
  obtain ⟨hs, q, hq⟩ := mem_rationalTreeSequences.mp hs
  exact mem_rationalTreeSequences.mpr ⟨hs.prefix hb hba, q,
    hq.of_subset (restrict_isFunction hs.function.1 b) hs.function.1 (restrict_subset s b)⟩

/-!
## The supremum attached to a node

For a candidate sequence $s$, define its real height label by

$$M(s)=\sup\bigl(\{0\}\cup\{s(\xi):\xi\in\operatorname{dom}s\}\bigr).$$

The rational entries in this formula are interpreted through their
proved embedding into the real cuts. The set is nonempty because it
contains zero, and boundedness comes from the rational gap. Its
supremum is the union of its constituent lower cuts. The gap predicate
is exactly the assertion that a rational real lies strictly above this
supremum. Thus retaining rational witnesses does not weaken the source's
strict supremum condition.

<details class="proof" markdown="1">
<summary>Suprema and the strict gap condition</summary>

A rational pointwise upper bound contains every real cut in the
displayed family, so their union is a real cut and is its supremum.
If a smaller rational already bounds the sequence, the supremum lies
below that smaller rational and hence strictly below the proposed one.
Conversely, rational density gives a rational strictly between the
supremum and any proposed strict upper bound. That intermediate rational
is positive and above every entry, so it witnesses the gap.

</details>
-/

/-- **Source:** Jech, Chapter 9, suprema in (9.10)–(9.11) and the map requested in Exercise 9.8.
**Definition:** The node label is the union of the real cuts for zero and all entries of the rational sequence.
**Rationale:** This is the concrete supremum of the nonempty normalized value family.
**Formalization:** The rational-to-real embedding is explicit and the union is an actual set in the same universe. -/
noncomputable def rationalSequenceSup (s : V) : V :=
  sUnion (binUnion (sing realOrdinalZero) (image (fun i => rationalOrdinalReal (value s i)) (dom s)))

/-- **Source:** Jech, Chapter 9, real labels in Exercise 9.8, p.122.
**Statement:** The ordinal real node supremum agrees with the earlier real cut label on rational nodes.
**Proof:** Zero and the principal cuts of all graph entries agree in the two presentations.
**Formalization:** The label is the same set for every graph with the indicated rational typing. -/
theorem rationalSequenceSup_eq_legacy {s a : V} (hs : IsRationalTreeSequence s a) :
    rationalSequenceSup s =
      sUnion (binUnion (sing realZero) (image (fun i => rationalReal (value s i)) (dom s))) := by
  have hcuts : image (fun i => rationalOrdinalReal (value s i)) (dom s) =
      image (fun i => rationalReal (value s i)) (dom s) := by
    apply ext
    intro x
    constructor
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hq := function_value_mem hs.function (hs.function.2.1 ▸ hi)
      have he := rationalOrdinalReal_eq_rationalReal
        ((rationalOrdinalSet_eq_rationalSet (V := V)) ▸ hq)
      exact mem_image.mpr ⟨i, hi, he⟩
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hq := function_value_mem hs.function (hs.function.2.1 ▸ hi)
      have he := rationalOrdinalReal_eq_rationalReal
        ((rationalOrdinalSet_eq_rationalSet (V := V)) ▸ hq)
      exact mem_image.mpr ⟨i, hi, he.symm⟩
  rw [rationalSequenceSup, realOrdinalZero_eq, hcuts]

private theorem rational_sequence_cuts_subset {s a : V} (hs : IsRationalTreeSequence s a) :
    binUnion (sing realOrdinalZero) (image (fun i => rationalOrdinalReal (value s i)) (dom s)) ⊆ˢ realOrdinalSet := by
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact mem_sing.mp hx ▸ realOrdinalZero_mem
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact rationalOrdinalReal_mem (function_value_mem hs.function (hs.function.2.1 ▸ hi))

private theorem rational_sequence_cuts_bound {s q : V} (hq : IsRationalSequenceUpper s q)
    (hf : ∀ i, i ∈ˢ dom s → value s i ∈ˢ rationalOrdinalSet) :
    IsUpperBoundOf CutLT realOrdinalSet
      (binUnion (sing realOrdinalZero) (image (fun i => rationalOrdinalReal (value s i)) (dom s)))
      (rationalOrdinalReal q) := by
  refine ⟨rationalOrdinalReal_mem hq.1, ?_⟩
  intro x hx
  apply Or.inr
  rcases mem_binUnion.mp hx with hx | hx
  · have he := mem_sing.mp hx
    subst x
    exact (treeRationalReal_lt_iff rationalOrdinalZero_mem hq.1).mpr hq.2.1
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (treeRationalReal_lt_iff (hf i hi) hq.1).mpr (hq.2.2 i hi)

/-- **Source:** Jech, Chapter 9, the actual bounded supremum in (9.10)–(9.11).
**Statement:** With any rational pointwise upper bound, the node label is the real supremum of zero together with the embedded rational entries.
**Proof:** The displayed family consists of real cuts, contains zero, and is bounded by the rational upper-bound cut; apply the previously proved cut-union supremum theorem.
**Formalization:** The supremum is the stated internal union, not an external real-number operation. -/
theorem rationalSequenceSup_isSupremum {s a q : V}
    (hs : IsRationalTreeSequence s a) (hq : IsRationalSequenceUpper s q) :
    IsSupremumOf CutLT realOrdinalSet
      (binUnion (sing realOrdinalZero) (image (fun i => rationalOrdinalReal (value s i)) (dom s)))
      (rationalSequenceSup s) := by
  exact dedekindCuts_union_supremum (rational_sequence_cuts_subset hs)
    ⟨realOrdinalZero, mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))⟩
    (rational_sequence_cuts_bound hq (fun i hi =>
      function_value_mem hs.function (hs.function.2.1 ▸ hi)))

/-- **Source:** Jech, Chapter 9, strict rational bounds in (9.10)–(9.11).
**Statement:** A rational gap places the real supremum strictly below the corresponding rational real.
**Proof:** The supremum is below the intermediate rational witness, which is strictly below the proposed bound.
**Formalization:** The conclusion compares actual lower-cut representatives. -/
theorem rationalSequenceSup_lt_of_gap {s a q : V}
    (hs : IsRationalTreeSequence s a) (hq : HasRationalSequenceGap s q) :
    CutLT (rationalSequenceSup s) (rationalOrdinalReal q) := by
  obtain ⟨hqm, r, hr, hrq⟩ := hq
  have hsup := rationalSequenceSup_isSupremum hs hr
  have hbound := rational_sequence_cuts_bound hr (fun i hi =>
    function_value_mem hs.function (hs.function.2.1 ▸ hi))
  have hrReal := (treeRationalReal_lt_iff hr.1 hqm).mpr hrq
  rcases hsup.2 _ hbound with he | hlt
  · exact he ▸ hrReal
  · exact realOrdinalSet_complete.trans (rationalSequenceSup_isSupremum hs hr).1.1
      (rationalOrdinalReal_mem hr.1) (rationalOrdinalReal_mem hqm) hlt hrReal

/-- **Source:** Jech, Chapter 9, the normalized supremum in the proof of Theorem 9.16.
**Statement:** Zero is below the node supremum in the non-strict real order.
**Proof:** The zero cut is one of the sets whose union defines the supremum.
**Formalization:** Non-strict order is literal inclusion of real cuts. -/
theorem rationalSequenceSup_zero_le (s : V) : (realOrdinalZero : V) ⊆ˢ rationalSequenceSup s := by
  intro x hx
  exact mem_sUnion.mpr ⟨realOrdinalZero, mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl)), hx⟩

/-- **Source:** Jech, Chapter 9, values below the node supremum in (9.10)–(9.11).
**Statement:** The real image of every sequence entry is below the node supremum.
**Proof:** Its cut is a constituent of the defining union.
**Formalization:** The position must belong to the actual graph domain. -/
theorem rationalSequenceSup_value_le {s i : V} (hi : i ∈ˢ dom s) :
    rationalOrdinalReal (value s i) ⊆ˢ rationalSequenceSup s := by
  intro x hx
  exact mem_sUnion.mpr ⟨rationalOrdinalReal (value s i),
    mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨i, hi, rfl⟩)), hx⟩

private theorem rational_tree_cut_le_lt {a b c : V} (hab : a ⊆ˢ b) (hbc : CutLT b c) :
    CutLT a c := by
  refine ⟨Subset.trans hab hbc.1, ?_⟩
  intro he
  apply hbc.2
  apply Subset.antisymm hbc.1
  rw [← he]
  exact hab

private theorem rational_tree_cut_lt_le {a b c : V} (hab : CutLT a b) (hbc : b ⊆ˢ c) :
    CutLT a c := by
  refine ⟨Subset.trans hab.1 hbc, ?_⟩
  intro he
  apply hab.2
  apply Subset.antisymm hab.1
  rw [he]
  exact hbc

/-- **Source:** Jech, Chapter 9, the strict upper-supremum hypothesis of (9.10)–(9.11).
**Statement:** For a bounded candidate node and an actual rational, the gap predicate is equivalent to the source's strict comparison with its real supremum.
**Proof:** The forward implication uses the intermediate bound; for the reverse implication insert a rational real between the supremum and the proposed upper bound and use the supremum's entry bounds.
**Formalization:** This proves that the explicit rational-witness invariant has the exact intended real-order meaning. -/
theorem rationalSequenceGap_iff_sup_lt {s a q : V}
    (hs : s ∈ˢ rationalTreeSequences a) (hq : q ∈ˢ rationalOrdinalSet) :
    HasRationalSequenceGap s q ↔ CutLT (rationalSequenceSup s) (rationalOrdinalReal q) := by
  obtain ⟨hs, b, hb⟩ := mem_rationalTreeSequences.mp hs
  constructor
  · exact rationalSequenceSup_lt_of_gap hs
  · intro hlt
    have hm := (rationalSequenceSup_isSupremum hs hb.upper).1.1
    obtain ⟨y, hy, hsy, hyq⟩ := treeRationalRealImage_dense.2 _ hm _ (rationalOrdinalReal_mem hq) hlt
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    change CutLT (rationalSequenceSup s) (rationalOrdinalReal r) at hsy
    change CutLT (rationalOrdinalReal r) (rationalOrdinalReal q) at hyq
    refine ⟨hq, r, ⟨hr, ?_, ?_⟩, (treeRationalReal_lt_iff hr hq).mp hyq⟩
    · exact (treeRationalReal_lt_iff rationalOrdinalZero_mem hr).mp
        (rational_tree_cut_le_lt (rationalSequenceSup_zero_le s) hsy)
    · intro i hi
      exact (treeRationalReal_lt_iff (function_value_mem hs.function (hs.function.2.1 ▸ hi)) hr).mp
        (rational_tree_cut_le_lt (rationalSequenceSup_value_le hi) hsy)

/-- **Source:** Jech, Chapter 9, the supremum map used in Exercise 9.8.
**Statement:** The normalized label of the empty node is real zero.
**Proof:** The empty graph contributes no value cuts, so the defining union is the union of the singleton containing the zero cut.
**Formalization:** The equality explicitly settles the root case. -/
theorem rationalSequenceSup_empty : rationalSequenceSup (empty : V) = realOrdinalZero := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    rcases mem_binUnion.mp hy with hy | hy
    · exact mem_sing.mp hy ▸ hxy
    · obtain ⟨i, hi, _⟩ := mem_image.mp hy
      exact (not_mem_empty i ((empty_rationalTreeSequence (V := V)).function.2.1 ▸ hi)).elim
  · exact rationalSequenceSup_zero_le empty

/-- **Source:** Jech, Chapter 9, the increasing real map after Theorem 9.16 and in Exercise 9.8.
**Statement:** Properly extending a bounded rational tree sequence strictly increases its real supremum label.
**Proof:** At the first new position the gap invariant puts the earlier supremum strictly below the new rational entry, and that entry is below the later supremum.
**Formalization:** Proper extension means proper inclusion of the actual graphs, and the resulting inequality concerns the constructed real cuts. -/
theorem rationalSequenceSup_strict_extension {s t a b : V}
    (hs : IsRationalTreeSequence s a) (ht : IsRationalTreeSequence t b)
    (hst : TreeSequenceLT s t) : CutLT (rationalSequenceSup s) (rationalSequenceSup t) := by
  have hsord : IsOrdinal (dom s) := hs.function.2.1.symm ▸ hs.ordinal
  have htord : IsOrdinal (dom t) := ht.function.2.1.symm ▸ ht.ordinal
  obtain ⟨hd, he⟩ := (ordinal_function_proper_subset_iff hs.function.1 ht.function.1 hsord htord).mp hst
  have hgap := ht.gaps (dom s) (ht.function.2.1 ▸ hd)
  rw [← he] at hgap
  exact rational_tree_cut_lt_le (rationalSequenceSup_lt_of_gap hs hgap)
    (rationalSequenceSup_value_le hd)

end Jech.Chapter09
