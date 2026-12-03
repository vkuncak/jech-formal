import Jech.Chapter11.UniversalUnion
import Jech.Chapter08.ClosedRangeTools

/-!
# Rank schedules at successor and limit stages

## Why all countable stages can be reached

The universal-union construction requires a fixed sequence of earlier
positive ranks that eventually accommodates every requested earlier
rank. At $\beta+1$, where $\beta\ge1$, the constant sequence
with value $\beta$ does this. At a nonzero countable limit $\alpha$,
use a strictly increasing cofinal omega-sequence. Replacing each of
its terms by its successor ensures positivity while keeping every
term below the limit.

For an increasing cofinal sequence, a rank already reached remains
reached at all later positions. Consequently a position can be made
large enough both for the rank requirement and for the finite-piece
index used in the padding argument. Taking the larger of two natural
indices supplies a specified such position.

<details class="proof" markdown="1">
<summary>Proof of the limit schedule</summary>

A positive countable limit has cofinality omega, by the previously
proved ordinal cofinality theorem. Choose one increasing cofinal
sequence $f$. Its successor-valued sequence still lies below the
limit, is strictly increasing, and is cofinal. Given a rank $\gamma$
and an index $m$, cofinality supplies an index $j$ with a value above
$\gamma$. At $n=\max(m,j)$ the value is at least that earlier
value, and $m\le n$. This is exactly the schedule condition.
Only one cofinal sequence is chosen for the one ordinal under
consideration; no sequence of independent choices is made here.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, successor-rank induction in equation (11.6), p.141.
**Definition:** The constant earlier-rank schedule at a successor stage.
**Rationale:** Every earlier Pi level embeds into the predecessor's Pi level.
**Formalization:** An actual natural-indexed graph. -/
noncomputable def constantBorelRanks (b : V) : V := graph omega (fun _ => b)

/-- **Source:** Jech, rank scheduling for equation (11.6), p.141.
**Statement:** A positive ordinal b gives a constant schedule for b+1.
**Proof:** Every predecessor of b+1 is at most b; use the requested natural
index itself as the schedule position.
**Formalization:** Positivity excludes the undefined rank-zero pointclass. -/
theorem constantBorelRanks_schedule {b : V} (hb : IsOrdinal b) (hbn : b ≠ empty) :
    IsBorelRankSchedule (vsucc b) (constantBorelRanks b) := by
  refine ⟨graph_isFunctionFrom (fun _ _ =>
    mem_positivePredecessors.mpr ⟨self_mem_vsucc b, hbn⟩), ?_⟩
  intro c hc _ m hm
  refine ⟨m, hm, self_mem_vsucc m, ?_⟩
  rw [constantBorelRanks, value_graph_on _ _ hm]
  rcases mem_vsucc.mp hc with hcb | he
  · exact hb.subset_of_mem hcb
  · exact he ▸ Subset.refl b

/-- **Source:** Jech, positive cofinal ranks in equation (11.7), p.141.
**Definition:** Raise every value of a cofinal natural sequence by one ordinal step.
**Rationale:** This makes each scheduled rank positive without reaching a limit endpoint.
**Formalization:** The new family is a graph on the same internal omega. -/
noncomputable def positiveCofinalRanks (f : V) : V :=
  graph omega (fun n => vsucc (value f n))

/-- **Source:** Jech, positivity in the limit universal-set construction, p.141.
**Statement:** Every natural-indexed value of the raised sequence is nonzero.
**Proof:** It is an ordinal successor and therefore contains its predecessor.
**Formalization:** No claim is made about a value outside the graph's natural domain. -/
theorem positiveCofinalRanks_nonzero {f n : V} (hn : n ∈ˢ (omega : V)) :
    value (positiveCofinalRanks f) n ≠ empty := by
  rw [positiveCofinalRanks, value_graph_on _ _ hn]
  exact vsucc_ne_empty _

/-- **Source:** Jech, fixed increasing cofinal rank sequence in (11.7), p.141.
**Statement:** Raising the terms of an increasing cofinal omega-sequence
below a limit preserves strict increase and cofinality.
**Proof:** Limit closure keeps successors below the endpoint; ordinal
successors preserve strict order, and raising values preserves cofinality.
**Formalization:** All assertions concern the defined actual sequence graph. -/
theorem positiveCofinalRanks_increasing {a f : V} (ha : IsLimitOrdinal a)
    (hf : IsIncreasingCofinalSequence f omega a) :
    IsIncreasingCofinalSequence (positiveCofinalRanks f) omega a := by
  have hF : IsFunctionFrom (positiveCofinalRanks f) omega a :=
    graph_isFunctionFrom (fun n hn => ha.succ_mem (function_value_mem hf.1.1 hn))
  refine ⟨(cofinalMap_iff_above ha.1 hF).mpr ?_, limit_omega, omega_ne_zero, ?_⟩
  · intro b hb
    obtain ⟨n, hn, hbn⟩ := (cofinalMap_iff_above ha.1 hf.1.1).mp hf.1 b hb
    refine ⟨n, hn, ?_⟩
    rw [positiveCofinalRanks, value_graph_on _ _ hn]
    exact mem_vsucc.mpr (Or.inl hbn)
  · intro m hm n hn hmn
    rw [positiveCofinalRanks, value_graph_on _ _ hm, value_graph_on _ _ hn]
    have hfm := ha.1.mem (function_value_mem hf.1.1 hm)
    have hfn := ha.1.mem (function_value_mem hf.1.1 hn)
    have hsub := hfn.succ_subset_iff.mpr (hf.2.2.2 m hm n hn hmn)
    rcases (hfm.succ.subset_iff hfn).mp hsub with he | hlt
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl hlt)

/-- **Source:** Jech, cofinal padding needed for equation (11.7), p.141.
**Statement:** Every positive increasing cofinal omega-sequence is a Borel rank schedule.
**Proof:** Take the larger of a requested position and an index whose value exceeds the requested rank.
**Formalization:** The function and the finite maximum are actual internal sets; no dependent selection principle is used. -/
theorem increasingCofinal_borelRankSchedule {a R : V} (ha : IsOrdinal a)
    (hR : IsIncreasingCofinalSequence R omega a)
    (hpositive : ∀ n, n ∈ˢ (omega : V) → value R n ≠ empty) :
    IsBorelRankSchedule a R := by
  refine ⟨⟨hR.1.1.1, hR.1.1.2.1, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨n, hnr⟩ := mem_ran.mp hr
    have hn : n ∈ˢ (omega : V) := hR.1.1.2.1 ▸ mem_dom.mpr ⟨r, hnr⟩
    exact mem_positivePredecessors.mpr ⟨hR.1.1.2.2 r hr,
      (value_eq_of_pair hR.1.1.1 hnr) ▸ hpositive n hn⟩
  · intro b hb _ m hm
    obtain ⟨j, hj, hbj⟩ := (cofinalMap_iff_above ha hR.1.1).mp hR.1 b hb
    let n := binUnion m j
    have hn : n ∈ˢ (omega : V) :=
      (ordinalMax_mem_iff (ordinal_omega.mem hm) (ordinal_omega.mem hj) ordinal_omega).mpr ⟨hm, hj⟩
    have hmle : m ⊆ˢ n := subset_binUnion_left m j
    have hjle : j ⊆ˢ n := subset_binUnion_right m j
    have hmn : m ∈ˢ vsucc n := by
      rcases ((ordinal_omega.mem hm).subset_iff (ordinal_omega.mem hn)).mp hmle with he | hlt
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl hlt)
    have hjn : value R j ⊆ˢ value R n := by
      rcases ((ordinal_omega.mem hj).subset_iff (ordinal_omega.mem hn)).mp hjle with he | hlt
      · exact he ▸ Subset.refl (value R n)
      · exact (ha.mem (function_value_mem hR.1.1 hn)).subset_of_mem (hR.2.2.2 j hj n hn hlt)
    exact ⟨n, hn, hmn, Subset.trans
      ((ha.mem (function_value_mem hR.1.1 hj)).subset_of_mem hbj) hjn⟩

/-- **Source:** Jech, positive countable limit ranks in equation (11.7), p.141.
**Statement:** Every positive countable limit admits a positive strictly
increasing cofinal Borel rank schedule.
**Proof:** Obtain a cofinal omega-sequence from the proved countable-limit
cofinality theorem, raise its terms, and apply the preceding schedule criterion.
**Formalization:** The supplied internal graph witnesses both the literal
increasing-cofinal condition and the padding condition.
**Axiom note:** This construction requires no CountableChoice premise. -/
theorem countableLimit_borelRankSchedule {a : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) :
    ∃ R, IsIncreasingCofinalSequence R omega a ∧ IsBorelRankSchedule a R := by
  obtain ⟨f, hf⟩ := Jech.Chapter08.countableLimit_cofinal_sequence ha han hsmall
  have hR := positiveCofinalRanks_increasing ha hf
  exact ⟨positiveCofinalRanks f, hR,
    increasingCofinal_borelRankSchedule ha.1 hR (fun _ hn => positiveCofinalRanks_nonzero hn)⟩

end Jech.Chapter11
