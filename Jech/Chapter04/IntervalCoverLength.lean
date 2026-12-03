import Jech.Chapter04.IntervalCompactness
import Jech.Chapter04.NonnegativeSeries
import Jech.Chapter04.OrderedFieldUniqueness
import Init.Data.List.Erase
import Init.Data.List.OfFn

/-!
# The length needed to cover an interval

## A finite covering cannot shorten the covered interval

To calibrate Lebesgue outer measure, we must connect the cost of a
cover with ordinary interval length. The finite assertion is elementary
but essential: if finitely many open intervals cover $[a,b]$, the
sum of their lengths is at least $b-a$.

One interval in the cover contains $a$. If its right endpoint already
reaches $b$, its own length suffices. Otherwise remove it and consider
the interval from its right endpoint to $b$. The removed open interval
contains none of these remaining points, so the other intervals still
cover this shorter target. Induction on the number of cover intervals
proves the estimate. Overlaps can only increase the total cost.

<details class="proof" markdown="1">
<summary>Proof of the finite covering estimate</summary>

Select $(l,r)$ containing $a$, so $l<a<r$. If $b\le r$, then
$b-a\le r-l$, and all other interval lengths are nonnegative.
If $r<b$, the remaining family covers $[r,b]$. Its total length
is therefore at least $b-r$ by induction. Adding the removed length
gives at least $(r-l)+(b-r)=b-l\ge b-a$.

The finite lists in the auxiliary algebraic argument are representations
of finite internal sequences of endpoint pairs. The final bridge below
relates their summed lengths to the already defined internal partial
sum. The typed field points represent the same rational-cut reals;
they add no new real numbers or set universe.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def intervalListLength : List (RealFieldPoint V × RealFieldPoint V) → RealFieldPoint V
  | [] => 0
  | p :: L => p.2 - p.1 + intervalListLength L

private theorem intervalListLength_append (L M : List (RealFieldPoint V × RealFieldPoint V)) :
    intervalListLength (L ++ M) = intervalListLength L + intervalListLength M := by
  induction L with
  | nil => simp only [List.nil_append, intervalListLength]; grind
  | cons p L ih =>
    simp only [List.cons_append, intervalListLength, ih]
    grind

private theorem intervalListLength_nonneg (L : List (RealFieldPoint V × RealFieldPoint V))
    (hL : ∀ p, p ∈ L → p.1 ≤ p.2) : 0 ≤ intervalListLength L := by
  induction L with
  | nil => change (0 : RealFieldPoint V) ≤ 0; grind
  | cons p L ih =>
    have hp := hL p (List.mem_cons_self ..)
    have ht := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    change 0 ≤ p.2 - p.1 + intervalListLength L
    grind

private theorem intervalListLength_erase [DecidableEq (RealFieldPoint V × RealFieldPoint V)]
    (L : List (RealFieldPoint V × RealFieldPoint V))
    {p : RealFieldPoint V × RealFieldPoint V} (hp : p ∈ L) :
    intervalListLength L = p.2 - p.1 + intervalListLength (L.erase p) := by
  obtain ⟨A, B, _, hL, he⟩ := List.exists_erase_eq hp
  rw [he, hL, intervalListLength_append, intervalListLength_append, intervalListLength]
  grind

private theorem intervalList_cover_length (L : List (RealFieldPoint V × RealFieldPoint V))
    (hL : ∀ p, p ∈ L → p.1 ≤ p.2) (a b : RealFieldPoint V) (hab : a ≤ b)
    (hcover : ∀ x : RealFieldPoint V, a ≤ x → x ≤ b →
      ∃ p, p ∈ L ∧ p.1 < x ∧ x < p.2) : b - a ≤ intervalListLength L := by
  classical
  have main : ∀ n : Nat, ∀ L : List (RealFieldPoint V × RealFieldPoint V),
      L.length = n → (∀ p, p ∈ L → p.1 ≤ p.2) → ∀ a b : RealFieldPoint V,
      a ≤ b → (∀ x : RealFieldPoint V, a ≤ x → x ≤ b →
        ∃ p, p ∈ L ∧ p.1 < x ∧ x < p.2) → b - a ≤ intervalListLength L := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L hlen hL a b hab hc
      obtain ⟨p, hp, hpa, har⟩ := hc a (by grind) hab
      have hsum := intervalListLength_erase L hp
      have hrest : ∀ q, q ∈ L.erase p → q.1 ≤ q.2 :=
        fun q hq => hL q (List.mem_of_mem_erase hq)
      by_cases hbr : b ≤ p.2
      · have hnonneg := intervalListLength_nonneg (L.erase p) hrest
        grind
      · have hrb : p.2 ≤ b := by grind
        have hshort : (L.erase p).length < n := by
          rw [List.length_erase_of_mem hp, hlen]
          have hn : 0 < n := by
            have := List.length_pos_of_mem hp
            omega
          omega
        have hcov : ∀ x : RealFieldPoint V, p.2 ≤ x → x ≤ b →
            ∃ q, q ∈ L.erase p ∧ q.1 < x ∧ x < q.2 := by
          intro x hrx hxb
          have hax : a ≤ x := by grind
          obtain ⟨q, hq, hqx, hxq⟩ := hc x hax hxb
          have hqp : q ≠ p := by intro he; subst q; grind
          exact ⟨q, (List.mem_erase_of_ne hqp).mpr hq, hqx, hxq⟩
        have hsmall := ih (L.erase p).length hshort (L.erase p) rfl hrest p.2 b hrb hcov
        grind
  exact main L.length L rfl hL a b hab hcover

private theorem point_le_cut (a b : RealFieldPoint V) : a ≤ b ↔ a.val ⊆ˢ b.val :=
  (OrderedFieldPoint.le_iff_val real_orderedField a b).trans cut_le_iff

/-- **Source:** Jech, Chapter 4, interval-cover costs for Lebesgue measure, p. 42.
**Definition:** The omega-sequence of lengths of the endpoint pairs in F.
**Rationale:** Its finite initial sums are the finite covering costs.
**Formalization:** An actual internal graph of real subtraction values. -/
noncomputable def intervalLengthGraph (F : V) : V :=
  graph omega (fun i => realSub (pairSecond (value F i)) (pairFirst (value F i)))

/-- **Source:** Jech, Chapter 4, interval-cover cost evaluation, p. 42.
**Statement:** The length graph evaluates to right endpoint minus left endpoint.
**Proof:** Evaluate the graph at a natural position.
**Formalization:** No external sequence replaces the given graph. -/
theorem intervalLengthGraph_value (F : V) {i : V} (hi : i ∈ˢ (omega : V)) :
    value (intervalLengthGraph F) i =
      realSub (pairSecond (value F i)) (pairFirst (value F i)) := value_graph_on _ _ hi

/-- **Source:** Jech, Chapter 4, nonnegative interval-cover costs, p. 42.
**Statement:** Ordered real endpoint pairs give an internal sequence of
extended nonnegative lengths.
**Proof:** Real subtraction is closed and an ordered difference is nonnegative.
**Formalization:** The order is actual lower-cut inclusion. -/
theorem intervalLengthGraph_function {F : V}
    (hF : IsFunctionFrom F omega (prod (realSet : V) realSet))
    (hord : ∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i)) :
    IsFunctionFrom (intervalLengthGraph F) omega ennrealSet := by
  apply graph_isFunctionFrom
  intro i hi
  have hp := interval_pair_coordinates (function_value_mem hF hi)
  let l : RealFieldPoint V := ⟨pairFirst (value F i), hp.1⟩
  let r : RealFieldPoint V := ⟨pairSecond (value F i), hp.2⟩
  have hlr : l ≤ r := (point_le_cut l r).mpr (hord i hi)
  have hnonneg : (0 : RealFieldPoint V) ≤ r - l := by grind
  exact mem_ennrealSet.mpr (Or.inl ⟨realSub_mem_realSet hp.2 hp.1,
    (point_le_cut 0 (r-l)).mp hnonneg⟩)

private noncomputable def intervalPoints (F : V)
    (hF : IsFunctionFrom F omega (prod (realSet : V) realSet)) (i : Nat) :
    RealFieldPoint V × RealFieldPoint V :=
  let hp := interval_pair_coordinates (function_value_mem hF (vnat_mem_omega i))
  (⟨pairFirst (value F (vnat i)), hp.1⟩, ⟨pairSecond (value F (vnat i)), hp.2⟩)

private noncomputable def intervalPrefix (F : V)
    (hF : IsFunctionFrom F omega (prod (realSet : V) realSet)) :
    Nat → List (RealFieldPoint V × RealFieldPoint V)
  | 0 => []
  | n+1 => intervalPrefix F hF n ++ [intervalPoints F hF n]

private theorem mem_intervalPrefix {F : V}
    (hF : IsFunctionFrom F omega (prod (realSet : V) realSet)) (n : Nat)
    (p : RealFieldPoint V × RealFieldPoint V) :
    p ∈ intervalPrefix F hF n ↔ ∃ i, i < n ∧ p = intervalPoints F hF i := by
  induction n with
  | zero => simp only [intervalPrefix, List.not_mem_nil, Nat.not_lt_zero, false_and, exists_false]
  | succ n ih =>
    rw [intervalPrefix, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
      · exact ⟨n, Nat.lt_succ_self n, he⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr he

private theorem intervalPrefix_sum {F : V}
    (hF : IsFunctionFrom F omega (prod (realSet : V) realSet)) (n : Nat) :
    (intervalListLength (intervalPrefix F hF n)).val =
      ennPartialSum (intervalLengthGraph F) (vnat n) := by
  induction n with
  | zero => rw [show (vnat 0 : V) = empty from rfl, ennPartialSum_zero]; rfl
  | succ n ih =>
    have hsingle : intervalListLength [intervalPoints F hF n] =
        (intervalPoints F hF n).2 - (intervalPoints F hF n).1 := by
      change _ + 0 = _
      grind
    rw [intervalPrefix, intervalListLength_append, hsingle]
    change realAdd (intervalListLength (intervalPrefix F hF n)).val
      (realSub (pairSecond (value F (vnat n))) (pairFirst (value F (vnat n)))) =
      ennPartialSum (intervalLengthGraph F) (vsucc (vnat n))
    rw [ennPartialSum_succ _ (vnat_mem_omega n), intervalLengthGraph_value _ (vnat_mem_omega n), ih]
    rfl

/-- **Source:** Jech, Chapter 4, finite interval-cover lower bound for
Lebesgue outer measure, p. 42.
**Statement:** If the first n ordered open intervals in an internal
endpoint sequence cover [a,b], their total length is at least b minus a.
**Proof:** Induct on a finite list representation, remove an interval
containing the left endpoint, and cover the remaining right-hand segment.
**Formalization:** The proved prefix/list bridge identifies the result
with the existing internal ennPartialSum; every carrier and graph is internal.
**Axiom note:** The finite argument uses no countable Choice. -/
theorem finite_open_interval_cover_length {F n a b : V}
    (hF : IsFunctionFrom F omega (prod (realSet : V) realSet))
    (hord : ∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i))
    (hn : n ∈ˢ (omega : V)) (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V))
    (hab : a ⊆ˢ b)
    (hcover : closedOrderInterval RealLT realSet a b ⊆ˢ
      sUnion (image (fun i => orderInterval RealLT realSet
        (pairFirst (value F i)) (pairSecond (value F i))) n)) :
    realSub b a ⊆ˢ ennPartialSum (intervalLengthGraph F) n := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  let A : RealFieldPoint V := ⟨a, ha⟩
  let B : RealFieldPoint V := ⟨b, hb⟩
  have hL : ∀ p, p ∈ intervalPrefix F hF k → p.1 ≤ p.2 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := (mem_intervalPrefix hF k p).mp hp
    exact (point_le_cut _ _).mpr (hord _ (vnat_mem_omega i))
  have hc : ∀ x : RealFieldPoint V, A ≤ x → x ≤ B →
      ∃ p, p ∈ intervalPrefix F hF k ∧ p.1 < x ∧ x < p.2 := by
    intro x hAx hxB
    have hax := (cut_le_iff.mpr ((point_le_cut A x).mp hAx)).elim Or.inr Or.inl
    have hxb := (cut_le_iff.mpr ((point_le_cut x B).mp hxB)).elim Or.inr Or.inl
    obtain ⟨I, hI, hxI⟩ := mem_sUnion.mp
      (hcover x.val (mem_closedOrderInterval.mpr ⟨x.mem, hax, hxb⟩))
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hI
    obtain ⟨j, hj, rfl⟩ := mem_finiteOrdinal_iff.mp hi
    have hix := mem_orderInterval.mp hxI
    exact ⟨intervalPoints F hF j,
      (mem_intervalPrefix hF k _).mpr ⟨j, hj, rfl⟩, hix.2.1, hix.2.2⟩
  have hlen := intervalList_cover_length (intervalPrefix F hF k) hL A B
    ((point_le_cut A B).mpr hab) hc
  have hv := (point_le_cut (B-A) (intervalListLength (intervalPrefix F hF k))).mp hlen
  rw [intervalPrefix_sum hF k] at hv
  exact hv

end Jech.Chapter04
