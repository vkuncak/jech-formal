import Jech.Chapter04.IntervalCompactness
import Jech.Chapter04.OrdinalIntervalCoverLength
import Jech.Chapter04.OrdinalNonnegativeSeriesBridge
import Jech.Chapter04.RealOrdinalMetricBridge
import Jech.Chapter04.OrderedFieldUniqueness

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

The internal finite argument keeps all surviving indices in place.
The length graph sets a discarded term to zero and accounts for its
cost with a graph supported at that index.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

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

/-- **Source:** Jech, Chapter 4, interval-cover costs for Lebesgue measure, p. 42.
**Statement:** The two interval-length graphs agree exactly.
**Proof:** Their common pair coordinates have equal real differences.
**Formalization:** Equality holds as an internal graph on omega. -/
theorem intervalOrdinalLengthGraph_eq (F : V) : intervalOrdinalLengthGraph F = intervalLengthGraph F := by
  unfold intervalOrdinalLengthGraph intervalLengthGraph
  exact congrArg (graph omega) (funext fun i => realOrdinalSub_eq _ _)

/-- **Source:** Jech, Chapter 4, nonnegative interval-cover costs, p. 42.
**Statement:** Ordered real endpoint pairs give an internal sequence of
extended nonnegative lengths.
**Proof:** Transport the ordinal cut length graph and both carriers by equality.
**Formalization:** The function graph and its endpoint pairs are preserved. -/
theorem intervalLengthGraph_function {F : V}
    (hF : IsFunctionFrom F omega (prod (realSet : V) realSet))
    (hord : ∀ i, i ∈ˢ (omega : V) → pairFirst (value F i) ⊆ˢ pairSecond (value F i)) :
    IsFunctionFrom (intervalLengthGraph F) omega ennrealSet := by
  rw [← realOrdinalSet_eq_realSet] at hF
  rw [← intervalOrdinalLengthGraph_eq, ← ennOrdinalSet_eq]
  exact intervalOrdinalLengthGraph_function hF hord

/-- **Source:** Jech, Chapter 4, finite interval-cover lower bound for
Lebesgue outer measure, p. 42.
**Statement:** If the first n ordered open intervals in an internal
endpoint sequence cover [a,b], their total length is at least b minus a.
**Proof:** Apply the ordinal cut theorem after identifying its carrier,
lengths and partial sums with their earlier presentations.
**Formalization:** The comparison preserves the exact endpoint sequence and internal natural length.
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
  rw [← realOrdinalSet_eq_realSet] at hF ha hb hcover
  rw [← realOrdinalSub_eq, ← intervalOrdinalLengthGraph_eq, ← ennOrdinalPartialSum_eq]
  exact ordinal_finite_open_interval_cover_length hF hord hn ha hb hab hcover

end Jech.Chapter04
