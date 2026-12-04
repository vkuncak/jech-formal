import Jech.Chapter02.BoundedGraphs
import Jech.Chapter04.Reals
import Jech.Chapter04.BaireCategory
import Jech.Chapter04.TernaryOrdinalArithmetic
import Jech.Chapter04.RationalOrdinalOrderBridge
import Jech.Chapter04.RationalOrdinalReciprocalBridge
import Jech.Chapter04.RealOrdinalAdditiveLaws
import Jech.Chapter04.RealOrdinalCutsBridge

/-!
# Binary sequences inside the real line

## Keeping the outer thirds

To compare the continuum with the power set of omega, we need a way to
turn every infinite sequence of zeros and ones into a real, while keeping
different sequences apart. Begin with the closed interval $[0,1]$.
A zero instructs us to keep the left third of the current interval;
a one instructs us to keep its right third. At each step we discard the
open middle third. Thus the two possible next intervals are separated
by a positive gap.

For a rational interval $[a,b]$, the two successors are
$$
\left[a,\frac{2a+b}{3}\right]
\quad\hbox{and}\quad
\left[\frac{a+2b}{3},b\right].
$$
Their endpoints are still rational. Consequently the entire construction
can be performed with the rational carrier already built inside our
universe. Adding a third of the width once or twice to the left
endpoint gives the inner endpoints. The resulting pairs use reduced
ordinal rational codes.

<details class="proof" markdown="1">
<summary>Proof of the separation and nesting properties</summary>

If $a<b$, then
$$
a<\frac{2a+b}{3}<\frac{a+2b}{3}<b.
$$
Each successor is therefore a nondegenerate closed subinterval of the
parent. Every point of the left successor is smaller than every point
of the right successor. This last fact is stronger than mere disjointness:
even the endpoints of the two closed intervals cannot coincide.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, equation (4.1) and Exercise 4.7, pp.37,44.
**Definition:** The internal endpoint pair representing a rational interval.
**Rationale:** Both coordinates belong to the actual rational carrier.
**Formalization:** Core rational numbers enter only through the proved rational code. -/
noncomputable def rationalIntervalCode (a b : Rat) : V :=
  kpair (rationalCode a) (rationalCode b)

/-- **Source:** Jech, Chapter 4, ternary coding, pp.37,44.
**Definition:** Replace a rational endpoint pair by its left-third pair.
**Rationale:** A zero digit retains the left third.
**Formalization:** Both arithmetic operations return reduced ordinal rational codes. -/
noncomputable def ternaryLeft (p : V) : V :=
  let a := rationalOrdinalCodeOrZero (pairFirst p)
  let b := rationalOrdinalCodeOrZero (pairSecond p)
  kpair a (rationalOrdinalAdd a (ternaryOrdinalThird a b))

/-- **Source:** Jech, Chapter 4, ternary coding, pp.37,44.
**Definition:** Replace a rational endpoint pair by its right-third pair.
**Rationale:** A one digit retains the right third.
**Formalization:** The left coordinate advances by two successive third-width additions. -/
noncomputable def ternaryRight (p : V) : V :=
  let a := rationalOrdinalCodeOrZero (pairFirst p)
  let b := rationalOrdinalCodeOrZero (pairSecond p)
  let t := ternaryOrdinalThird a b
  kpair (rationalOrdinalAdd (rationalOrdinalAdd a t) t) b

/-- **Source:** Jech, Chapter 4, rational endpoints in ternary coding, pp.37,44.
**Statement:** An ordered rational pair is a valid interval code.
**Proof:** Use rational-code membership and preservation of strict order.
**Formalization:** Validity includes both endpoint carrier conditions. -/
theorem rationalIntervalCode_valid {a b : Rat} (hab : a < b) :
    IsIntervalCode RationalLT rationalSet (rationalIntervalCode a b : V) := by
  refine ⟨kpair_mem_prod.mpr ⟨rationalCode_mem a, rationalCode_mem b⟩, ?_⟩
  simpa only [rationalIntervalCode, pairFirst_kpair, pairSecond_kpair,
    rationalCode_lt_iff] using hab

/-- **Source:** Jech, Chapter 4, rational endpoints in ternary coding, pp.37,44.
**Statement:** Every valid rational interval code has ordered decoded endpoints.
**Proof:** Decode product membership and the rational coding bijection.
**Formalization:** No unproved representation assumption is used. -/
theorem rationalIntervalCode_representation {p : V}
    (hp : IsIntervalCode RationalLT rationalSet p) :
    ∃ a b : Rat, a < b ∧ p = rationalIntervalCode a b := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp.1
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
  obtain ⟨b, rfl⟩ := mem_rationalSet.mp hy
  refine ⟨a, b, ?_, rfl⟩
  simpa only [pairFirst_kpair, pairSecond_kpair, rationalCode_lt_iff] using hp.2

private theorem ternaryOrdinalThird_code (a b : Rat) :
    ternaryOrdinalThird (rationalCode a : V) (rationalCode b) = rationalCode ((b-a)/3) := by
  have h3 : (ternaryOrdinalThree : V) = rationalCode 3 := rfl
  rw [ternaryOrdinalThird, h3, rationalOrdinalInv_code, rationalOrdinalNeg_code,
    rationalOrdinalAdd_code, rationalOrdinalMul_code]
  congr 1
  grind

/-- **Source:** Jech, Chapter 4, left-third construction, pp.37,44.
**Statement:** The left successor has the stated rational endpoints.
**Proof:** Evaluate the coordinate decoders.
**Formalization:** This is the exact arithmetic recurrence on internal codes. -/
theorem ternaryLeft_code (a b : Rat) :
    ternaryLeft (rationalIntervalCode a b : V) = rationalIntervalCode a ((2*a+b)/3) := by
  simp only [ternaryLeft, rationalIntervalCode, pairFirst_kpair, pairSecond_kpair, rationalOrdinalCodeOrZero_eq_code,
    rationalValue_code, ternaryOrdinalThird_code, rationalOrdinalAdd_code]
  congr 2
  grind

/-- **Source:** Jech, Chapter 4, right-third construction, pp.37,44.
**Statement:** The right successor has the stated rational endpoints.
**Proof:** Evaluate the coordinate decoders.
**Formalization:** This is the exact arithmetic recurrence on internal codes. -/
theorem ternaryRight_code (a b : Rat) :
    ternaryRight (rationalIntervalCode a b : V) = rationalIntervalCode ((a+2*b)/3) b := by
  simp only [ternaryRight, rationalIntervalCode, pairFirst_kpair, pairSecond_kpair, rationalOrdinalCodeOrZero_eq_code,
    rationalValue_code, ternaryOrdinalThird_code, rationalOrdinalAdd_code]
  congr 2
  grind

/-- **Source:** Jech, Chapter 4, middle-thirds inequalities, pp.37,44.
**Statement:** The two third-points lie strictly between the endpoints, in order.
**Proof:** Ordered rational arithmetic reduces each inequality to a<b.
**Formalization:** This arithmetic is applied to the verified rational representation. -/
theorem ternary_third_inequalities {a b : Rat} (hab : a < b) :
    a < (2*a+b)/3 ∧ (2*a+b)/3 < (a+2*b)/3 ∧ (a+2*b)/3 < b := by
  grind

/-- **Source:** Jech, Chapter 4, closed real intervals with rational endpoints, pp. 37, 44.
**Definition:** Interpret an endpoint as the ordinal rational principal cut of its totalized code.
**Rationale:** Nested completeness acts on real cuts.
**Formalization:** A malformed endpoint receives the same zero fallback as the previous rational decoder. -/
noncomputable def ternaryEndpoint (q : V) : V := rationalOrdinalReal (rationalOrdinalCodeOrZero q)

/-- **Source:** Jech, Chapter 4, real interpretation of rational intervals, pp. 37, 44.
**Statement:** The ordinal principal cut of a ternary endpoint equals its earlier interpretation.
**Proof:** Compare cut membership using the exact rational order bridge.
**Formalization:** Totalization gives exact agreement on arbitrary endpoint inputs. -/
theorem ternaryEndpoint_eq_rationalReal (q : V) : ternaryEndpoint q = rationalReal q := by
  apply ext
  intro x
  rw [ternaryEndpoint, rationalOrdinalReal, mem_principalCut, mem_rationalReal, rationalOrdinalSet_eq_rationalSet]
  constructor
  · rintro ⟨hx, hl⟩
    have hx' : x ∈ˢ rationalOrdinalSet := (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ hx
    have he : rationalOrdinalCodeOrZero x = x := by
      classical
      rw [rationalOrdinalCodeOrZero, ite_eq_left hx']
    exact ⟨hx, rationalLT_iff_ordinalCodeOrZero.mpr (he.symm ▸ hl)⟩
  · rintro ⟨hx, hl⟩
    have hx' : x ∈ˢ rationalOrdinalSet := (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ hx
    exact ⟨hx, by
      have h := rationalLT_iff_ordinalCodeOrZero.mp hl
      classical
      rw [rationalOrdinalCodeOrZero, ite_eq_left hx'] at h
      exact h⟩

/-- **Source:** Jech, Chapter 4, closed real intervals with rational endpoints, pp. 37, 44.
**Definition:** Interpret a rational endpoint code as a closed interval of ordinal rational cuts.
**Rationale:** This is the real set retained at each stage.
**Formalization:** The interval is separated from the actual cut carrier. -/
noncomputable def ternaryClosedInterval (p : V) : V :=
  closedOrderInterval CutLT realOrdinalSet (ternaryEndpoint (pairFirst p)) (ternaryEndpoint (pairSecond p))

/-- **Source:** Jech, Chapter 4, real interpretation of rational intervals, pp. 37, 44.
**Statement:** The internal interval has the same endpoints and points as the established real interpretation.
**Proof:** Its principal cuts and ambient carrier coincide with the established constructions.
**Formalization:** The entire closed interval set is equal even for malformed endpoint codes. -/
theorem ternaryClosedInterval_eq (p : V) : ternaryClosedInterval p =
    closedOrderInterval RealLT realSet (rationalReal (pairFirst p)) (rationalReal (pairSecond p)) := by
  rw [ternaryClosedInterval, realOrdinalSet_eq_realSet, ternaryEndpoint_eq_rationalReal,
    ternaryEndpoint_eq_rationalReal]
  rfl

/-- **Source:** Jech, Chapter 4, real interpretation of rational intervals, pp. 37, 44.
**Statement:** The interpreted interval has the corresponding real rational endpoints.
**Proof:** Evaluate the pair coordinates and the definition of realOfRat.
**Formalization:** Makes the bridge to the concrete cut carrier explicit. -/
theorem ternaryClosedInterval_code (a b : Rat) :
    ternaryClosedInterval (rationalIntervalCode a b : V) =
      closedOrderInterval RealLT realSet (realOfRat a) (realOfRat b) := by
  simp only [ternaryClosedInterval_eq, rationalIntervalCode, pairFirst_kpair, pairSecond_kpair, realOfRat]

private theorem ternaryOrdinalSuccessors {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) :
    let t := ternaryOrdinalThird a b
    ternaryLeft (kpair a b) = kpair a (rationalOrdinalAdd a t) ∧
      ternaryRight (kpair a b) = kpair (rationalOrdinalAdd (rationalOrdinalAdd a t) t) b := by
  classical
  simp only [ternaryLeft, ternaryRight, pairFirst_kpair, pairSecond_kpair,
    rationalOrdinalCodeOrZero, ite_eq_left ha, ite_eq_left hb, and_self]

private theorem ternaryOrdinalInterval_data {p : V}
    (hp : IsIntervalCode RationalOrdinalLT rationalOrdinalSet p) :
    ∃ a b l r : V, p = kpair a b ∧ ternaryLeft p = kpair a l ∧ ternaryRight p = kpair r b ∧
      a ∈ˢ rationalOrdinalSet ∧ b ∈ˢ rationalOrdinalSet ∧ l ∈ˢ rationalOrdinalSet ∧ r ∈ˢ rationalOrdinalSet ∧
      RationalOrdinalLT a l ∧ RationalOrdinalLT l r ∧ RationalOrdinalLT r b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp.1
  have hab : RationalOrdinalLT a b := by
    simpa only [pairFirst_kpair, pairSecond_kpair] using hp.2
  let t := ternaryOrdinalThird a b
  let l := rationalOrdinalAdd a t
  let r := rationalOrdinalAdd l t
  have ht : t ∈ˢ rationalOrdinalSet := (ternaryOrdinalThird_spec ha hb hab).1
  have hl : l ∈ˢ rationalOrdinalSet := rationalOrdinalAdd_mem ha ht
  have hr : r ∈ˢ rationalOrdinalSet := rationalOrdinalAdd_mem hl ht
  obtain ⟨heLeft, heRight⟩ := ternaryOrdinalSuccessors ha hb
  refine ⟨a, b, l, r, rfl, heLeft, heRight, ha, hb, hl, hr, ?_⟩
  exact ternaryOrdinalThird_bounds ha hb hab

private theorem ternaryPair_valid {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) (hab : RationalOrdinalLT a b) :
    IsIntervalCode RationalOrdinalLT rationalOrdinalSet (kpair a b) :=
  ⟨kpair_mem_prod.mpr ⟨ha, hb⟩, by simpa only [pairFirst_kpair, pairSecond_kpair] using hab⟩

private theorem ternaryValidity_iff {p : V} :
    IsIntervalCode RationalOrdinalLT rationalOrdinalSet p ↔ IsIntervalCode RationalLT rationalSet p := by
  rw [IsIntervalCode, IsIntervalCode, rationalOrdinalSet_eq_rationalSet]
  constructor <;> rintro ⟨hp, hl⟩ <;> refine ⟨hp, ?_⟩
  · exact (rationalOrdinalLT_iff (interval_pair_coordinates hp).1 (interval_pair_coordinates hp).2).mp hl
  · exact (rationalOrdinalLT_iff (interval_pair_coordinates hp).1 (interval_pair_coordinates hp).2).mpr hl

private theorem ternary_successors_native_valid {p : V}
    (hp : IsIntervalCode RationalOrdinalLT rationalOrdinalSet p) :
    IsIntervalCode RationalOrdinalLT rationalOrdinalSet (ternaryLeft p) ∧
      IsIntervalCode RationalOrdinalLT rationalOrdinalSet (ternaryRight p) := by
  obtain ⟨a, b, l, r, _, hleft, hright, ha, hb, hl, hr, hal, _, hrb⟩ := ternaryOrdinalInterval_data hp
  rw [hleft, hright]
  exact ⟨ternaryPair_valid ha hl hal, ternaryPair_valid hr hb hrb⟩

/-- **Source:** Jech, Chapter 4, ternary interval invariants, pp. 37, 44.
**Statement:** Both successors of a valid interval are valid.
**Proof:** The ordinal rational third-points strictly separate the endpoints.
**Formalization:** The recursion remains within the actual rational carrier square. -/
theorem ternary_successors_valid {p : V} (hp : IsIntervalCode RationalLT rationalSet p) :
    IsIntervalCode RationalLT rationalSet (ternaryLeft p) ∧
      IsIntervalCode RationalLT rationalSet (ternaryRight p) := by
  have h := ternary_successors_native_valid (ternaryValidity_iff.mpr hp)
  exact ⟨ternaryValidity_iff.mp h.1, ternaryValidity_iff.mp h.2⟩

/-- **Source:** Jech, Chapter 4, ternary interval endpoints, pp. 37, 44.
**Statement:** On a reduced ordinal rational, the ternary endpoint is its principal cut.
**Proof:** On the carrier the totalized code returns the original input.
**Formalization:** Both sides are equal as real cuts. -/
theorem ternaryEndpoint_eq_cut {q : V} (hq : q ∈ˢ (rationalOrdinalSet : V)) :
    ternaryEndpoint q = rationalOrdinalReal q := by
  classical
  rw [ternaryEndpoint, rationalOrdinalCodeOrZero, ite_eq_left hq]

private theorem ternaryClosedInterval_pair {a b : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hb : b ∈ˢ rationalOrdinalSet) : ternaryClosedInterval (kpair a b) =
      closedOrderInterval CutLT realOrdinalSet (rationalOrdinalReal a) (rationalOrdinalReal b) := by
  rw [ternaryClosedInterval, pairFirst_kpair, pairSecond_kpair, ternaryEndpoint_eq_cut ha, ternaryEndpoint_eq_cut hb]

private theorem ternary_successors_native_nested {p : V}
    (hp : IsIntervalCode RationalOrdinalLT rationalOrdinalSet p) :
    ternaryClosedInterval (ternaryLeft p) ⊆ˢ ternaryClosedInterval p ∧
      ternaryClosedInterval (ternaryRight p) ⊆ˢ ternaryClosedInterval p := by
  obtain ⟨a, b, l, r, hpair, hleft, hright, ha, hb, hl, hr, hal, hlr, hrb⟩ := ternaryOrdinalInterval_data hp
  rw [hleft, hright, hpair, ternaryClosedInterval_pair ha hl, ternaryClosedInterval_pair hr hb,
    ternaryClosedInterval_pair ha hb]
  have horder := rationalOrdinalLT_linearOrder (V := V)
  have hlb := horder.trans hl hr hb hlr hrb
  have har := horder.trans ha hl hr hal hlr
  constructor
  · exact closedOrderInterval_mono realOrdinalSet_complete.toIsStrictOrderOn
      (rationalOrdinalReal_mem ha) (rationalOrdinalReal_mem hb) (rationalOrdinalReal_mem ha) (rationalOrdinalReal_mem hl)
      (Or.inr rfl) (Or.inl ((principalCut_order_iff horder hl hb).mp hlb))
  · exact closedOrderInterval_mono realOrdinalSet_complete.toIsStrictOrderOn
      (rationalOrdinalReal_mem ha) (rationalOrdinalReal_mem hb) (rationalOrdinalReal_mem hr) (rationalOrdinalReal_mem hb)
      (Or.inl ((principalCut_order_iff horder ha hr).mp har)) (Or.inr rfl)

/-- **Source:** Jech, Chapter 4, nested ternary intervals, pp. 37, 44.
**Statement:** Both successor closed intervals lie in their parent interval.
**Proof:** Compare principal cuts at the ordinal rational third-points.
**Formalization:** The containment concerns actual sets of real cuts. -/
theorem ternary_successors_nested {p : V} (hp : IsIntervalCode RationalLT rationalSet p) :
    ternaryClosedInterval (ternaryLeft p) ⊆ˢ ternaryClosedInterval p ∧
      ternaryClosedInterval (ternaryRight p) ⊆ˢ ternaryClosedInterval p :=
  ternary_successors_native_nested (ternaryValidity_iff.mpr hp)

private theorem ternary_successors_native_separated {p x y : V}
    (hp : IsIntervalCode RationalOrdinalLT rationalOrdinalSet p)
    (hx : x ∈ˢ ternaryClosedInterval (ternaryLeft p))
    (hy : y ∈ˢ ternaryClosedInterval (ternaryRight p)) : CutLT x y := by
  obtain ⟨a, b, l, r, _, hleft, hright, ha, hb, hl, hr, _, hlr, _⟩ := ternaryOrdinalInterval_data hp
  rw [hleft, ternaryClosedInterval_pair ha hl] at hx
  rw [hright, ternaryClosedInterval_pair hr hb] at hy
  obtain ⟨hxR, _, hxle⟩ := mem_closedOrderInterval.mp hx
  obtain ⟨hyR, hyle, _⟩ := mem_closedOrderInterval.mp hy
  have hgap : CutLT (rationalOrdinalReal l) (rationalOrdinalReal r) :=
    (principalCut_order_iff rationalOrdinalLT_linearOrder hl hr).mp hlr
  have hxy : CutLT x (rationalOrdinalReal r) := by
    rcases hxle with h | h
    · exact realOrdinalSet_complete.trans hxR (rationalOrdinalReal_mem hl) (rationalOrdinalReal_mem hr) h hgap
    · exact h ▸ hgap
  rcases hyle with h | h
  · exact realOrdinalSet_complete.trans hxR (rationalOrdinalReal_mem hr) hyR hxy h
  · exact h ▸ hxy

/-- **Source:** Jech, Chapter 4, distinctness of ternary codes, pp. 37, 44.
**Statement:** Every point of the left successor is strictly below every point of the right successor.
**Proof:** The facing principal cuts are separated by the positive third-width.
**Formalization:** In particular the two closed successor sets are disjoint. -/
theorem ternary_successors_separated {p x y : V}
    (hp : IsIntervalCode RationalLT rationalSet p)
    (hx : x ∈ˢ ternaryClosedInterval (ternaryLeft p))
    (hy : y ∈ˢ ternaryClosedInterval (ternaryRight p)) : RealLT x y :=
  ternary_successors_native_separated (ternaryValidity_iff.mpr hp) hx hy

/-!
## Following an infinite binary instruction sequence

The construction starts before any digit has been read, with $I_0=[0,1]$.
After reading digit $n$, it produces $I_{n+1}$ by the rule above. A paired
state stores the natural-number counter and the current rational interval.
The omega-recursion theorem supplies a single internal function containing
all the states; it is not an informal list living outside the set universe.

The resulting real is specified canonically. Collect the real left
endpoints of all the intervals, and take the union of those lower cuts.
This union is their supremum. Nestedness shows that it belongs to every
interval. In particular it lies in $[0,1]$.

<details class="proof" markdown="1">
<summary>Proof that each instruction sequence defines a real</summary>

Induction preserves the strict order of the rational endpoints and the
containment of each new closed interval in its predecessor. The internal
graph of the corresponding real endpoint pairs therefore satisfies the
nested-interval theorem. Every right endpoint is an upper bound for all
the left endpoints, so their supremum lies between the two endpoints at
every stage. The cut-union formula fixes this real without making a new
choice of a point for every sequence.

</details>
-/

/-- **Source:** Jech, Chapter 4, binary ternary coding in equation (4.1), p.37.
**Definition:** A zero value chooses the left successor and every other value
chooses the right successor. **Rationale:** On binary functions these are
exactly the two digit cases. **Formalization:** A total assignment permits
omega recursion before any typing premise is imposed. -/
noncomputable def ternaryNext (f n p : V) : V := by
  classical
  exact if value f n = empty then ternaryLeft p else ternaryRight p

/-- **Source:** Jech, Chapter 4, successive ternary prefixes, p.37.
**Definition:** Advance the counter and update the interval according to its digit.
**Rationale:** A single state supports a uniquely determined recursive transition.
**Formalization:** Both components are internal sets. -/
noncomputable def ternaryStep (f z : V) : V :=
  kpair (vsucc (pairFirst z)) (ternaryNext f (pairFirst z) (pairSecond z))

/-- **Source:** Jech, Chapter 4, ternary coding recursion, p.37.
**Definition:** Iterate the transition from counter zero and interval [0,1].
**Rationale:** The stage-zero interval precedes all digit choices.
**Formalization:** Uses the internal omega-iteration graph proved in Chapter 2. -/
noncomputable def ternaryStates (f : V) : V :=
  omegaIteration (ternaryStep f) (kpair empty (kpair rationalOrdinalZero rationalOrdinalOne))

/-- **Source:** Jech, Chapter 4, stage index in ternary coding, p.37.
**Statement:** The counter in the nth recursive state equals n.
**Proof:** Natural induction using the iteration equations.
**Formalization:** All indices are members of the internal omega. -/
theorem ternaryStates_counter (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (value (ternaryStates f) n) = n := by
  apply natural_induction (fun n => pairFirst (value (ternaryStates f) n) = n) _ _ hn
  · rw [ternaryStates, omegaIteration_zero, pairFirst_kpair]
  · intro n hn ih
    change pairFirst (value (omegaIteration _ _) (vsucc n)) = _
    rw [omegaIteration_succ _ _ hn]
    change pairFirst (kpair (vsucc (pairFirst (value (ternaryStates f) n))) _) = _
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 4, finite ternary prefixes, p.37.
**Definition:** Read the interval component of the nth state.
**Rationale:** Its endpoints describe all possible continuations of that prefix.
**Formalization:** The state graph is evaluated at the internal natural index. -/
noncomputable def ternaryIntervalAt (f n : V) : V :=
  pairSecond (value (ternaryStates f) n)

/-- **Source:** Jech, Chapter 4, initial ternary interval, p. 37.
**Statement:** The interval at zero has the ordinal rational endpoints zero and one.
**Proof:** Evaluate the initial state.
**Formalization:** No digit is read at stage zero. -/
theorem ternaryIntervalAt_zero_native (f : V) :
    ternaryIntervalAt f empty = kpair rationalOrdinalZero rationalOrdinalOne := by
  rw [ternaryIntervalAt, ternaryStates, omegaIteration_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, initial ternary interval, p. 37.
**Statement:** The interval at zero equals the earlier rational code for the pair zero and one.
**Proof:** Both presentations of the ordinal fraction constants use the same codes.
**Formalization:** The comparison preserves the existing initial-value equation. -/
theorem ternaryIntervalAt_zero (f : V) :
    ternaryIntervalAt f empty = rationalIntervalCode 0 1 :=
  (ternaryIntervalAt_zero_native f).trans rfl

/-- **Source:** Jech, Chapter 4, ternary successor recurrence, p.37.
**Statement:** Stage n+1 applies the nth digit to the stage-n interval.
**Proof:** Evaluate the iteration transition and its counter invariant.
**Formalization:** This is the exact internal recurrence behind ternary coding. -/
theorem ternaryIntervalAt_succ (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ternaryIntervalAt f (vsucc n) = ternaryNext f n (ternaryIntervalAt f n) := by
  change pairSecond (value (omegaIteration _ _) (vsucc n)) = _
  rw [omegaIteration_succ _ _ hn]
  change pairSecond (kpair _ (ternaryNext f
    (pairFirst (value (ternaryStates f) n)) (ternaryIntervalAt f n))) = _
  rw [pairSecond_kpair, ternaryStates_counter f hn]

/-- **Source:** Jech, Chapter 4, ternary interval invariants, p.37.
**Statement:** Every interval stage is a valid nondegenerate rational interval.
**Proof:** The initial endpoints are ordered and each of the two successors
preserves validity. **Formalization:** This holds even before f is restricted
to a binary function. -/
theorem ternaryIntervalAt_native_valid (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    IsIntervalCode RationalOrdinalLT rationalOrdinalSet (ternaryIntervalAt f n) := by
  classical
  apply natural_induction (fun n => IsIntervalCode RationalOrdinalLT rationalOrdinalSet (ternaryIntervalAt f n)) _ _ hn
  · rw [ternaryIntervalAt_zero_native]
    exact ternaryPair_valid rationalOrdinalZero_mem rationalOrdinalOne_mem rationalOrdinalZero_lt_one
  · intro n hn ih
    rw [ternaryIntervalAt_succ f hn]
    unfold ternaryNext
    split
    · exact (ternary_successors_native_valid ih).1
    · exact (ternary_successors_native_valid ih).2

/-- **Source:** Jech, Chapter 4, ternary interval invariants, p. 37.
**Statement:** At each natural stage the interval has ordered endpoints in the established rational carrier.
**Proof:** Transfer the ordinal interval validity across the equality of the carriers and their orders.
**Formalization:** This retains the earlier validity interface. -/
theorem ternaryIntervalAt_valid (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    IsIntervalCode RationalLT rationalSet (ternaryIntervalAt f n) :=
  ternaryValidity_iff.mp (ternaryIntervalAt_native_valid f hn)

/-- **Source:** Jech, Chapter 4, nested ternary intervals, p.37.
**Statement:** The real interval at each successor is contained in its predecessor.
**Proof:** Both possible digit choices are contained successors.
**Formalization:** The containment is between internal real subsets. -/
theorem ternaryIntervalAt_nested (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ternaryClosedInterval (ternaryIntervalAt f (vsucc n)) ⊆ˢ
      ternaryClosedInterval (ternaryIntervalAt f n) := by
  classical
  rw [ternaryIntervalAt_succ f hn]
  unfold ternaryNext
  split
  · exact (ternary_successors_native_nested (ternaryIntervalAt_native_valid f hn)).1
  · exact (ternary_successors_native_nested (ternaryIntervalAt_native_valid f hn)).2

/-- **Source:** Jech, Chapter 4, width of a ternary interval, pp. 37, 44.
**Definition:** The ordinal rational width is the right endpoint minus the left endpoint.
**Rationale:** The width controls distances between points with a common ternary prefix.
**Formalization:** Both operands are coordinates of a single endpoint pair. -/
noncomputable def ternaryOrdinalWidth (p : V) : V :=
  rationalOrdinalAdd (pairSecond p) (rationalOrdinalNeg (pairFirst p))

private theorem ternaryOrdinalWidth_pair_of_add {a b w : V} (ha : a ∈ˢ (rationalOrdinalSet : V))
    (hw : w ∈ˢ rationalOrdinalSet) (he : rationalOrdinalAdd a w = b) :
    ternaryOrdinalWidth (kpair a b) = w := by
  rw [ternaryOrdinalWidth, pairFirst_kpair, pairSecond_kpair, ← he,
    rationalOrdinalAdd_comm ha hw, rationalOrdinalAdd_assoc hw ha (rationalOrdinalNeg_mem ha),
    rationalOrdinalAdd_neg ha, rationalOrdinalAdd_zero hw]

private theorem ternaryNext_width (f n : V) {p : V}
    (hp : IsIntervalCode RationalOrdinalLT rationalOrdinalSet p) : ternaryOrdinalWidth (ternaryNext f n p) =
      rationalOrdinalMul (rationalOrdinalInv ternaryOrdinalThree) (ternaryOrdinalWidth p) := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp.1
  have hab : RationalOrdinalLT a b := by
    simpa only [pairFirst_kpair, pairSecond_kpair] using hp.2
  let t := ternaryOrdinalThird a b
  let l := rationalOrdinalAdd a t
  let r := rationalOrdinalAdd l t
  have hs : t ∈ˢ rationalOrdinalSet ∧ RationalOrdinalLT rationalOrdinalZero t ∧
      rationalOrdinalAdd r t = b := ternaryOrdinalThird_spec ha hb hab
  have hr : r ∈ˢ rationalOrdinalSet := rationalOrdinalAdd_mem (rationalOrdinalAdd_mem ha hs.1) hs.1
  obtain ⟨hleft, hright⟩ := ternaryOrdinalSuccessors ha hb
  have hwidth : ternaryOrdinalWidth (kpair a b) = rationalOrdinalAdd b (rationalOrdinalNeg a) := by
    simp only [ternaryOrdinalWidth, pairFirst_kpair, pairSecond_kpair]
  rw [hwidth]
  change ternaryOrdinalWidth (ternaryNext f n (kpair a b)) = t
  unfold ternaryNext
  split
  · rw [hleft]
    exact ternaryOrdinalWidth_pair_of_add ha hs.1 rfl
  · rw [hright]
    exact ternaryOrdinalWidth_pair_of_add hr hs.1 hs.2.2

/-- **Source:** Jech, Chapter 4, lengths of the ternary prefix intervals, pp. 37, 44.
**Statement:** The interval width at an internal stage is exactly the ordinal ternary scale.
**Proof:** The initial width is one and either successor has one third of its predecessor's width.
**Formalization:** The induction is on internal naturals and the widths are actual rational codes. -/
theorem ternaryIntervalAt_width (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ternaryOrdinalWidth (ternaryIntervalAt f n) = ternaryOrdinalScale n := by
  apply natural_induction (fun n => ternaryOrdinalWidth (ternaryIntervalAt f n) = ternaryOrdinalScale n) ?_ ?_ hn
  · rw [ternaryIntervalAt_zero_native, ternaryOrdinalScale_zero]
    exact ternaryOrdinalWidth_pair_of_add rationalOrdinalZero_mem rationalOrdinalOne_mem
      (rationalOrdinalZero_add rationalOrdinalOne_mem)
  · intro n hn ih
    rw [ternaryIntervalAt_succ f hn, ternaryNext_width f n (ternaryIntervalAt_native_valid f hn),
      ternaryOrdinalScale_succ hn, ih]

private theorem ternaryEndpoint_mem (q : V) : ternaryEndpoint q ∈ˢ realOrdinalSet :=
  rationalOrdinalReal_mem (rationalOrdinalCodeOrZero_mem q)

/-- **Source:** Jech, Chapter 4, real endpoint sequence of ternary intervals, p. 37.
**Definition:** The internal omega graph of the two embedded rational endpoints.
**Rationale:** It supplies the endpoint pairs for the nested-interval theorem.
**Formalization:** Separation bounds the graph by omega times the square of the cut carrier. -/
noncomputable def ternaryEndpoints (f : V) : V :=
  boundedGraph omega (prod realOrdinalSet realOrdinalSet) (fun n =>
    kpair (ternaryEndpoint (pairFirst (ternaryIntervalAt f n)))
      (ternaryEndpoint (pairSecond (ternaryIntervalAt f n))))

private theorem ternaryEndpoints_native (f : V) :
    IsFunctionFrom (ternaryEndpoints f) omega (prod realOrdinalSet realOrdinalSet) :=
  boundedGraph_isFunctionFrom (fun _ _ => kpair_mem_prod.mpr ⟨ternaryEndpoint_mem _, ternaryEndpoint_mem _⟩)

/-- **Source:** Jech, Chapter 4, real endpoint sequence of ternary intervals, p. 37.
**Statement:** The endpoint graph's values are the pairs of principal cuts of the stage endpoints.
**Proof:** Evaluate the bounded graph at its natural-ordinal index.
**Formalization:** The domain and codomain bounds ensure the assigned pair occurs in the graph. -/
theorem ternaryEndpoints_value (f : V) {n : V} (hn : n ∈ˢ (omega : V)) : value (ternaryEndpoints f) n =
    kpair (ternaryEndpoint (pairFirst (ternaryIntervalAt f n)))
      (ternaryEndpoint (pairSecond (ternaryIntervalAt f n))) :=
  value_boundedGraph hn (kpair_mem_prod.mpr ⟨ternaryEndpoint_mem _, ternaryEndpoint_mem _⟩)

/-- **Source:** Jech, Chapter 4, real endpoint sequence of ternary intervals, p. 37.
**Statement:** The graph equals the earlier endpoint graph into the real square.
**Proof:** Bounded graphs and Replacement graphs coincide when all values meet the bound,
and the endpoint comparisons identify their assignments.
**Formalization:** The entire graphs are equal as internal sets. -/
theorem ternaryEndpoints_eq (f : V) : ternaryEndpoints f =
    graph omega (fun n => kpair (rationalReal (pairFirst (ternaryIntervalAt f n)))
      (rationalReal (pairSecond (ternaryIntervalAt f n)))) := by
  rw [ternaryEndpoints, boundedGraph_eq_graph (fun _ _ =>
    kpair_mem_prod.mpr ⟨ternaryEndpoint_mem _, ternaryEndpoint_mem _⟩)]
  simp only [ternaryEndpoint_eq_rationalReal]

/-- **Source:** Jech, Chapter 4, real endpoint sequence of ternary intervals, p. 37.
**Statement:** The endpoint graph is a function from omega to the real square.
**Proof:** Identify the ordinal cut carrier with the established real carrier.
**Formalization:** This comparison retains the established graph type. -/
theorem ternaryEndpoints_typed (f : V) :
    IsFunctionFrom (ternaryEndpoints f) omega (prod realSet realSet) := by
  simpa only [realOrdinalSet_eq_realSet] using ternaryEndpoints_native f

/-- **Source:** Jech, Chapter 4, ternary limits in equation (4.1), p. 37.
**Definition:** The coded real is the union of the set of all left-endpoint cuts.
**Rationale:** It is the canonically specified supremum of those endpoints.
**Formalization:** Uses an internal Replacement image followed by Union. -/
noncomputable def ternaryReal (f : V) : V :=
  sUnion (image (fun n => pairFirst (value (ternaryEndpoints f) n)) omega)

/-- **Source:** Jech, Chapter 4, existence of the ternary-coded real, p. 37.
**Statement:** The canonical cut is an ordinal real cut and lies in every stage interval.
**Proof:** Apply the cut-union nested-interval theorem to the verified endpoint graph.
**Formalization:** The least upper bound is an internal union over the bounded endpoint graph. -/
theorem ternaryReal_native_spec (f : V) :
    ternaryReal f ∈ˢ (realOrdinalSet : V) ∧ ∀ n, n ∈ˢ (omega : V) →
      ternaryReal f ∈ˢ ternaryClosedInterval (ternaryIntervalAt f n) := by
  have hord : ∀ n, n ∈ˢ (omega : V) →
      OrderLE CutLT (pairFirst (value (ternaryEndpoints f) n))
        (pairSecond (value (ternaryEndpoints f) n)) := by
    intro n hn
    rw [ternaryEndpoints_value f hn, pairFirst_kpair, pairSecond_kpair]
    have hp := ternaryIntervalAt_native_valid f hn
    have hc := interval_pair_coordinates hp.1
    rw [ternaryEndpoint_eq_cut hc.1, ternaryEndpoint_eq_cut hc.2]
    exact Or.inl ((principalCut_order_iff rationalOrdinalLT_linearOrder hc.1 hc.2).mp hp.2)
  have hstep : ∀ n, n ∈ˢ (omega : V) →
      closedOrderInterval CutLT realOrdinalSet
        (pairFirst (value (ternaryEndpoints f) (vsucc n)))
        (pairSecond (value (ternaryEndpoints f) (vsucc n))) ⊆ˢ
      closedOrderInterval CutLT realOrdinalSet
        (pairFirst (value (ternaryEndpoints f) n))
        (pairSecond (value (ternaryEndpoints f) n)) := by
    intro n hn
    rw [ternaryEndpoints_value f (vsucc_mem_omega hn), ternaryEndpoints_value f hn,
      pairFirst_kpair, pairSecond_kpair, pairFirst_kpair, pairSecond_kpair]
    exact ternaryIntervalAt_nested f hn
  have hs := dedekindCuts_nested_interval_supremum rationalOrdinalLT_linearOrder
    (ternaryEndpoints_native f) hord hstep
  refine ⟨hs.1.1.1, ?_⟩
  intro n hn
  have h := hs.2 n hn
  rw [ternaryEndpoints_value f hn, pairFirst_kpair, pairSecond_kpair] at h
  exact h

/-- **Source:** Jech, Chapter 4, existence of the ternary-coded real, p. 37.
**Statement:** The canonical cut belongs to the established real carrier and to every stage interval.
**Proof:** Transfer the ordinal-cut result across equality of the real carriers.
**Formalization:** The interval membership is unchanged by the comparison. -/
theorem ternaryReal_spec (f : V) :
    ternaryReal f ∈ˢ (realSet : V) ∧ ∀ n, n ∈ˢ (omega : V) →
      ternaryReal f ∈ˢ ternaryClosedInterval (ternaryIntervalAt f n) := by
  simpa only [realOrdinalSet_eq_realSet] using ternaryReal_native_spec f

/-!
## Recovering the digits

Two different binary sequences cannot produce the same real. If they
have agreed up to a given stage, they have reached the same parent
interval. Opposite next digits then put their resulting reals on
opposite sides of its missing middle third. Thus equality of the
resulting reals forces equality of every digit.

This proves the lower bound needed for the continuum computation:
the binary sequence space injects into the real line. The argument
uses separation of sibling intervals. Uniqueness of the point in a
single branch's intersection, and the geometric convergence of its
endpoints, give further descriptions of the same coding; neither is
silently assumed in the injection proof.

<details class="proof" markdown="1">
<summary>Proof that ternary coding is injective</summary>

Suppose two sequences give the same real. At stage zero their intervals
coincide. Assume their stage-n intervals coincide. If exactly one nth
digit were zero, the common real would belong to both the left and the
right successor. The separation theorem would then make it strictly
smaller than itself, a contradiction. Binary values have only the two
possibilities zero and one, so the digits agree. Their successor
intervals therefore agree as well. Induction proves agreement at every
stage and every coordinate. Extensionality identifies the two internal
function graphs.

</details>
-/

/-- **Source:** Jech, Chapter 4, injectivity of the ternary map in equation (4.1), p.37.
**Statement:** Equal coded reals and equal current intervals force equal next
binary digits and equal successor intervals.
**Proof:** Different digit choices put the common point in separated successors.
**Formalization:** Binary typing excludes any third possible value. -/
theorem ternary_equal_next {f g n : V}
    (hf : IsFunctionFrom f omega (vnat 2)) (hg : IsFunctionFrom g omega (vnat 2))
    (he : ternaryReal f = ternaryReal g) (hn : n ∈ˢ (omega : V))
    (hi : ternaryIntervalAt f n = ternaryIntervalAt g n) :
    value f n = value g n ∧ ternaryIntervalAt f (vsucc n) = ternaryIntervalAt g (vsucc n) := by
  classical
  have hzero : value f n = empty ↔ value g n = empty := by
    constructor
    · intro hfz
      apply Classical.byContradiction
      intro hgn
      have hx := (ternaryReal_spec f).2 (vsucc n) (vsucc_mem_omega hn)
      have hy := (ternaryReal_spec g).2 (vsucc n) (vsucc_mem_omega hn)
      rw [ternaryIntervalAt_succ f hn, ternaryNext, ite_eq_left hfz] at hx
      rw [ternaryIntervalAt_succ g hn, ternaryNext, ite_eq_right hgn, ← hi, ← he] at hy
      exact realOrdinalSet_complete.irrefl (ternaryReal_native_spec f).1
        (ternary_successors_native_separated (ternaryIntervalAt_native_valid f hn) hx hy)
    · intro hgz
      apply Classical.byContradiction
      intro hfn
      have hx := (ternaryReal_spec g).2 (vsucc n) (vsucc_mem_omega hn)
      have hy := (ternaryReal_spec f).2 (vsucc n) (vsucc_mem_omega hn)
      rw [ternaryIntervalAt_succ g hn, ternaryNext, ite_eq_left hgz] at hx
      rw [ternaryIntervalAt_succ f hn, ternaryNext, ite_eq_right hfn, hi, he] at hy
      exact realOrdinalSet_complete.irrefl (ternaryReal_native_spec g).1
        (ternary_successors_native_separated (ternaryIntervalAt_native_valid g hn) hx hy)
  have hval : value f n = value g n := by
    by_cases hfz : value f n = empty
    · exact hfz.trans (hzero.mp hfz).symm
    · have hgn : value g n ≠ empty := fun h => hfz (hzero.mpr h)
      have hfo := (mem_two_iff.mp (function_value_mem hf hn)).resolve_left hfz
      have hgo := (mem_two_iff.mp (function_value_mem hg hn)).resolve_left hgn
      exact hfo.trans hgo.symm
  refine ⟨hval, ?_⟩
  rw [ternaryIntervalAt_succ f hn, ternaryIntervalAt_succ g hn]
  simp only [ternaryNext, hval, hi]

/-- **Source:** Jech, Chapter 4, ternary injection in equation (4.1), p.37.
**Statement:** Two binary omega functions with equal ternary reals are equal.
**Proof:** Induction recovers their equal intervals and equal digits; function
extensionality then identifies the graphs.
**Formalization:** Injectivity is restricted to the actual internal binary function space. -/
theorem ternaryReal_injective {f g : V}
    (hf : IsFunctionFrom f omega (vnat 2)) (hg : IsFunctionFrom g omega (vnat 2))
    (he : ternaryReal f = ternaryReal g) : f = g := by
  have hi : ∀ n, n ∈ˢ (omega : V) → ternaryIntervalAt f n = ternaryIntervalAt g n := by
    intro n hn
    apply natural_induction (fun n => ternaryIntervalAt f n = ternaryIntervalAt g n) _ _ hn
    · rw [ternaryIntervalAt_zero, ternaryIntervalAt_zero]
    · intro n hn ih
      exact (ternary_equal_next hf hg he hn ih).2
  apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
  intro n hn
  have hnω : n ∈ˢ (omega : V) := hf.2.1 ▸ hn
  exact (ternary_equal_next hf hg he hnω (hi n hnω)).1

/-- **Source:** Jech, Chapter 4, set-coded ternary injection in equation (4.1), p.37.
**Statement:** The graph of ternary coding injects binary sequences into the real carrier.
**Proof:** Every assigned cut is real and the preceding theorem proves injectivity.
**Formalization:** Replacement supplies the actual function graph witnessing cardinal comparison. -/
theorem ternaryReal_graph :
    IsInjectionFrom (graph (functionSet omega (vnat 2) : V) ternaryReal)
      (functionSet omega (vnat 2)) realSet := by
  refine ⟨graph_isFunctionFrom (fun f _ => (ternaryReal_spec f).1), ?_⟩
  apply graph_isInjective
  intro f g hf hg he
  exact ternaryReal_injective (mem_functionSet.mp hf) (mem_functionSet.mp hg) he

/-- **Source:** Jech, Chapter 4, lower bound in equation (4.1), p.37.
**Statement:** The power set of omega injects into the real carrier.
**Proof:** Convert subsets to binary characteristic functions and then use ternary coding.
**Formalization:** Both injections are witnessed by internal function graphs. -/
theorem power_omega_cardinalLE_reals : CardinalLE (power (omega : V)) realSet :=
  (powerSet_equinumerous_binaryFunctions omega).cardinalLE.trans
    ⟨graph (functionSet omega (vnat 2)) ternaryReal, ternaryReal_graph⟩

/-!
## The set of all coded points

The **ternary Cantor set** is the image of this binary coding. Specifying
an element by its zero-or-one instruction sequence is unambiguous: the
injectivity theorem recovers that unique sequence. In terms of base-three
digits, the instructions use only digits zero and two. The topological
properties of the middle-thirds set require further arguments; the
cardinal comparison here already follows from the explicit bijection
with binary sequences.
-/

/-- **Source:** Jech, Chapter 4, ternary Cantor set, p.37 and Exercise 4.7, p.45.
**Definition:** The image of all binary omega sequences under the constructed ternary coding.
**Rationale:** Every point records one infinite sequence of outer-third choices.
**Formalization:** Replacement produces the actual subset of the real carrier. -/
noncomputable def ternaryCantorSet : V :=
  image ternaryReal (functionSet omega (vnat 2))

/-- **Source:** Jech, Chapter 4, Cantor coding, p.37.
**Statement:** The ternary Cantor carrier consists of real points.
**Proof:** Each point has a binary sequence preimage and every coded cut is real.
**Formalization:** This is carrier containment, without assuming topological perfectness. -/
theorem ternaryCantorSet_subset : (ternaryCantorSet : V) ⊆ˢ realSet := by
  intro x hx
  obtain ⟨f, _, rfl⟩ := mem_image.mp hx
  exact (ternaryReal_spec f).1

/-- **Source:** Jech, Chapter 4, binary sequences and the Cantor set, p.37.
**Statement:** Ternary coding is a bijection from binary sequences onto its Cantor carrier.
**Proof:** Restrict the injection's codomain to its range, which is the defining image.
**Formalization:** The bijection is the same internal graph as the real injection. -/
theorem ternaryCantorSet_bijection :
    IsBijectionFrom (graph (functionSet omega (vnat 2) : V) ternaryReal)
      (functionSet omega (vnat 2)) ternaryCantorSet := by
  have h := (ternaryReal_graph (V := V)).toRange
  rw [ran_graph_eq_image] at h
  exact h

/-- **Source:** Jech, Chapter 4, cardinality of the Cantor set, p.37.
**Statement:** The ternary Cantor carrier is equinumerous with the power set of omega.
**Proof:** Compose the inverse coding bijection with the characteristic-function bijection.
**Formalization:** Uses no Choice or well-ordering of either uncountable carrier. -/
theorem ternaryCantorSet_equinumerous_power_omega :
    EquinumerousSets (ternaryCantorSet : V) (power omega) :=
  (EquinumerousSets.symm ⟨graph (functionSet omega (vnat 2)) ternaryReal,
    ternaryCantorSet_bijection⟩).trans (powerSet_equinumerous_binaryFunctions omega).symm

end Jech.Chapter04
