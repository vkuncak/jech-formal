import Jech.Chapter04.ClosedIntervals
import Jech.Chapter04.Borel

/-!
# Baire category on the real line

## Theorem 4.8: countably many dense open requirements

**Theorem.** The intersection of an omega-indexed sequence of dense
open subsets of the real line is dense.

Each open set specifies a requirement that can be met locally, and
density says that meeting it is possible inside any interval already
chosen. The theorem says that countably many such requirements can be
met together inside every nonempty open interval.

<details class="proof" markdown="1">
<summary>Proof by least rational intervals</summary>

Start with an open interval $I_0$ in which a common point is desired.
Fix an enumeration of pairs of rational points. Once $I_n$ is chosen,
its intersection with the nth dense open set is nonempty and open.
It contains a nondegenerate closed interval with rational endpoints.
Choose the first pair in the fixed enumeration whose closed interval
is contained in that intersection, and let $I_{n+1}$ be its interior.

The closed intervals are nested. Completeness gives a point in all of
them by taking the supremum of their left endpoints. Membership in
the closed interval at stage $n+1$ puts this point in the nth required
open set. The first shrinking step also puts it in $I_0$. Thus the
intersection of all requirements meets every initial open interval.

The enumeration is fixed once, and each subsequent choice is its least
successful natural index. The recursion therefore uses the explicit
least-index rule from the source, rather than selecting arbitrary
intervals from an unrelated family of nonempty sets. The proof works
in any complete dense endpoint-free order with a countable dense subset.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational interval recursion in Theorem 4.8, p.41.
**Definition:** A valid endpoint code is a carrier pair whose first coordinate
strictly precedes the second.
**Rationale:** In a dense order this names a nonempty open interval.
**Formalization:** The pair and both coordinates are internal sets. -/
def IsIntervalCode (r : V → V → Prop) (P p : V) : Prop :=
  p ∈ˢ prod P P ∧ r (pairFirst p) (pairSecond p)

/-- **Source:** Jech, Chapter 4, interval recursion in Theorem 4.8, p.41.
**Definition:** The open interval named by an endpoint code.
**Rationale:** This keeps the recursive state a single internal object.
**Formalization:** Uses the proved internal endpoint decoders. -/
noncomputable def codedOpenInterval (r : V → V → Prop) (P p : V) : V :=
  orderInterval r P (pairFirst p) (pairSecond p)

/-- **Source:** Jech, Chapter 4, interval recursion in Theorem 4.8, p.41.
**Definition:** The closed interval named by an endpoint code.
**Rationale:** The closed version supplies the nesting needed by completeness.
**Formalization:** Uses the same endpoints as the open interval. -/
noncomputable def codedClosedInterval (r : V → V → Prop) (P p : V) : V :=
  closedOrderInterval r P (pairFirst p) (pairSecond p)

/-- **Source:** Jech, Chapter 4, open intervals in Theorem 4.8, p.41.
**Statement:** A valid code names a nonempty open subset in the order topology.
**Proof:** Its endpoints give a basis member, and density gives an interior point.
**Formalization:** Nonemptiness is proved, not built into a choice operation. -/
theorem intervalCode_open_nonempty {r : V → V → Prop} {P p : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) (hp : IsIntervalCode r P p) :
    codedOpenInterval r P p ∈ˢ orderTopology r P ∧ codedOpenInterval r P p ≠ empty := by
  have hm := interval_pair_coordinates hp.1
  refine ⟨(intervals_basis_orderTopology hP hno).1 _
    (mem_intervalBasis.mpr ⟨pairFirst p, hm.1, pairSecond p, hm.2, rfl⟩), ?_⟩
  obtain ⟨x, hx, hax, hxb⟩ := hP.between hm.1 hm.2 hp.2
  exact ne_empty_of_mem (mem_orderInterval.mpr ⟨hx, hax, hxb⟩)

/-- **Source:** Jech, Chapter 4, shrinking step in Theorem 4.8, p.41.
**Definition:** A successful refinement is a valid new interval whose closed
version lies in the old open interval and the next required set.
**Rationale:** This simultaneously preserves nesting and records one more requirement.
**Formalization:** The inclusion is between actual internal subsets. -/
def IsBaireRefinement (r : V → V → Prop) (P U p q : V) : Prop :=
  IsIntervalCode r P q ∧ codedClosedInterval r P q ⊆ˢ inter (codedOpenInterval r P p) U

/-- **Source:** Jech, Chapter 4, existence of the next rational interval in Theorem 4.8,
p.41. **Statement:** Every valid current interval has a refinement satisfying
a dense open requirement, with endpoints in the given order-dense subset.
**Proof:** The requirement meets the current interval; the resulting nonempty
open intersection contains a smaller closed dense-endpoint interval.
**Formalization:** Produces a code in the bounded dense-endpoint square. -/
theorem baire_refinement_exists {r : V → V → Prop} {P D U p : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hU : U ∈ˢ orderTopology r P)
    (hdense : IsTopologicallyDense (orderTopology r P) P U)
    (hp : IsIntervalCode r P p) :
    ∃ q, q ∈ˢ prod D D ∧ IsBaireRefinement r P U p q := by
  have hI := intervalCode_open_nonempty hP hno hp
  obtain ⟨x, hxI, hxU⟩ := hdense.2 _ hI.1 hI.2
  have hopen := (orderTopology_isTopology hP hno).inter_mem hI.1 hU
  have hne := ne_empty_of_mem (mem_inter.mpr ⟨hxI, hxU⟩)
  obtain ⟨a, ha, b, hb, hab, hsub⟩ := open_contains_closed_dense_interval hP hno hD hopen hne
  refine ⟨kpair a b, kpair_mem_prod.mpr ⟨ha, hb⟩, ?_, ?_⟩
  · refine ⟨kpair_mem_prod.mpr ⟨hD.1 a ha, hD.1 b hb⟩, ?_⟩
    simpa only [pairFirst_kpair, pairSecond_kpair] using hab
  · simpa only [codedClosedInterval, pairFirst_kpair, pairSecond_kpair] using hsub

/-- **Source:** Jech, Chapter 4, least rational-interval index in Theorem 4.8, p.41.
**Definition:** Evaluate the endpoint-pair enumeration at the least index
whose pair gives a successful refinement.
**Rationale:** The rule is uniquely specified by the enumeration and current data.
**Formalization:** The least-index fallback is irrelevant after existence is proved. -/
noncomputable def baireIntervalChoice (r : V → V → Prop) (P U e p : V) : V :=
  value e (ordinalLeast omega (fun n => IsBaireRefinement r P U p (value e n)))

/-- **Source:** Jech, Chapter 4, least rational-interval index in Theorem 4.8, p.41.
**Statement:** The chosen pair is a successful refinement.
**Proof:** A dense-endpoint pair exists and the enumeration reaches it; ordinal
leastness retains the successful predicate.
**Formalization:** The enumeration is a supplied internal surjection. -/
theorem baireIntervalChoice_spec {r : V → V → Prop} {P D U e p : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hU : U ∈ˢ orderTopology r P)
    (hdense : IsTopologicallyDense (orderTopology r P) P U)
    (he : IsFunctionOnto e omega (prod D D)) (hp : IsIntervalCode r P p) :
    IsBaireRefinement r P U p (baireIntervalChoice r P U e p) := by
  obtain ⟨q, hq, hs⟩ := baire_refinement_exists hP hno hD hU hdense hp
  obtain ⟨n, hn, heq⟩ := surjection_value_surjective he hq
  exact (ordinalLeast_spec ordinal_omega
    (fun n => IsBaireRefinement r P U p (value e n)) ⟨n, hn, heq.symm ▸ hs⟩).2.1

/-- **Source:** Jech, Chapter 4, nested-interval recursion in Theorem 4.8, p.41.
**Definition:** A state transition advances the natural counter and chooses
the next interval for the requirement at that counter.
**Rationale:** A single paired state records both the stage and its interval.
**Formalization:** The required-set sequence F and endpoint enumeration e are internal graphs. -/
noncomputable def baireIntervalStep (r : V → V → Prop) (P F e z : V) : V :=
  kpair (vsucc (pairFirst z))
    (baireIntervalChoice r P (value F (pairFirst z)) e (pairSecond z))

/-- **Source:** Jech, Chapter 4, nested-interval recursion in Theorem 4.8, p.41.
**Definition:** The internal omega iteration starts at counter zero and the
specified initial interval code.
**Rationale:** The recursion theorem collects all chosen intervals as a set.
**Formalization:** No image of an unbounded external class is used. -/
noncomputable def baireIntervalStates (r : V → V → Prop) (P F e p : V) : V :=
  omegaIteration (baireIntervalStep r P F e) (kpair empty p)

/-- **Source:** Jech, Chapter 4, recursion counter in Theorem 4.8, p.41.
**Statement:** The counter at stage n is n.
**Proof:** Apply the zero and successor iteration equations by natural induction.
**Formalization:** Indices are members of internal omega. -/
theorem baireIntervalStates_counter (r : V → V → Prop) (P F e p : V)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (value (baireIntervalStates r P F e p) n) = n := by
  apply natural_induction (fun n => pairFirst (value (baireIntervalStates r P F e p) n) = n) _ _ hn
  · rw [baireIntervalStates, omegaIteration_zero, pairFirst_kpair]
  · intro n hn ih
    change pairFirst (value (omegaIteration _ _) (vsucc n)) = _
    rw [omegaIteration_succ _ _ hn]
    change pairFirst (kpair (vsucc (pairFirst (value (baireIntervalStates r P F e p) n))) _) = _
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 4, interval stages in Theorem 4.8, p.41.
**Definition:** The interval code at a stage is the second component of its state.
**Rationale:** The stage counter is only auxiliary bookkeeping.
**Formalization:** This assignment is evaluated only on natural stage indices. -/
noncomputable def baireIntervalAt (r : V → V → Prop) (P F e p n : V) : V :=
  pairSecond (value (baireIntervalStates r P F e p) n)

/-- **Source:** Jech, Chapter 4, initial interval in Theorem 4.8, p.41.
**Statement:** The initial stage has the prescribed interval code.
**Proof:** Evaluate the initial paired state.
**Formalization:** This keeps the initial test interval explicit in the result. -/
theorem baireIntervalAt_zero (r : V → V → Prop) (P F e p : V) :
    baireIntervalAt r P F e p empty = p := by
  rw [baireIntervalAt, baireIntervalStates, omegaIteration_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, recursive intervals in Theorem 4.8, p.41.
**Statement:** The successor interval is the least-index refinement for the current requirement.
**Proof:** Evaluate the transition and replace its counter by the index.
**Formalization:** Gives the exact successful choice used by the construction. -/
theorem baireIntervalAt_succ (r : V → V → Prop) (P F e p : V)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    baireIntervalAt r P F e p (vsucc n) =
      baireIntervalChoice r P (value F n) e (baireIntervalAt r P F e p n) := by
  change pairSecond (value (omegaIteration _ _) (vsucc n)) = _
  rw [omegaIteration_succ _ _ hn]
  change pairSecond (kpair _ (baireIntervalChoice r P
    (value F (pairFirst (value (baireIntervalStates r P F e p) n))) e
    (baireIntervalAt r P F e p n))) = _
  rw [pairSecond_kpair, baireIntervalStates_counter r P F e p hn]

/-- **Source:** Jech, Chapter 4, interval validity invariant in Theorem 4.8, p.41.
**Statement:** Every interval produced by the recursion is valid and nondegenerate.
**Proof:** The initial code is valid, and every successful refinement is valid.
**Formalization:** Every stage stays in the carrier square. -/
theorem baireIntervalAt_valid {r : V → V → Prop} {P D F e p : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hF : IsFunctionFrom F omega (orderTopology r P))
    (hdense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense (orderTopology r P) P (value F n))
    (he : IsFunctionOnto e omega (prod D D)) (hp : IsIntervalCode r P p)
    {n : V} (hn : n ∈ˢ (omega : V)) : IsIntervalCode r P (baireIntervalAt r P F e p n) := by
  apply natural_induction (fun n => IsIntervalCode r P (baireIntervalAt r P F e p n)) _ _ hn
  · rw [baireIntervalAt_zero]
    exact hp
  · intro n hn ih
    rw [baireIntervalAt_succ r P F e p hn]
    exact (baireIntervalChoice_spec hP hno hD (function_value_mem hF hn) (hdense n hn) he ih).1

/-- **Source:** Jech, Chapter 4, shrinking invariant in Theorem 4.8, p.41.
**Statement:** Each next closed interval lies in the previous open interval
and in the current required dense open set.
**Proof:** Apply the successful refinement specification at the current valid code.
**Formalization:** This is the inclusion that supplies every final requirement. -/
theorem baireIntervalAt_refines {r : V → V → Prop} {P D F e p : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hF : IsFunctionFrom F omega (orderTopology r P))
    (hdense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense (orderTopology r P) P (value F n))
    (he : IsFunctionOnto e omega (prod D D)) (hp : IsIntervalCode r P p)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    codedClosedInterval r P (baireIntervalAt r P F e p (vsucc n)) ⊆ˢ
      inter (codedOpenInterval r P (baireIntervalAt r P F e p n)) (value F n) := by
  rw [baireIntervalAt_succ r P F e p hn]
  exact (baireIntervalChoice_spec hP hno hD (function_value_mem hF hn) (hdense n hn) he
    (baireIntervalAt_valid hP hno hD hF hdense he hp hn)).2


/-- **Source:** Jech, Chapter 4, common point in Theorem 4.8, p.41.
**Statement:** For each initial interval, the constructed closed intervals
have a point in that open interval and in every required dense open set.
**Proof:** Form the internal graph of interval codes, use nested closed
interval completeness, and read each requirement from its successor stage.
**Formalization:** Both the interval-code sequence and the chosen point are
obtained from the already proved constructions. -/
theorem baire_nested_point {r : V → V → Prop} {P D F e p : V}
    (hcomp : IsCompleteOrderOn r P) (hP : IsDenseOrderOn r P)
    (hno : HasNoEndpoints r P) (hD : IsDenseSubset r P D)
    (hF : IsFunctionFrom F omega (orderTopology r P))
    (hdense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense (orderTopology r P) P (value F n))
    (he : IsFunctionOnto e omega (prod D D)) (hp : IsIntervalCode r P p) :
    ∃ x, x ∈ˢ P ∧ x ∈ˢ codedOpenInterval r P p ∧
      ∀ n, n ∈ˢ (omega : V) → x ∈ˢ value F n := by
  let C := baireIntervalAt r P F e p
  let G := graph omega C
  have hvalid : ∀ n, n ∈ˢ (omega : V) → IsIntervalCode r P (C n) :=
    fun _ hn => baireIntervalAt_valid hP hno hD hF hdense he hp hn
  have hG : IsFunctionFrom G omega (prod P P) :=
    graph_isFunctionFrom (fun n hn => (hvalid n hn).1)
  have hv : ∀ n, n ∈ˢ (omega : V) → value G n = C n :=
    fun _ hn => value_graph_on omega C hn
  have horder : ∀ n, n ∈ˢ (omega : V) →
      OrderLE r (pairFirst (value G n)) (pairSecond (value G n)) := by
    intro n hn
    rw [hv n hn]
    exact Or.inl (hvalid n hn).2
  have hstep : ∀ n, n ∈ˢ (omega : V) →
      closedOrderInterval r P (pairFirst (value G (vsucc n))) (pairSecond (value G (vsucc n))) ⊆ˢ
      closedOrderInterval r P (pairFirst (value G n)) (pairSecond (value G n)) := by
    intro n hn
    rw [hv n hn, hv (vsucc n) (vsucc_mem_omega hn)]
    intro x hx
    have hi := mem_inter.mp (baireIntervalAt_refines hP hno hD hF hdense he hp hn x hx)
    exact orderInterval_subset_closed r P _ _ x hi.1
  obtain ⟨x, hxP, hx⟩ := nested_closed_intervals hcomp hG horder hstep
  have hxC : ∀ n, n ∈ˢ (omega : V) → x ∈ˢ codedClosedInterval r P (C n) := by
    intro n hn
    have h := hx n hn
    simpa only [codedClosedInterval, hv n hn] using h
  have hreq : ∀ n, n ∈ˢ (omega : V) →
      x ∈ˢ inter (codedOpenInterval r P (C n)) (value F n) :=
    fun n hn => baireIntervalAt_refines hP hno hD hF hdense he hp hn x
      (hxC (vsucc n) (vsucc_mem_omega hn))
  refine ⟨x, hxP, ?_, fun n hn => (mem_inter.mp (hreq n hn)).2⟩
  have hi := (mem_inter.mp (hreq empty empty_mem_omega)).1
  simpa only [C, baireIntervalAt_zero] using hi

/-- **Source:** Jech, Chapter 4, rational-interval enumeration in Theorem 4.8, p.41.
**Statement:** Pairs of points in a countable set have an internal omega enumeration.
**Proof:** Transport the natural-square bijection along the given counting
bijection, then invert it.
**Formalization:** The resulting enumeration is a single supplied internal graph. -/
theorem countable_endpoint_enumeration {D : V} (hc : CountableSet D) :
    ∃ e, IsFunctionOnto e omega (prod D D) := by
  have hs : CountableSet (prod D D) := (cardinalProduct_congr hc hc).trans omega_square_equinumerous
  obtain ⟨e, he⟩ := EquinumerousSets.symm hs
  exact ⟨e, he.1, he.2.2⟩

/-- **Source:** Jech, Chapter 4, Theorem 4.8, p.41, order-complete form.
**Statement:** In a complete dense endpoint-free order with a countable dense
subset, an internal omega intersection of dense open sets is dense.
**Proof:** Enumerate dense endpoint pairs and apply the least-index nested
interval construction inside every nonempty open set.
**Formalization:** The intersection is the carrier-relative intersection
of the range of the given omega-domain graph.
**Axiom note:** No set-level countable Choice step is used. -/
theorem baire_category_order {r : V → V → Prop} {P D F : V}
    (hcomp : IsCompleteOrderOn r P) (hP : IsDenseOrderOn r P)
    (hno : HasNoEndpoints r P) (hD : IsDenseSubset r P D) (hc : CountableSet D)
    (hF : IsFunctionFrom F omega (orderTopology r P))
    (hdense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense (orderTopology r P) P (value F n)) :
    IsTopologicallyDense (orderTopology r P) P (familyInter P (ran F)) := by
  obtain ⟨e, he⟩ := countable_endpoint_enumeration hc
  refine ⟨familyInter_subset P (ran F), ?_⟩
  intro U hU hne
  obtain ⟨a, ha, b, hb, hab, hIU⟩ := open_contains_closed_dense_interval hP hno hD hU hne
  have hp : IsIntervalCode r P (kpair a b) := by
    refine ⟨kpair_mem_prod.mpr ⟨hD.1 a ha, hD.1 b hb⟩, ?_⟩
    simpa only [pairFirst_kpair, pairSecond_kpair] using hab
  obtain ⟨x, hxP, hxI, hxF⟩ := baire_nested_point hcomp hP hno hD hF hdense he hp
  have hxInt : x ∈ˢ orderInterval r P a b := by
    simpa only [codedOpenInterval, pairFirst_kpair, pairSecond_kpair] using hxI
  refine ⟨x, hIU x (orderInterval_subset_closed r P a b x hxInt), mem_familyInter.mpr ⟨hxP, ?_⟩⟩
  intro W hW
  obtain ⟨n, hnW⟩ := mem_ran.mp hW
  have hnω : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨W, hnW⟩
  exact value_eq_of_pair hF.1 hnW ▸ hxF n hnω

/-- **Source:** Jech, Chapter 4, Theorem 4.8 (Baire Category Theorem), p.41.
**Statement:** The intersection of an omega sequence of dense open real
sets is dense in the constructed real line.
**Proof:** Specialize the order-complete theorem using the rational image
as the fixed countable dense subset.
**Formalization:** The source sequence and intersection are internal sets,
and the real topology is the already constructed interval topology. -/
theorem real_baire_category {F : V}
    (hF : IsFunctionFrom F omega realTopology)
    (hdense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense realTopology realSet (value F n)) :
    IsTopologicallyDense realTopology realSet (familyInter realSet (ran F)) :=
  baire_category_order real_complete real_dense real_noEndpoints rationalRealImage_dense
    rationalRealImage_countable hF hdense


/-!
## Nowhere dense sets and first category

A subset is **nowhere dense** when its closure has empty interior.
Equivalently, every nonempty open set contains a smaller nonempty open
set avoiding that closure. A set is of **first category** if it is the
union of a sequence of nowhere dense sets. This describes a different
kind of smallness from countability or measure zero.

**Consequence of Theorem 4.8.** The real line is not of first category.

<details class="proof" markdown="1">
<summary>Proof</summary>

The complement of the closure of a nowhere dense set is open and dense.
If a sequence of nowhere dense sets covered the real line, apply the
Baire theorem to these open dense complements. Their intersection would
be dense and hence nonempty. Any point of it would avoid every member
of the alleged cover, a contradiction.

The complement is dense because an open set disjoint from it would be
contained in the closure, and would therefore belong to that closure's
interior. Empty interior excludes any such nonempty open set.

</details>
-/

/-- **Source:** Jech, Chapter 4, nowhere dense sets before Theorem 4.8, p.41.
**Definition:** A nowhere dense carrier subset has closure with empty interior.
**Rationale:** Closure removes any dependence on omitted boundary points.
**Formalization:** Closure and interior are the actual internal topology constructions. -/
def IsNowhereDense (T X A : V) : Prop :=
  A ⊆ˢ X ∧ topologicalInterior T (topologicalClosure T X A) = empty

/-- **Source:** Jech, Chapter 4, first category, p.41.
**Definition:** A first-category set is the union of an internal omega sequence
of nowhere dense carrier subsets.
**Rationale:** The exact sequence records the countable cover explicitly.
**Formalization:** No unchosen countable family of witnesses replaces the sequence. -/
def IsFirstCategory (T X A : V) : Prop :=
  ∃ F, IsFunctionFrom F omega (power X) ∧
    (∀ n, n ∈ˢ (omega : V) → IsNowhereDense T X (value F n)) ∧ A = sUnion (ran F)

/-- **Source:** Jech, Chapter 4, category consequence of Theorem 4.8, p.41.
**Statement:** The complement of a set with empty interior is dense.
**Proof:** A nonempty open set missing the complement would lie in that interior.
**Formalization:** Density and complement are relative to the supplied carrier. -/
theorem complement_dense_of_interior_empty {T X A : V} (hT : IsTopologyOn T X)
    (hempty : topologicalInterior T A = empty) : IsTopologicallyDense T X (diff X A) := by
  classical
  refine ⟨sep_subset, ?_⟩
  intro U hU hUne
  apply Classical.byContradiction
  intro hn
  have hUA : U ⊆ˢ A := by
    intro x hx
    apply Classical.byContradiction
    intro hxA
    exact hn ⟨x, hx, mem_diff.mpr ⟨hT.open_subset hU x hx, hxA⟩⟩
  have hUI := open_subset_interior hU hUA
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hUne
  exact not_mem_empty x (hempty ▸ hUI x hx)

/-- **Source:** Jech, Chapter 4, category consequence of Theorem 4.8, p.41.
**Statement:** The complement of the closure of a nowhere dense set is open and dense.
**Proof:** The closure is closed, and its empty interior makes the complement dense.
**Formalization:** Both conclusions are derived from the stated topology laws. -/
theorem IsNowhereDense.open_dense_complement_closure {T X A : V}
    (hA : IsNowhereDense T X A) (hT : IsTopologyOn T X) :
    diff X (topologicalClosure T X A) ∈ˢ T ∧
      IsTopologicallyDense T X (diff X (topologicalClosure T X A)) :=
  ⟨(hT.closure_closed A).2, complement_dense_of_interior_empty hT hA.2⟩

/-- **Source:** Jech, Chapter 4, consequence of Theorem 4.8, p.41.
**Statement:** The constructed real line is not of first category.
**Proof:** A point in the Baire intersection of the complements of the
covering closures avoids every member of the proposed cover.
**Formalization:** Uses the exact internal nowhere-dense covering sequence. -/
theorem real_not_firstCategory : ¬ IsFirstCategory (realTopology : V) realSet realSet := by
  rintro ⟨F, hF, hnowhere, hcover⟩
  let C := fun n => diff realSet (topologicalClosure realTopology realSet (value F n))
  let G := graph omega C
  have hGD : ∀ n, n ∈ˢ (omega : V) → C n ∈ˢ realTopology ∧
      IsTopologicallyDense realTopology realSet (C n) :=
    fun n hn => (hnowhere n hn).open_dense_complement_closure real_topology
  have hG : IsFunctionFrom G omega realTopology := graph_isFunctionFrom (fun n hn => (hGD n hn).1)
  have hden := real_baire_category hG (fun n hn =>
    (value_graph_on omega C hn).symm ▸ (hGD n hn).2)
  have hne : (realSet : V) ≠ empty := nonempty_iff_ne_empty.mp real_inhabited
  obtain ⟨x, hxR, hx⟩ := hden.2 realSet real_topology.whole_mem hne
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (hcover ▸ hxR)
  obtain ⟨n, hnA⟩ := mem_ran.mp hA
  have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hnA⟩
  have hv : value F n = A := value_eq_of_pair hF.1 hnA
  have hxC := (mem_familyInter.mp hx).2 (C n)
    (mem_ran.mpr ⟨n, kpair_mem_graph.mpr ⟨hn, rfl⟩⟩)
  apply (mem_diff.mp hxC).2
  exact subset_topologicalClosure real_topology
    (mem_power.mp (function_value_mem hF hn)) x (hv.symm ▸ hxA)

/-!
## Exercise 4.14: the rationals are not a G delta set

**Statement.** Prove that the rational points, viewed as a subset of the
real line, cannot be the intersection of a sequence of open real sets.

The rationals are dense, but the statement says that a countable dense
set cannot have this particular description by open approximations in
the real line. This distinguishes the first countable-intersection class
from arbitrary Borel sets: the rational set is a countable union of
closed singletons and hence is Borel.

<details class="proof" markdown="1">
<summary>Solution</summary>

Suppose the rational set were the intersection of open sets $U_n$.
Each $U_n$ would be dense because it contains every rational point.
Enumerate the rational points as $q_n$. A singleton is closed, and
removing it leaves a dense open real set. Therefore each
$U_n\setminus\{q_n\}$ is dense and open.

Baire's theorem gives a point in all these sets. It belongs to every
$U_n$, so it is rational. But it differs from every enumerated rational
$q_n$, a contradiction. All the sets in the combined sequence are
constructed from the two given sequences, so no selection of infinitely
many additional witnesses enters the argument.

</details>
-/

/-- **Source:** Jech, Chapter 4, density step in Exercise 4.14, p.45.
**Statement:** A carrier subset containing a dense subset is itself dense.
**Proof:** Retain the dense-set witness in each nonempty open set.
**Formalization:** The larger set's carrier inclusion is explicit. -/
theorem topologicallyDense_mono {T X D E : V} (hD : IsTopologicallyDense T X D)
    (hDE : D ⊆ˢ E) (hEX : E ⊆ˢ X) : IsTopologicallyDense T X E := by
  refine ⟨hEX, ?_⟩
  intro U hU hne
  obtain ⟨x, hxU, hxD⟩ := hD.2 U hU hne
  exact ⟨x, hxU, hDE x hxD⟩

/-- **Source:** Jech, Chapter 4, finite dense intersections in Theorem 4.8 and
Exercise 4.14, pp.41,45. **Statement:** Intersecting a dense set with a dense
open set preserves density.
**Proof:** First meet the open requirement inside an arbitrary open set,
then meet the remaining dense set in the resulting nonempty open intersection.
**Formalization:** Only one open set in the pair is needed for this implication. -/
theorem dense_intersection_open {T X A B : V} (hT : IsTopologyOn T X)
    (hA : IsTopologicallyDense T X A) (hB : IsTopologicallyDense T X B) (hBo : B ∈ˢ T) :
    IsTopologicallyDense T X (inter A B) := by
  refine ⟨fun x hx => hA.1 x (mem_inter.mp hx).1, ?_⟩
  intro U hU hne
  obtain ⟨x, hxU, hxB⟩ := hB.2 U hU hne
  have hUB := hT.inter_mem hU hBo
  obtain ⟨y, hyUB, hyA⟩ := hA.2 (inter U B) hUB (ne_empty_of_mem (mem_inter.mpr ⟨hxU, hxB⟩))
  exact ⟨y, (mem_inter.mp hyUB).1, mem_inter.mpr ⟨hyA, (mem_inter.mp hyUB).2⟩⟩

/-- **Source:** Jech, Chapter 4, singleton complements in Exercise 4.14, p.45.
**Statement:** Removing one point from a dense endpoint-free order leaves
a topologically dense set.
**Proof:** Every nonempty open interval contains two distinct points,
so at least one differs from the removed point.
**Formalization:** The proof uses only the actual interval basis and density. -/
theorem order_singleton_complement_dense {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) (x : V) :
    IsTopologicallyDense (orderTopology r P) P (diff P (sing x)) := by
  classical
  refine ⟨sep_subset, ?_⟩
  intro U hU hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨I, hI, hyI, hIU⟩ := (intervals_basis_orderTopology hP hno).2.2 U hU y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hI
  obtain ⟨hyP, hay, hyb⟩ := mem_orderInterval.mp hyI
  by_cases hyx : y = x
  · obtain ⟨z, hzP, hyz, hzb⟩ := hP.between hyP hb hyb
    refine ⟨z, hIU z (mem_orderInterval.mpr ⟨hzP, hP.trans ha hyP hzP hay hyz, hzb⟩),
      mem_diff.mpr ⟨hzP, ?_⟩⟩
    intro hzx
    have hzy : z = y := (mem_sing.mp hzx).trans hyx.symm
    exact hP.irrefl hyP (hzy ▸ hyz)
  · exact ⟨y, hy, mem_diff.mpr ⟨hyP, fun h => hyx (mem_sing.mp h)⟩⟩

/-- **Source:** Jech, Chapter 4, Exercise 4.14, p.45.
**Statement:** The rational image in the real line is not a G delta subset.
**Proof:** Combine a proposed open intersection with complements of successive
points in a rational enumeration and apply Baire category.
**Formalization:** The rational subset is the actual principal-cut image,
and both sequences and their combined graph lie in the same universe. -/
theorem exercise_4_14 : ¬ IsGDelta (realTopology : V) realSet rationalRealImage := by
  rintro ⟨F, hF, hEq⟩
  obtain ⟨e, he⟩ := EquinumerousSets.symm (rationalRealImage_countable (V := V))
  have hED : IsFunctionOnto e omega rationalRealImage := ⟨he.1, he.2.2⟩
  have hDdense : IsTopologicallyDense (realTopology : V) realSet rationalRealImage :=
    orderDense_topologicallyDense real_dense real_noEndpoints rationalRealImage_dense
  have hFden : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense realTopology realSet (value F n) := by
    intro n hn
    apply topologicallyDense_mono hDdense ?_ (real_topology.open_subset (function_value_mem hF hn))
    intro x hx
    exact (mem_familyInter.mp (hEq ▸ hx)).2 (value F n)
      (value_mem_ran hF.1 (hF.2.1.symm ▸ hn))
  let C := fun n => diff realSet (sing (value e n))
  have hCopen : ∀ n, n ∈ˢ (omega : V) → C n ∈ˢ realTopology := by
    intro n hn
    exact (real_singleton_closed (rationalRealImage_dense.1 _ (function_value_mem he.1 hn))).2
  have hCdense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense realTopology realSet (C n) :=
    fun n _ => order_singleton_complement_dense real_dense real_noEndpoints (value e n)
  let H := fun n => inter (value F n) (C n)
  let G := graph omega H
  have hG : IsFunctionFrom G omega realTopology :=
    graph_isFunctionFrom (fun n hn => real_topology.inter_mem (function_value_mem hF hn) (hCopen n hn))
  have hGdense : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense realTopology realSet (value G n) := by
    intro n hn
    rw [show value G n = H n from value_graph_on omega H hn]
    exact dense_intersection_open real_topology (hFden n hn) (hCdense n hn) (hCopen n hn)
  have hbaire := real_baire_category hG hGdense
  obtain ⟨x, hxR, hxG⟩ := hbaire.2 realSet real_topology.whole_mem
    (nonempty_iff_ne_empty.mp real_inhabited)
  have hxH : ∀ n, n ∈ˢ (omega : V) → x ∈ˢ H n := by
    intro n hn
    exact (mem_familyInter.mp hxG).2 (H n)
      (mem_ran.mpr ⟨n, kpair_mem_graph.mpr ⟨hn, rfl⟩⟩)
  have hxD : x ∈ˢ (rationalRealImage : V) := by
    rw [hEq]
    refine mem_familyInter.mpr ⟨hxR, ?_⟩
    intro A hA
    obtain ⟨n, hnA⟩ := mem_ran.mp hA
    have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hnA⟩
    exact value_eq_of_pair hF.1 hnA ▸ (mem_inter.mp (hxH n hn)).1
  obtain ⟨n, hn, hnx⟩ := surjection_value_surjective hED hxD
  exact (mem_diff.mp (mem_inter.mp (hxH n hn)).2).2 (mem_sing.mpr hnx.symm)


/-- **Source:** Jech, Chapter 4, countable real subsets and the F sigma class,
pp.42,45. **Statement:** Every countable subset of the real carrier is F sigma.
**Proof:** Enumerate its points and take the sequence of their closed singletons.
**Formalization:** The singleton family is an internal omega-domain graph. -/
theorem countable_real_set_fSigma {D : V} (hc : CountableSet D) (hDR : D ⊆ˢ realSet) :
    IsFSigma realTopology realSet D := by
  obtain ⟨e, he⟩ := EquinumerousSets.symm hc
  let S := fun n => sing (value e n)
  let F := graph omega S
  have hF : IsFunctionFrom F omega (closedSets realTopology realSet) :=
    graph_isFunctionFrom (fun n hn => mem_closedSets.mpr
      (real_singleton_closed (hDR _ (function_value_mem he.1 hn))))
  refine ⟨F, hF, ?_⟩
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, hnx⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hx
    refine mem_sUnion.mpr ⟨S n, mem_ran.mpr ⟨n, kpair_mem_graph.mpr ⟨hn, rfl⟩⟩, ?_⟩
    exact mem_sing.mpr hnx.symm
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨n, hnA⟩ := mem_ran.mp hA
    obtain ⟨hn, heq⟩ := kpair_mem_graph.mp hnA
    have hxS : x ∈ˢ S n := heq ▸ hxA
    exact mem_sing.mp hxS ▸ function_value_mem he.1 hn

/-- **Source:** Jech, Chapter 4, rational points and Exercise 4.14, pp.42,45.
**Statement:** The rational image in the constructed real line is F sigma.
**Proof:** Its countability and carrier inclusion specialize the singleton-union theorem.
**Formalization:** The image consists of principal rational cuts. -/
theorem rationalRealImage_fSigma : IsFSigma (realTopology : V) realSet rationalRealImage :=
  countable_real_set_fSigma rationalRealImage_countable rationalRealImage_dense.1

/-- **Source:** Jech, Chapter 4, rational points and Exercise 4.14, pp.42,45.
**Statement:** The rational image is Borel although it is not G delta.
**Proof:** Its F sigma representation is Borel by the general sigma-algebra theorem.
**Formalization:** The negative G delta assertion is proved separately by Exercise 4.14. -/
theorem rationalRealImage_borel : IsBorel (realTopology : V) realSet rationalRealImage :=
  rationalRealImage_fSigma.borel real_topology

end Jech.Chapter04
