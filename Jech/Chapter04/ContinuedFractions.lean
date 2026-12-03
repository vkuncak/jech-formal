import Jech.Chapter04.ContinuedFractionIntervals
import Jech.Chapter04.BaireMetric
import Jech.Chapter04.TernaryGeometry
import Jech.Chapter04.ContinuumCardinals

/-!
# Infinite continued fractions as actual real limits

## Nested intervals determine the value

For each Baire point $f$, read its natural entry $f(i)$ as the
positive continued-fraction digit $f(i)+1$. Every finite prefix
determines the rational endpoint interval proved in the preceding
section. We now embed those endpoints into the constructed real
line and collect them in an actual omega-domain graph.

The intervals are nonempty, closed, and nested. Their left endpoints
have a supremum: concretely, the union of those lower rational cuts.
This specified real belongs to every interval. The quantitative
width bound shows that no other real can belong to all of them.
Thus the infinite expression has a uniquely determined value.

The finite fractions obtained by setting the remaining tail to zero
converge to that same value. Each such convergent is one endpoint of
its prefix interval, so its distance from the limit is bounded by
the interval width. This identifies the nested-interval construction
with the ordinary limit of finite continued fractions.

<details class="proof" markdown="1">
<summary>Existence, uniqueness, and convergence</summary>

Use Replacement to form the internal graph of endpoint pairs and
apply the proved nested closed interval theorem. The union of the
left endpoint cuts gives a canonical common point, with no choice
of an arbitrary point in an intersection.

Two points of one closed real interval are at distance at most its
length. If two common points differed, their positive distance would
contain a positive rational. A sufficiently long prefix interval has
length below that rational, contradicting the distance bound. The
same estimate, with an arbitrary positive target radius, proves
convergence of the actual omega sequence of finite convergents.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, positive digits in the continued-fraction correspondence, p.42.
**Definition:** Decode the natural values of an internal sequence into
the numerical input for the continuant recursion.
**Rationale:** The arithmetic recursion itself adds one to each decoded entry.
**Formalization:** This auxiliary assignment reads the actual graph at actual natural numerals. -/
noncomputable def continuedFractionDigits (f : V) (n : Nat) : Nat :=
  naturalValue (value f (vnat n))

/-- **Source:** Jech, Chapter 4, continued-fraction prefix intervals, p.42.
**Definition:** Embed the two ordered rational endpoints of a finite
prefix as a closed interval in the internal real line.
**Rationale:** The closed intervals support the canonical completeness construction.
**Formalization:** The interval is an actual Separation subset of the real carrier. -/
noncomputable def continuedFractionInterval (f : V) (n : Nat) : V :=
  closedOrderInterval RealLT realSet
    (realOfRat (continuedFractionLeft (continuedFractionMatrix (continuedFractionDigits f) n)))
    (realOfRat (continuedFractionRight (continuedFractionMatrix (continuedFractionDigits f) n)))

/-- **Source:** Jech, Chapter 4, internal sequence of continued-fraction approximations, p.42.
**Definition:** The endpoint graph assigns the actual pair of real
prefix endpoints to each internal natural length.
**Rationale:** This collects the arithmetic approximations in one internal function.
**Formalization:** Numeral decoding is used only on the exact omega domain. -/
noncomputable def continuedFractionEndpoints (f : V) : V :=
  graph omega (fun n =>
    kpair (realOfRat (continuedFractionLeft
      (continuedFractionMatrix (continuedFractionDigits f) (naturalValue n))))
      (realOfRat (continuedFractionRight
        (continuedFractionMatrix (continuedFractionDigits f) (naturalValue n)))))

/-- **Source:** Jech, Chapter 4, endpoint sequence for the continued-fraction limit, p.42.
**Statement:** The endpoint graph is a function from omega into the real square.
**Proof:** Both coordinates are principal rational real cuts.
**Formalization:** Proves exact domain and codomain before using nested completeness. -/
theorem continuedFractionEndpoints_function (f : V) :
    IsFunctionFrom (continuedFractionEndpoints f) omega (prod (realSet : V) realSet) :=
  graph_isFunctionFrom (fun _ _ => kpair_mem_prod.mpr ⟨realOfRat_mem _, realOfRat_mem _⟩)

/-- **Source:** Jech, Chapter 4, endpoint evaluation for continued fractions, p.42.
**Statement:** Evaluation at a natural numeral gives its specified real endpoint pair.
**Proof:** Evaluate the graph and decode the numeral.
**Formalization:** Connects the internal omega graph with the finite arithmetic recursion. -/
theorem continuedFractionEndpoints_value (f : V) (n : Nat) :
    value (continuedFractionEndpoints f) (vnat n) =
      kpair (realOfRat (continuedFractionLeft
        (continuedFractionMatrix (continuedFractionDigits f) n)))
        (realOfRat (continuedFractionRight
          (continuedFractionMatrix (continuedFractionDigits f) n))) := by
  rw [continuedFractionEndpoints, value_graph_on _ _ (vnat_mem_omega n), naturalValue_vnat]

private theorem cf_real_of_rat_le {p q : Rat} (h : p ≤ q) :
    OrderLE RealLT (realOfRat p : V) (realOfRat q) := by
  rcases Rat.le_iff_lt_or_eq.mp h with h | rfl
  · exact Or.inl ((realOfRat_lt_iff _ _).mpr h)
  · exact Or.inr rfl

/-- **Source:** Jech, Chapter 4, nesting of actual continued-fraction intervals, p.42.
**Statement:** Every successor prefix interval is contained in its predecessor.
**Proof:** Transfer the rational endpoint nesting and apply interval monotonicity.
**Formalization:** This is inclusion of actual closed subsets of the real carrier. -/
theorem continuedFractionInterval_nested (f : V) (n : Nat) :
    continuedFractionInterval f (n + 1) ⊆ˢ continuedFractionInterval f n := by
  have h := continuedFractionMatrix_nested (continuedFractionDigits f) n
  exact closedOrderInterval_mono real_dense.toIsStrictOrderOn
    (realOfRat_mem _) (realOfRat_mem _) (realOfRat_mem _) (realOfRat_mem _)
    (cf_real_of_rat_le h.1) (cf_real_of_rat_le h.2)

/-- **Source:** Jech, Chapter 4, value of an infinite continued fraction, p.42.
**Definition:** The continued-fraction value is the union of the left
endpoint cuts in the internal endpoint sequence.
**Rationale:** It is the canonical supremum of the increasing left endpoints.
**Formalization:** Union and Replacement specify an actual set, rather
than choosing an unspecified point from an interval intersection. -/
noncomputable def continuedFractionReal (f : V) : V :=
  sUnion (image (fun n => pairFirst (value (continuedFractionEndpoints f) n)) omega)

/-- **Source:** Jech, Chapter 4, existence of the continued-fraction limit, p.42.
**Statement:** The specified continued-fraction value is real and belongs
to every finite prefix interval.
**Proof:** Apply the canonical nested-real-interval supremum theorem to
the proved endpoint graph and nesting invariant.
**Formalization:** Holds for every totalized input graph; intended correspondence inputs are Baire points. -/
theorem continuedFractionReal_spec (f : V) :
    continuedFractionReal f ∈ˢ (realSet : V) ∧
      ∀ n : Nat, continuedFractionReal f ∈ˢ continuedFractionInterval f n := by
  have hord : ∀ n, n ∈ˢ (omega : V) →
      OrderLE RealLT (pairFirst (value (continuedFractionEndpoints f) n))
        (pairSecond (value (continuedFractionEndpoints f) n)) := by
    intro n hn
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    rw [continuedFractionEndpoints_value, pairFirst_kpair, pairSecond_kpair]
    exact Or.inl ((realOfRat_lt_iff _ _).mpr
      (continuedFractionMatrix_endpoints_lt (continuedFractionDigits f) n))
  have hstep : ∀ n, n ∈ˢ (omega : V) →
      closedOrderInterval RealLT realSet
        (pairFirst (value (continuedFractionEndpoints f) (vsucc n)))
        (pairSecond (value (continuedFractionEndpoints f) (vsucc n))) ⊆ˢ
      closedOrderInterval RealLT realSet
        (pairFirst (value (continuedFractionEndpoints f) n))
        (pairSecond (value (continuedFractionEndpoints f) n)) := by
    intro n hn
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    change closedOrderInterval RealLT realSet
      (pairFirst (value (continuedFractionEndpoints f) (vnat (n + 1))))
      (pairSecond (value (continuedFractionEndpoints f) (vnat (n + 1)))) ⊆ˢ _
    rw [continuedFractionEndpoints_value, continuedFractionEndpoints_value,
      pairFirst_kpair, pairSecond_kpair, pairFirst_kpair, pairSecond_kpair]
    exact continuedFractionInterval_nested f n
  have h := real_nested_interval_supremum (continuedFractionEndpoints_function f) hord hstep
  refine ⟨h.1.1.1, ?_⟩
  intro n
  have hn := h.2 (vnat n) (vnat_mem_omega n)
  rw [continuedFractionEndpoints_value, pairFirst_kpair, pairSecond_kpair] at hn
  exact hn

/-- **Source:** Jech, Chapter 4, distance bound for continued-fraction approximations, p.42.
**Statement:** Two points in one prefix interval are at distance at
most its rational endpoint width.
**Proof:** Apply the general closed-interval diameter bound and rational arithmetic preservation.
**Formalization:** The bound uses the same actual real distance as the completeness interface. -/
theorem continuedFractionInterval_distance_bound (f : V) (n : Nat) {x y : V}
    (hx : x ∈ˢ continuedFractionInterval f n)
    (hy : y ∈ˢ continuedFractionInterval f n) :
    realDistance x y ⊆ˢ realOfRat
      (continuedFractionRight (continuedFractionMatrix (continuedFractionDigits f) n) -
        continuedFractionLeft (continuedFractionMatrix (continuedFractionDigits f) n)) := by
  have h := closedRealInterval_distance_bound hx hy
  rw [realSub, realNeg_realOfRat, realAdd_realOfRat] at h
  simpa only [Rat.sub_eq_add_neg] using h

/-- **Source:** Jech, Chapter 4, uniqueness of the infinite continued-fraction value, p.42.
**Statement:** Any real lying in every prefix interval equals the constructed limit.
**Proof:** A positive distance between two common points would exceed
some positive rational, while a sufficiently long common interval has smaller width.
**Formalization:** Uniqueness follows from the proved quantitative width bound. -/
theorem continuedFractionReal_unique {f x : V} (hx : x ∈ˢ (realSet : V))
    (hall : ∀ n : Nat, x ∈ˢ continuedFractionInterval f n) :
    x = continuedFractionReal f := by
  classical
  apply Classical.byContradiction
  intro hne
  have hlim := continuedFractionReal_spec f
  have hpos := real_metric.distance_pos hx hlim.1 hne
  rw [metricDistance_realMetric hx hlim.1] at hpos
  obtain ⟨q, hq, hqd⟩ := real_positive_member (realDistance_mem hx hlim.1) hpos
  have hqdist : RealLT (realOfRat q) (realDistance x (continuedFractionReal f)) :=
    (rationalReal_lt_real_iff (rationalCode_mem q) (realDistance_mem hx hlim.1)).mpr hqd
  obtain ⟨N, hN⟩ := continuedFractionMatrix_width_small hq
  have hwidth := hN (continuedFractionDigits f) N (Nat.le_refl N)
  have hbound := continuedFractionInterval_distance_bound f N (hall N) (hlim.2 N)
  exact (RealLT.of_subset_of_lt hbound
    (((realOfRat_lt_iff _ _).mpr hwidth).trans hqdist)).2 rfl

/-- **Source:** Jech, Chapter 4, finite convergents of a continued fraction, p.42.
**Definition:** A finite convergent is the prefix tail map evaluated at zero and embedded as a real.
**Rationale:** The exact substitution law identifies it with the usual finite nested fraction.
**Formalization:** The empty approximation is zero and later values are actual rational real cuts. -/
noncomputable def continuedFractionConvergent (f : V) (n : Nat) : V :=
  realOfRat (continuedFractionAction (continuedFractionMatrix (continuedFractionDigits f) n) 0)

/-- **Source:** Jech, Chapter 4, finite convergent bounds, p.42.
**Statement:** Each finite convergent belongs to its own prefix interval.
**Proof:** Its tail-zero value is one of the interval's two endpoints.
**Formalization:** Endpoint orientation is handled by the rational minimum and maximum. -/
theorem continuedFractionConvergent_mem (f : V) (n : Nat) :
    continuedFractionConvergent f n ∈ˢ continuedFractionInterval f n := by
  refine mem_closedOrderInterval.mpr ⟨realOfRat_mem _, ?_, ?_⟩
  · apply cf_real_of_rat_le
    unfold continuedFractionLeft
    grind
  · apply cf_real_of_rat_le
    unfold continuedFractionRight
    grind

/-- **Source:** Jech, Chapter 4, sequence of finite continued fractions, p.42.
**Definition:** Collect the finite convergents as an internal omega sequence.
**Rationale:** Infinite continued fractions are limits of these finite expressions.
**Formalization:** Replacement constructs the graph on the actual natural ordinal. -/
noncomputable def continuedFractionConvergents (f : V) : V :=
  graph omega (fun n => continuedFractionConvergent f (naturalValue n))

/-- **Source:** Jech, Chapter 4, convergence of finite continued fractions, p.42.
**Statement:** The internal sequence of finite convergents converges
in the real metric to the constructed continued-fraction value.
**Proof:** Its distance from the limit is at most the prefix width,
which is eventually below any prescribed positive real radius.
**Formalization:** Proves the complete omega-sequence and real-radius convergence statement. -/
theorem continuedFractionConvergents_converges (f : V) :
    MetricConverges realMetric realSet (continuedFractionConvergents f) (continuedFractionReal f) := by
  refine ⟨graph_isFunctionFrom (fun _ _ => realOfRat_mem _),
    (continuedFractionReal_spec f).1, ?_⟩
  intro e he hep
  obtain ⟨q, hq, hqe⟩ := real_positive_member he hep
  have hqr : RealLT (realOfRat q) e :=
    (rationalReal_lt_real_iff (rationalCode_mem q) he).mpr hqe
  obtain ⟨N, hN⟩ := continuedFractionMatrix_width_small hq
  refine ⟨vnat (N + 1), vnat_mem_omega _, ?_⟩
  intro n hn hNn
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp hn
  have hNm : N ≤ m := Nat.le_of_lt
    (finiteOrdinal_mem_iff.mp (hNn (vnat N) (self_mem_vsucc (vnat N))))
  have hbound := continuedFractionInterval_distance_bound f m
    (continuedFractionConvergent_mem f m) ((continuedFractionReal_spec f).2 m)
  change RealLT (metricDistance realMetric (value (graph omega _) (vnat m)) _) e
  rw [value_graph_on _ _ (vnat_mem_omega m), naturalValue_vnat,
    metricDistance_realMetric (x := continuedFractionConvergent f m)
      (realOfRat_mem _) (continuedFractionReal_spec f).1]
  exact RealLT.of_subset_of_lt hbound
    (((realOfRat_lt_iff _ _).mpr (hN (continuedFractionDigits f) m hNm)).trans hqr)

/-!
## The limit is irrational and lies strictly between zero and one

Every infinite expansion lies strictly inside each of its finite
prefix intervals. Indeed, two more positive digits place a later
closed interval strictly inside the earlier interval, and the limit
belongs to that later interval. At the empty prefix, this proves
that the limit lies in $(0,1)$.

If the limit were rational with reduced denominator $v$, it would
lie strictly inside the prefix interval of length $v$. The proved
Farey-neighbor bound would then require its denominator to be at
least $v+2$, an impossibility. Thus every Baire point determines an
irrational real in the unit interval. This establishes the forward
map before any inverse or homeomorphism assertion is made.

<details class="proof" markdown="1">
<summary>Proof of strict interior membership and irrationality</summary>

Compose the strict endpoint comparisons after two additional digits
with the non-strict bounds on the common limit. The empty-prefix
endpoints are zero and one. For irrationality, replace a hypothetical
rational-image witness by its unique rational code and apply the
denominator lower bound to the strict rational endpoint comparisons.
The resulting natural inequality contradicts itself at length equal
to that rational's denominator.

</details>
-/

/-- **Source:** Jech, Chapter 4, exclusion of finite continued-fraction endpoints, p.42.
**Statement:** The infinite value is strictly inside every finite prefix interval.
**Proof:** Use its membership in the two-step-later interval and strict two-step nesting.
**Formalization:** Both strict comparisons concern the actual embedded rational real endpoints. -/
theorem continuedFractionReal_interior (f : V) (n : Nat) :
    RealLT (realOfRat (continuedFractionLeft
      (continuedFractionMatrix (continuedFractionDigits f) n))) (continuedFractionReal f) ∧
    RealLT (continuedFractionReal f) (realOfRat (continuedFractionRight
      (continuedFractionMatrix (continuedFractionDigits f) n))) := by
  have h := continuedFractionMatrix_strict_nested (continuedFractionDigits f) n
  have hx := mem_closedOrderInterval.mp ((continuedFractionReal_spec f).2 (n + 2))
  exact ⟨((realOfRat_lt_iff _ _).mpr h.1).of_lt_of_subset (real_orderLE_subset hx.2.1),
    RealLT.of_subset_of_lt (real_orderLE_subset hx.2.2) ((realOfRat_lt_iff _ _).mpr h.2)⟩

/-- **Source:** Jech, Chapter 4, range of positive continued fractions, p.42.
**Statement:** Every infinite continued-fraction value is strictly between zero and one.
**Proof:** Apply strict interior membership to the empty-prefix interval.
**Formalization:** Uses the constructed real zero and one. -/
theorem continuedFractionReal_between_zero_one (f : V) :
    RealLT realZero (continuedFractionReal f) ∧ RealLT (continuedFractionReal f) realOne := by
  have h := continuedFractionReal_interior f 0
  have h0 : continuedFractionLeft (continuedFractionMatrix (continuedFractionDigits f) 0) = 0 := by
    change continuedFractionLeft ⟨1, 0, 0, 1⟩ = 0
    simp [continuedFractionLeft, continuedFractionAction, Rat.min_def]
    grind
  have h1 : continuedFractionRight (continuedFractionMatrix (continuedFractionDigits f) 0) = 1 := by
    change continuedFractionRight ⟨1, 0, 0, 1⟩ = 1
    simp [continuedFractionRight, continuedFractionAction, Rat.max_def]
    grind
  rw [h0, h1] at h
  exact h

/-- **Source:** Jech, Chapter 4, irrationality of an infinite positive continued fraction, p.42.
**Statement:** Every constructed infinite value belongs to the irrational real carrier.
**Proof:** Its strict membership in every prefix interval forces an
unbounded reduced denominator for any alleged rational value.
**Formalization:** Irrationality means exclusion from the actual embedded rational image. -/
theorem continuedFractionReal_irrational (f : V) :
    continuedFractionReal f ∈ˢ (irrationalSet : V) := by
  refine mem_diff.mpr ⟨(continuedFractionReal_spec f).1, ?_⟩
  intro hr
  obtain ⟨q, hq, he⟩ := mem_image.mp hr
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp hq
  change continuedFractionReal f = realOfRat q at he
  have h := continuedFractionReal_interior f q.den
  rw [he] at h
  have hden := continuedFractionMatrix_rational_denominator
    (continuedFractionDigits f) q.den q
    ((realOfRat_lt_iff _ _).mp h.1) ((realOfRat_lt_iff _ _).mp h.2)
  omega

/-- **Source:** Jech, Chapter 4, target of the continued-fraction correspondence, p.42.
**Definition:** The irrational unit interval consists of irrational
real points strictly between zero and one.
**Rationale:** This is the first target carrier named by the source correspondence.
**Formalization:** Intersection produces an actual internal subset of the real line. -/
noncomputable def irrationalUnitInterval : V :=
  inter irrationalSet (orderInterval RealLT realSet realZero realOne)

/-- **Source:** Jech, Chapter 4, forward continued-fraction range, p.42.
**Statement:** The constructed value lies in the irrational unit interval.
**Proof:** Combine irrationality, real membership, and the strict zero-one bounds.
**Formalization:** Gives exact target membership for the graph construction. -/
theorem continuedFractionReal_mem_unit (f : V) :
    continuedFractionReal f ∈ˢ (irrationalUnitInterval : V) :=
  mem_inter.mpr ⟨continuedFractionReal_irrational f,
    mem_orderInterval.mpr ⟨(continuedFractionReal_spec f).1,
      (continuedFractionReal_between_zero_one f).1, (continuedFractionReal_between_zero_one f).2⟩⟩

/-- **Source:** Jech, Chapter 4, actual continued-fraction map, p.42.
**Definition:** The continued-fraction graph assigns its canonical
irrational limit to each Baire point.
**Rationale:** This is the forward map whose inverse and topology are analyzed next.
**Formalization:** Replacement on the actual Baire carrier yields a set-coded function. -/
noncomputable def continuedFractionMap : V := graph baireSpace continuedFractionReal

/-- **Source:** Jech, Chapter 4, continued-fraction function between internal carriers, p.42.
**Statement:** The continued-fraction graph is a function from Baire
space to the irrational unit interval.
**Proof:** Every constructed value has the proved target membership.
**Formalization:** Establishes exact domain and range containment independently of later bijectivity. -/
theorem continuedFractionMap_function :
    IsFunctionFrom (continuedFractionMap : V) baireSpace irrationalUnitInterval :=
  graph_isFunctionFrom (fun _ _ => continuedFractionReal_mem_unit _)

end Jech.Chapter04
