import Jech.Chapter02.BoundedGraphs
import Jech.Chapter04.RealOrdinalSignedProducts
import Jech.Chapter04.OrderTopology

/-!
# The metric on ordinal rational real cuts

Distance is the absolute value of a cut difference. The triangle
inequality comes from the additive laws and inclusion of cuts.
Bounded Separation gives the actual distance graph on the carrier
square. The strict bound on a distance is the conjunction of the
two translated endpoint inequalities, so a ball with real center
and radius is an open order interval.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

local notation "R" => (realOrdinalSet : V)
local notation "zR" => (realOrdinalZero : V)

/-- **Source:** Jech, Chapter 4, comparison of lower cuts, pp. 37–40.
**Statement:** A strict inclusion followed by inclusion is strict.
**Proof:** Composing inclusions gives a bound, and equality of the endpoints
would force equality in the strict comparison.
**Formalization:** The comparison uses actual cuts. -/
theorem CutLT.of_lt_of_subset {a b c : V} (hab : CutLT a b) (hbc : b ⊆ˢ c) : CutLT a c := by
  refine ⟨Subset.trans hab.1 hbc, fun h => ?_⟩
  exact hab.2 (Subset.antisymm hab.1 (h.symm ▸ hbc))

/-- **Source:** Jech, Chapter 4, comparison of lower cuts, pp. 37–40.
**Statement:** An inclusion followed by a strict inclusion is strict.
**Proof:** Composing inclusions gives a bound, and equality of the endpoints
would force equality in the strict comparison.
**Formalization:** The comparison uses actual cuts. -/
theorem CutLT.of_subset_of_lt {a b c : V} (hab : a ⊆ˢ b) (hbc : CutLT b c) : CutLT a c := by
  refine ⟨Subset.trans hab hbc.1, fun h => ?_⟩
  exact hbc.2 (Subset.antisymm hbc.1 (h ▸ hab))

/-- **Source:** Jech, Chapter 4, comparison of lower cuts, pp. 37–40.
**Statement:** Strict inclusion of cuts is transitive.
**Proof:** Compose the first strict inclusion with the second inclusion.
**Formalization:** This law applies directly to the sets. -/
theorem CutLT.trans {a b c : V} (hab : CutLT a b) (hbc : CutLT b c) : CutLT a c :=
  hab.of_lt_of_subset hbc.1

/-- **Source:** Jech, Chapter 4, linear comparison of the constructed reals, pp. 37–40.
**Statement:** Two ordinal rational cuts are comparable by inclusion.
**Proof:** Apply the general comparison of lower cuts in the ordinal rational linear order.
**Formalization:** Neither cut needs an external index or a rational endpoint. -/
theorem realOrdinal_subset_total {a b : V} (ha : a ∈ˢ R) (hb : b ∈ˢ R) : a ⊆ˢ b ∨ b ⊆ˢ a :=
  (mem_dedekindCuts.mp ha).subset_total rationalOrdinalLT_linearOrder (mem_dedekindCuts.mp hb)

/-- **Source:** Jech, Chapter 4, real absolute value, p. 40.
**Definition:** Take the cut itself when it contains the zero cut and take its opposite otherwise.
**Rationale:** The resulting magnitude is the larger of the two signs.
**Formalization:** The sign test is inclusion of the ordinal zero cut. -/
noncomputable def realOrdinalAbs (x : V) : V := by
  classical
  exact if zR ⊆ˢ x then x else realOrdinalNeg x

/-- **Source:** Jech, Chapter 4, real absolute value, p. 40.
**Statement:** The absolute value of a real cut is a real cut.
**Proof:** The real carrier contains the cut and its opposite.
**Formalization:** Both branches use ordinal rational cuts. -/
theorem realOrdinalAbs_mem {x : V} (hx : x ∈ˢ R) : realOrdinalAbs x ∈ˢ R := by
  unfold realOrdinalAbs
  split
  · exact hx
  · exact realOrdinalNeg_mem hx

/-- **Source:** Jech, Chapter 4, real absolute value, p. 40.
**Statement:** A nonnegative cut equals its magnitude.
**Proof:** The inclusion of zero chooses the first branch.
**Formalization:** Nonnegativity is an inclusion of sets. -/
theorem realOrdinalAbs_of_nonneg {x : V} (hx : zR ⊆ˢ x) : realOrdinalAbs x = x := by
  unfold realOrdinalAbs
  rw [ite_eq_left hx]

/-- **Source:** Jech, Chapter 4, real absolute value, p. 40.
**Statement:** The absolute value of a nonpositive cut is its opposite.
**Proof:** The negative branch gives the opposite. At the common boundary, negation fixes zero.
**Formalization:** The argument uses mutual cut inclusion at zero. -/
theorem realOrdinalAbs_of_nonpos {x : V} (hx : x ⊆ˢ zR) : realOrdinalAbs x = realOrdinalNeg x := by
  classical
  by_cases h : zR ⊆ˢ x
  · rw [realOrdinalAbs_of_nonneg h, Subset.antisymm hx h, realOrdinalNeg_zero]
  · unfold realOrdinalAbs
    rw [ite_eq_right h]

/-- **Source:** Jech, Chapter 4, nonnegativity of absolute value, p. 40.
**Statement:** Every real magnitude contains the zero cut.
**Proof:** A nonnegative point stays fixed, and order reversal gives nonnegativity
when the opposite is selected.
**Formalization:** Negation and comparison are the native ordinal cut operations. -/
theorem realOrdinalAbs_nonneg {x : V} (hx : x ∈ˢ R) : zR ⊆ˢ realOrdinalAbs x := by
  rcases realOrdinal_subset_total realOrdinalZero_mem hx with h | h
  · rw [realOrdinalAbs_of_nonneg h]
    exact h
  · rw [realOrdinalAbs_of_nonpos h]
    exact (realOrdinalNeg_nonneg_iff hx).mpr h

/-- **Source:** Jech, Chapter 4, the two signs of a magnitude, p. 40.
**Statement:** A real cut is contained in its magnitude.
**Proof:** In the nonnegative case it is the chosen cut. Otherwise use the upper
bound by zero and the nonnegativity of the magnitude.
**Formalization:** The comparison is inclusion of actual sets. -/
theorem realOrdinal_le_abs {x : V} (hx : x ∈ˢ R) : x ⊆ˢ realOrdinalAbs x := by
  rcases realOrdinal_subset_total realOrdinalZero_mem hx with hp | hn
  · rw [realOrdinalAbs_of_nonneg hp]
    exact Subset.refl _
  · exact Subset.trans hn (realOrdinalAbs_nonneg hx)

/-- **Source:** Jech, Chapter 4, the two signs of a magnitude, p. 40.
**Statement:** The opposite cut is contained in the magnitude.
**Proof:** The nonpositive case gives equality. Otherwise the opposite is
contained in zero and hence in the original cut.
**Formalization:** The comparison is inclusion of actual sets. -/
theorem realOrdinal_neg_le_abs {x : V} (hx : x ∈ˢ R) : realOrdinalNeg x ⊆ˢ realOrdinalAbs x := by
  rcases realOrdinal_subset_total realOrdinalZero_mem hx with hp | hn
  · rw [realOrdinalAbs_of_nonneg hp]
    have h := realOrdinalNeg_mono hp
    rw [realOrdinalNeg_zero] at h
    exact Subset.trans h hp
  · rw [realOrdinalAbs_of_nonpos hn]
    exact Subset.refl _

/-- **Source:** Jech, Chapter 4, upper bounds for magnitude, p. 40.
**Statement:** A set contains the magnitude exactly when it contains both signs.
**Proof:** Each sign is contained in the magnitude, and the magnitude selects a sign.
**Formalization:** The bound is a set and requires no extra carrier hypothesis. -/
theorem realOrdinalAbs_le_iff {x y : V} (hx : x ∈ˢ R) :
    realOrdinalAbs x ⊆ˢ y ↔ x ⊆ˢ y ∧ realOrdinalNeg x ⊆ˢ y := by
  constructor
  · intro h
    exact ⟨Subset.trans (realOrdinal_le_abs hx) h, Subset.trans (realOrdinal_neg_le_abs hx) h⟩
  · intro h
    unfold realOrdinalAbs
    split
    · exact h.1
    · exact h.2

/-- **Source:** Jech, Chapter 4, strict bounds for magnitude, p. 40.
**Statement:** A cut properly contains the magnitude exactly when it properly contains both signs.
**Proof:** Strict containment of the magnitude implies both strict bounds,
and the defining branch gives the converse.
**Formalization:** The comparison is the proper inclusion used for open balls. -/
theorem realOrdinalAbs_lt_iff {x y : V} (hx : x ∈ˢ R) :
    CutLT (realOrdinalAbs x) y ↔ CutLT x y ∧ CutLT (realOrdinalNeg x) y := by
  constructor
  · intro h
    exact ⟨h.of_subset_of_lt (realOrdinal_le_abs hx), h.of_subset_of_lt (realOrdinal_neg_le_abs hx)⟩
  · intro h
    unfold realOrdinalAbs
    split
    · exact h.1
    · exact h.2

/-- **Source:** Jech, Chapter 4, sign invariance of magnitude, p. 40.
**Statement:** Opposite cuts have equal magnitudes.
**Proof:** Each magnitude contains both signs of the other by double negation.
**Formalization:** Equality follows by extensionality of the actual cuts. -/
theorem realOrdinalAbs_neg {x : V} (hx : x ∈ˢ R) : realOrdinalAbs (realOrdinalNeg x) = realOrdinalAbs x := by
  apply Subset.antisymm
  · apply (realOrdinalAbs_le_iff (realOrdinalNeg_mem hx)).mpr
    exact ⟨realOrdinal_neg_le_abs hx, (realOrdinalNeg_neg hx).symm ▸ realOrdinal_le_abs hx⟩
  · apply (realOrdinalAbs_le_iff hx).mpr
    have h := realOrdinal_neg_le_abs (realOrdinalNeg_mem hx)
    rw [realOrdinalNeg_neg hx] at h
    exact ⟨h, realOrdinal_le_abs (realOrdinalNeg_mem hx)⟩

/-- **Source:** Jech, Chapter 4, zero magnitude, p. 40.
**Statement:** The absolute value of zero is zero.
**Proof:** Zero is nonnegative by reflexive inclusion.
**Formalization:** The zero is the principal ordinal rational zero cut. -/
theorem realOrdinalAbs_zero : realOrdinalAbs zR = zR := realOrdinalAbs_of_nonneg (Subset.refl _)

/-- **Source:** Jech, Chapter 4, zero magnitude, p. 40.
**Statement:** A real cut has zero magnitude exactly when it equals zero.
**Proof:** Both signs lie below zero when the magnitude vanishes, and reversing
one comparison supplies the reverse inclusion.
**Formalization:** The equalities are equalities of the original real sets. -/
theorem realOrdinalAbs_eq_zero_iff {x : V} (hx : x ∈ˢ R) : realOrdinalAbs x = zR ↔ x = zR := by
  constructor
  · intro h
    have hbound : realOrdinalAbs x ⊆ˢ zR := by rw [h]; exact Subset.refl _
    have hb := (realOrdinalAbs_le_iff hx).mp hbound
    have hp := realOrdinalNeg_mono hb.2
    rw [realOrdinalNeg_zero, realOrdinalNeg_neg hx] at hp
    exact Subset.antisymm hb.1 hp
  · rintro rfl
    exact realOrdinalAbs_zero

/-- **Source:** Jech, Chapter 4, addition of bounds, p. 40.
**Statement:** Inclusion is preserved when both summands are enlarged.
**Proof:** Enlarge the first summand, then commute the terms to enlarge the second.
**Formalization:** All additions are native cut sums. -/
theorem realOrdinalAdd_mono {a b c d : V} (hab : a ⊆ˢ b) (hcd : c ⊆ˢ d) :
    realOrdinalAdd a c ⊆ˢ realOrdinalAdd b d := by
  apply Subset.trans (realOrdinalAdd_mono_right (z := c) hab)
  rw [realOrdinalAdd_comm b c, realOrdinalAdd_comm b d]
  exact realOrdinalAdd_mono_right hcd

/-- **Source:** Jech, Chapter 4, triangle inequality for absolute value, p. 40.
**Statement:** The absolute value of a sum is contained in the sum of the magnitudes.
**Proof:** Both the sum and its opposite lie below the sum of the magnitudes.
**Formalization:** The proof uses the additive laws and inclusion of ordinal rational cuts. -/
theorem realOrdinalAbs_triangle {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) :
    realOrdinalAbs (realOrdinalAdd x y) ⊆ˢ realOrdinalAdd (realOrdinalAbs x) (realOrdinalAbs y) := by
  apply (realOrdinalAbs_le_iff (realOrdinalAdd_mem hx hy)).mpr
  refine ⟨realOrdinalAdd_mono (realOrdinal_le_abs hx) (realOrdinal_le_abs hy), ?_⟩
  rw [realOrdinalNeg_add hx hy]
  exact realOrdinalAdd_mono (realOrdinal_neg_le_abs hx) (realOrdinal_neg_le_abs hy)

/-- **Source:** Jech, Chapter 4, real subtraction in metric estimates, p. 40.
**Statement:** The difference of two real cuts is a real cut.
**Proof:** Both negation and addition preserve the cut carrier.
**Formalization:** This types the real displacement in the distance formula. -/
theorem realOrdinalSub_mem {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) : realOrdinalSub x y ∈ˢ R :=
  realOrdinalAdd_mem hx (realOrdinalNeg_mem hy)

/-- **Source:** Jech, Chapter 4, zero displacement, p. 40.
**Statement:** Displacement is zero exactly when the endpoints are equal.
**Proof:** Adding the subtrahend back recovers the first input.
**Formalization:** The converse is additive inverse cancellation on the cut carrier. -/
theorem realOrdinalSub_eq_zero_iff {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) :
    realOrdinalSub x y = zR ↔ x = y := by
  constructor
  · intro he
    have h := realOrdinalSub_add_cancel hx hy
    rw [he, realOrdinalZero_add hy] at h
    exact h.symm
  · rintro rfl
    exact realOrdinalAdd_neg_cancel hx

/-- **Source:** Jech, Chapter 4, displacements in the metric triangle law, p. 40.
**Statement:** Two successive displacements add to the direct displacement.
**Proof:** Reassociate and cancel the intermediate point with its opposite.
**Formalization:** This is an equality of ordinal rational cuts. -/
theorem realOrdinalSub_chain (x : V) {y z : V} (hy : y ∈ˢ R) (hz : z ∈ˢ R) :
    realOrdinalAdd (realOrdinalSub x y) (realOrdinalSub y z) = realOrdinalSub x z := by
  unfold realOrdinalSub
  rw [realOrdinalAdd_assoc, ← realOrdinalAdd_assoc (realOrdinalNeg y) y (realOrdinalNeg z),
    realOrdinalNeg_add_cancel hy, realOrdinalZero_add (realOrdinalNeg_mem hz)]

/-- **Source:** Jech, Chapter 4, usual metric on the real line, p. 40.
**Definition:** Real distance is the magnitude of displacement.
**Rationale:** The two signs of the displacement have the same absolute value.
**Formalization:** The displacement uses ordinal rational cut subtraction. -/
noncomputable def realOrdinalDistance (x y : V) : V := realOrdinalAbs (realOrdinalSub x y)

/-- **Source:** Jech, Chapter 4, the codomain of the usual real distance, p. 40.
**Statement:** The distance between two real cuts is a real cut.
**Proof:** Use closure of displacement and magnitude.
**Formalization:** The result belongs to the actual ordinal rational real carrier. -/
theorem realOrdinalDistance_mem {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) : realOrdinalDistance x y ∈ˢ R :=
  realOrdinalAbs_mem (realOrdinalSub_mem hx hy)

/-- **Source:** Jech, Chapter 4, metric symmetry, p. 40.
**Statement:** Interchanging two real endpoints preserves distance.
**Proof:** Reversal negates the displacement, preserving its absolute value.
**Formalization:** The comparison identifies the actual distances as sets. -/
theorem realOrdinalDistance_symmetry {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) :
    realOrdinalDistance x y = realOrdinalDistance y x := by
  unfold realOrdinalDistance
  rw [← realOrdinalNeg_sub hx hy, realOrdinalAbs_neg (realOrdinalSub_mem hx hy)]

/-- **Source:** Jech, Chapter 4, triangle inequality for the usual metric, p. 40.
**Statement:** Distance between two points is contained in the sum of the distances through a third.
**Proof:** Combine the triangle bound for magnitudes with telescoping of displacements.
**Formalization:** Containment is the non-strict ordinal cut order. -/
theorem realOrdinalDistance_triangle {x y z : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (hz : z ∈ˢ R) :
    realOrdinalDistance x z ⊆ˢ realOrdinalAdd (realOrdinalDistance x y) (realOrdinalDistance y z) := by
  unfold realOrdinalDistance
  rw [← realOrdinalSub_chain x hy hz]
  exact realOrdinalAbs_triangle (realOrdinalSub_mem hx hy) (realOrdinalSub_mem hy hz)

/-- **Source:** Jech, Chapter 4, internal distance graphs, pp. 40–44.
**Definition:** Evaluate a distance graph at the pair of points.
**Rationale:** A metric graph has the square of its point carrier as domain.
**Formalization:** The value is an actual internal cut when the graph is a metric. -/
noncomputable def ordinalMetricDistance (d x y : V) : V := value d (kpair x y)

/-- **Source:** Jech, Chapter 4, metric-space prerequisites, pp. 40–44.
**Definition:** A metric with values in ordinal rational real cuts is an exact function
on the carrier square with the distance laws.
**Rationale:** Nonnegativity, separation, symmetry and the triangle bound specify a metric.
**Formalization:** The arithmetic of distances uses the ordinal rational cut operations. -/
structure IsRealOrdinalMetricOn (d X : V) : Prop where
  function : IsFunctionFrom d (prod X X) realOrdinalSet
  nonnegative : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → zR ⊆ˢ ordinalMetricDistance d x y
  zero_iff : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → (ordinalMetricDistance d x y = zR ↔ x = y)
  symmetry : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → ordinalMetricDistance d x y = ordinalMetricDistance d y x
  triangle : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → ∀ z, z ∈ˢ X →
    ordinalMetricDistance d x z ⊆ˢ realOrdinalAdd (ordinalMetricDistance d x y) (ordinalMetricDistance d y z)

/-- **Source:** Jech, Chapter 4, internal real metric, p. 40.
**Definition:** The distance graph on the real cut carrier.
**Rationale:** Both inputs lie in the carrier, and the distance lies there too.
**Formalization:** Bounded Separation forms the graph inside the product of
the carrier square with the carrier. -/
noncomputable def realOrdinalMetric : V :=
  boundedGraph (prod R R) R (fun p => realOrdinalDistance (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, real metric graph evaluation, p. 40.
**Statement:** Evaluation of the bounded real metric graph gives the ordinal rational cut distance.
**Proof:** Decode the pair and apply the bounded graph evaluation law.
**Formalization:** Both points are in the exact domain of the distance graph. -/
theorem realOrdinalDistance_eval {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) :
    ordinalMetricDistance realOrdinalMetric x y = realOrdinalDistance x y := by
  unfold ordinalMetricDistance realOrdinalMetric
  have hxy : kpair x y ∈ˢ prod R R := kpair_mem_prod.mpr ⟨hx, hy⟩
  have h : realOrdinalDistance (pairFirst (kpair x y)) (pairSecond (kpair x y)) ∈ˢ R := by
    simpa only [pairFirst_kpair, pairSecond_kpair] using realOrdinalDistance_mem hx hy
  simpa only [pairFirst_kpair, pairSecond_kpair] using
    (value_boundedGraph (F := fun p => realOrdinalDistance (pairFirst p) (pairSecond p)) hxy h)

/-- **Source:** Jech, Chapter 4, usual real metric, p. 40.
**Statement:** The graph of absolute cut displacement is a metric on the ordinal rational real carrier.
**Proof:** Closure gives a bounded graph, and the displacement and absolute-value laws
give each metric axiom.
**Formalization:** The proof constructs and checks the graph on the native real carrier. -/
theorem realOrdinal_metric : IsRealOrdinalMetricOn (realOrdinalMetric : V) R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply boundedGraph_isFunctionFrom
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact realOrdinalDistance_mem hx hy
  · intro x hx y hy
    rw [realOrdinalDistance_eval hx hy]
    exact realOrdinalAbs_nonneg (realOrdinalSub_mem hx hy)
  · intro x hx y hy
    rw [realOrdinalDistance_eval hx hy]
    exact (realOrdinalAbs_eq_zero_iff (realOrdinalSub_mem hx hy)).trans (realOrdinalSub_eq_zero_iff hx hy)
  · intro x hx y hy
    rw [realOrdinalDistance_eval hx hy, realOrdinalDistance_eval hy hx]
    exact realOrdinalDistance_symmetry hx hy
  · intro x hx y hy z hz
    rw [realOrdinalDistance_eval hx hz, realOrdinalDistance_eval hx hy, realOrdinalDistance_eval hy hz]
    exact realOrdinalDistance_triangle hx hy hz

/-- **Source:** Jech, Chapter 4, translation of strict cut comparisons, p. 40.
**Statement:** Adding a common real cut preserves and reflects strict comparison.
**Proof:** Translate containment in both directions and cancel to rule out equality.
**Formalization:** Both translation and cancellation use the ordinal rational cut operations. -/
theorem realOrdinalAdd_lt_add_right_iff {x y z : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (hz : z ∈ˢ R) :
    CutLT (realOrdinalAdd x z) (realOrdinalAdd y z) ↔ CutLT x y := by
  have h := realOrdinalAdd_subset_iff hx hy hz
  exact ⟨fun hxy => ⟨h.mp hxy.1, fun he => hxy.2 (congrArg (fun a => realOrdinalAdd a z) he)⟩,
    fun hxy => ⟨h.mpr hxy.1, fun he => hxy.2 (realOrdinalAdd_right_cancel hx hy hz he)⟩⟩

/-- **Source:** Jech, Chapter 4, translating distance bounds, p. 40.
**Statement:** A strict upper bound on a displacement translates to a bound on its first point.
**Proof:** Add the second point to both sides and cancel its negative.
**Formalization:** The compared quantities are actual lower cuts. -/
theorem realOrdinalSub_lt_iff_add {x y z : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (hz : z ∈ˢ R) :
    CutLT (realOrdinalSub x y) z ↔ CutLT x (realOrdinalAdd z y) := by
  have h := realOrdinalAdd_lt_add_right_iff (realOrdinalSub_mem hx hy) hz hy
  rw [realOrdinalSub_add_cancel hx hy] at h
  exact h.symm

/-- **Source:** Jech, Chapter 4, exact metric bounds on the real line, p. 40.
**Statement:** A point is at distance below a real radius exactly when it lies
between the translated endpoints.
**Proof:** Bound both signs of the displacement and translate those bounds.
**Formalization:** The statement uses proper inclusion of actual ordinal rational cuts. -/
theorem realOrdinalDistance_lt_iff {x y e : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) (he : e ∈ˢ R) :
    CutLT (realOrdinalDistance x y) e ↔ CutLT (realOrdinalSub x e) y ∧ CutLT y (realOrdinalAdd x e) := by
  unfold realOrdinalDistance
  rw [realOrdinalAbs_lt_iff (realOrdinalSub_mem hx hy), realOrdinalNeg_sub hx hy,
    realOrdinalSub_lt_iff_add hx hy he, realOrdinalSub_lt_iff_add hy hx he,
    realOrdinalSub_lt_iff_add hx he hy, realOrdinalAdd_comm y e, realOrdinalAdd_comm x e]

/-- **Source:** Jech, Chapter 4, open balls in the real line, p. 40.
**Definition:** The ordinal rational metric ball of a center and radius.
**Rationale:** It contains the real points whose distances are strictly below the radius.
**Formalization:** Separation is bounded by the ordinal rational real carrier. -/
noncomputable def realOrdinalMetricBall (x e : V) : V :=
  sep R (fun y => CutLT (ordinalMetricDistance realOrdinalMetric x y) e)

/-- **Source:** Jech, Chapter 4, metric balls as intervals, p. 40.
**Statement:** The ordinal rational real metric ball is the open interval between
the two translated endpoints.
**Proof:** Invoke the exact distance criterion at each carrier member.
**Formalization:** Both sides are actual subsets of the real carrier. -/
theorem realOrdinalMetricBall_eq_interval {x e : V} (hx : x ∈ˢ R) (he : e ∈ˢ R) :
    realOrdinalMetricBall x e = orderInterval CutLT R (realOrdinalSub x e) (realOrdinalAdd x e) := by
  apply ext
  intro y
  rw [realOrdinalMetricBall, mem_sep, mem_orderInterval]
  refine and_congr_right fun hy => ?_
  rw [realOrdinalDistance_eval hx hy, realOrdinalDistance_lt_iff hx hy he]

/-- **Source:** Jech, Chapter 4, positive metric balls, p. 40.
**Statement:** A ball of positive radius around a real point contains its center.
**Proof:** The diagonal value of the metric graph is zero.
**Formalization:** The center belongs to the ordinal rational real carrier. -/
theorem realOrdinalMetricBall_center {x e : V} (hx : x ∈ˢ R) (he : CutLT zR e) : x ∈ˢ realOrdinalMetricBall x e := by
  apply mem_sep.mpr
  exact ⟨hx, ((realOrdinal_metric.zero_iff x hx x hx).mpr rfl).symm ▸ he⟩

/-- **Source:** Jech, Chapter 4, comparison of metric balls, p. 40.
**Statement:** Increasing a real radius enlarges the ball with the same center.
**Proof:** Follow the strict distance bound by the inclusion between radii.
**Formalization:** Inclusion concerns the actual bounded balls. -/
theorem realOrdinalMetricBall_mono {x e r : V} (h : e ⊆ˢ r) : realOrdinalMetricBall x e ⊆ˢ realOrdinalMetricBall x r := by
  intro y hy
  have hh := mem_sep.mp hy
  exact mem_sep.mpr ⟨hh.1, hh.2.of_lt_of_subset h⟩

/-- **Source:** Jech, Chapter 4, the topology of the usual real metric, p. 40.
**Definition:** The local-ball topology of the ordinal rational real metric.
**Rationale:** A neighborhood contains a positive-radius ball at each of its points.
**Formalization:** Separation restricts the collection to subsets of the actual real carrier. -/
noncomputable def realOrdinalMetricTopology : V :=
  sep (power R) (fun U => ∀ x, x ∈ˢ U → ∃ e, e ∈ˢ R ∧ CutLT zR e ∧ realOrdinalMetricBall x e ⊆ˢ U)

/-- **Source:** Jech, Chapter 4, local description of metric-open sets, p. 40.
**Statement:** Metric openness consists of the carrier bound and the local ball property.
**Proof:** Expand the Separation and power-set predicates.
**Formalization:** The radii are members of the ordinal rational real carrier. -/
theorem mem_realOrdinalMetricTopology {U : V} : U ∈ˢ (realOrdinalMetricTopology : V) ↔
    U ⊆ˢ R ∧ ∀ x, x ∈ˢ U → ∃ e, e ∈ˢ R ∧ CutLT zR e ∧ realOrdinalMetricBall x e ⊆ˢ U := by
  rw [realOrdinalMetricTopology, mem_sep, mem_power]
  rfl

private theorem sub_pos_iff {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) : CutLT zR (realOrdinalSub x y) ↔ CutLT y x := by
  have h := realOrdinalAdd_lt_add_right_iff realOrdinalZero_mem (realOrdinalSub_mem hx hy) hy
  rw [realOrdinalZero_add hy, realOrdinalSub_add_cancel hx hy] at h
  exact h.symm

private theorem sub_sub_cancel {x y : V} (hx : x ∈ˢ R) (hy : y ∈ˢ R) : realOrdinalSub x (realOrdinalSub x y) = y := by
  change realOrdinalAdd x (realOrdinalNeg (realOrdinalSub x y)) = y
  rw [realOrdinalNeg_sub hx hy, realOrdinalAdd_comm, realOrdinalSub_add_cancel hy hx]

/-- **Source:** Jech, Chapter 4, the usual topology of the real line, p. 40.
**Statement:** The ordinal rational real metric induces the cut order topology.
**Proof:** Positive balls are order intervals. In the other direction, an interval
neighborhood contains the ball whose radius is the smaller endpoint gap.
**Formalization:** This is equality of two internal families of subsets. -/
theorem realOrdinalMetricTopology_eq_orderTopology :
    (realOrdinalMetricTopology : V) = orderTopology CutLT R := by
  have hd := dedekindCuts_dense (rationalOrdinalDenseOrder (V := V)) rationalOrdinalNoEndpoints
  have hn := dedekindCuts_noEndpoints (rationalOrdinalDenseOrder (V := V)) rationalOrdinalNoEndpoints
  have ht := orderTopology_isTopology hd hn
  have hBasis := intervals_basis_orderTopology hd hn
  apply Subset.antisymm
  · intro U hU
    obtain ⟨hUR, hlocal⟩ := mem_realOrdinalMetricTopology.mp hU
    apply ht.open_of_local
    intro x hx
    have hxR := hUR x hx
    obtain ⟨e, he, hp, hsub⟩ := hlocal x hx
    refine ⟨realOrdinalMetricBall x e, ?_, realOrdinalMetricBall_center hxR hp, hsub⟩
    rw [realOrdinalMetricBall_eq_interval hxR he]
    exact hBasis.1 _ (mem_intervalBasis.mpr ⟨_, realOrdinalSub_mem hxR he,
      _, realOrdinalAdd_mem hxR he, rfl⟩)
  · intro U hU
    apply mem_realOrdinalMetricTopology.mpr
    refine ⟨ht.open_subset hU, ?_⟩
    intro x hx
    have hxR := ht.open_subset hU x hx
    obtain ⟨W, hW, hxW, hWU⟩ := hBasis.2.2 U hU x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hW
    obtain ⟨_, hax, hxb⟩ := mem_orderInterval.mp hxW
    let l := realOrdinalSub x a
    let r := realOrdinalSub b x
    have hl : l ∈ˢ R := realOrdinalSub_mem hxR ha
    have hr : r ∈ˢ R := realOrdinalSub_mem hb hxR
    have hlp : CutLT zR l := (sub_pos_iff hxR ha).mpr hax
    have hrp : CutLT zR r := (sub_pos_iff hb hxR).mpr hxb
    have hinside {e : V} (hel : e ⊆ˢ l) (her : e ⊆ˢ r) : realOrdinalMetricBall x e ⊆ˢ U := by
      intro y hy
      have hyl := realOrdinalMetricBall_mono hel y hy
      have hyr := realOrdinalMetricBall_mono her y hy
      rw [realOrdinalMetricBall_eq_interval hxR hl] at hyl
      rw [realOrdinalMetricBall_eq_interval hxR hr] at hyr
      have hyR := (mem_orderInterval.mp hyl).1
      have hlay := (mem_orderInterval.mp hyl).2.1
      have hyrb := (mem_orderInterval.mp hyr).2.2
      change CutLT (realOrdinalSub x (realOrdinalSub x a)) y at hlay
      rw [sub_sub_cancel hxR ha] at hlay
      change CutLT y (realOrdinalAdd x (realOrdinalSub b x)) at hyrb
      rw [realOrdinalAdd_comm x (realOrdinalSub b x), realOrdinalSub_add_cancel hb hxR] at hyrb
      exact hWU y (mem_orderInterval.mpr ⟨hyR, hlay, hyrb⟩)
    rcases realOrdinal_subset_total hl hr with hlr | hrl
    · exact ⟨l, hl, hlp, hinside (Subset.refl l) hlr⟩
    · exact ⟨r, hr, hrp, hinside hrl (Subset.refl r)⟩

end Jech.Chapter04
