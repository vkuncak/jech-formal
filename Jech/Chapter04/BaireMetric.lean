import Jech.Chapter04.BaireSpace
import Jech.Chapter04.DyadicRadii
import Jech.Chapter04.RealMetric

/-!
# The complete metric of Baire space

## Distance measures the first disagreement

A finite prefix records exactly the information visible in a basic
neighborhood of Baire space. Its metric gives a numerical form to the
same idea. Equal sequences have distance zero. For distinct sequences,
let $n$ be the first coordinate at which they differ, and put

$$d(f,g)=2^{-(n+1)}.$$

The diagonal clause is necessary: equal sequences have no first
disagreement. The positive values are the dyadic real cuts constructed
earlier, with the source's indexing convention $d(f,g)=1/2$ when
the first entries differ. Both the points and the distance function
remain actual internal sets.

This metric satisfies a stronger triangle inequality than usual:

$$d(f,h)\leq\max\{d(f,g),d(g,h)\}.$$

Such a metric is called an **ultrametric**. To see why the inequality
holds, suppose both pairs $f,g$ and $g,h$ agree through some initial
block of coordinates. Then $f,h$ agree through that same block. A
disagreement of $f,h$ must therefore occur at least as late as one of
the other two first disagreements. Later disagreements mean smaller
distances.

<details class="proof" markdown="1">
<summary>Proof of the metric laws</summary>

Two distinct internal functions with domain omega differ at a coordinate.
The well-order of omega selects the least such coordinate. Symmetry
follows because the disagreement predicate is symmetric. Every nonzero
distance is positive, so zero distance separates points.

For the ultrametric inequality, examine the first disagreement of the
first and third sequences. If it preceded both other first disagreements,
all three values there would agree, a contradiction. The dyadic radii
decrease with their indices, giving one of the two required distance
bounds. Each nonnegative summand is at most their sum, so the ordinary
triangle inequality follows.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Baire metric, p.42.
**Definition:** The first disagreement is the least natural coordinate
where two sequence values differ.
**Rationale:** Its position determines the positive distance.
**Formalization:** Ordinal least selection is totalized outside the
distinct-Baire-point hypotheses used below. -/
noncomputable def baireFirstDifference (f g : V) : V :=
  ordinalLeast omega (fun i => value f i ≠ value g i)

/-- **Source:** Jech, Chapter 4, least disagreement in the Baire metric, p.42.
**Statement:** Distinct Baire points have a natural first disagreement
and agree at every earlier coordinate.
**Proof:** Select the least witness to their extensional inequality.
**Formalization:** The witness and every coordinate are internal naturals. -/
theorem baireFirstDifference_spec {f g : V} (hf : f ∈ˢ (baireSpace : V))
    (hg : g ∈ˢ (baireSpace : V)) (hne : f ≠ g) :
    baireFirstDifference f g ∈ˢ (omega : V) ∧
      value f (baireFirstDifference f g) ≠ value g (baireFirstDifference f g) ∧
      ∀ i, i ∈ˢ baireFirstDifference f g → value f i = value g i := by
  classical
  have h := ordinalLeast_spec ordinal_omega _ (baire_points_differ hf hg hne)
  refine ⟨h.1, h.2.1, ?_⟩
  intro i hi
  apply Classical.byContradiction
  intro hne'
  have hiω := ordinal_omega.transitive _ _ h.1 hi
  rcases h.2.2 i hiω hne' with he | hm
  · have hid : i = baireFirstDifference f g := he
    rw [hid] at hi
    exact (ordinal_natural h.1).not_mem_self hi
  · exact (ordinal_natural h.1).mem_asymm hi hm

/-- **Source:** Jech, Chapter 4, symmetry of Baire distance, p.42.
**Statement:** Interchanging two points leaves their first-disagreement
assignment unchanged.
**Proof:** The two disagreement predicates are extensionally equal.
**Formalization:** Also holds for the totalized assignment away from its intended domain. -/
theorem baireFirstDifference_symm (f g : V) :
    baireFirstDifference f g = baireFirstDifference g f := by
  unfold baireFirstDifference
  congr 1
  funext i
  exact propext ⟨Ne.symm, Ne.symm⟩

/-- **Source:** Jech, Chapter 4, finite-prefix and metric comparison, p.42.
**Statement:** A natural-length prefix of one distinct Baire point is
contained in the other exactly when its length does not exceed their
first disagreement.
**Proof:** Earlier values agree, whereas retaining the first disagreement
would force those unequal values to be equal.
**Formalization:** Prefix extension is actual inclusion of function graphs. -/
theorem bairePrefix_subset_iff_firstDifference {f g n : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V))
    (hn : n ∈ˢ (omega : V)) (hne : f ≠ g) :
    bairePrefix f n ⊆ˢ g ↔ n ⊆ˢ baireFirstDifference f g := by
  have hd := baireFirstDifference_spec hf hg hne
  have hp := bairePrefix_function hf hn
  constructor
  · intro hsub
    rcases (ordinal_natural hn).trichotomy (ordinal_natural hd.1) with h | h | h
    · exact (ordinal_natural hd.1).subset_of_mem h
    · exact h ▸ Subset.refl n
    · have hv := ((function_subset_iff hp.1 (mem_baireSpace.mp hg).1).mp hsub).2
        _ (hp.2.1.symm ▸ h)
      rw [bairePrefix_value hf hn h] at hv
      exact (hd.2.1 hv).elim
  · intro hsub
    apply (function_subset_iff hp.1 (mem_baireSpace.mp hg).1).mpr
    refine ⟨?_, ?_⟩
    · rw [hp.2.1, (mem_baireSpace.mp hg).2.1]
      exact ordinal_omega.subset_of_mem hn
    · intro i hi
      have hin := hp.2.1 ▸ hi
      rw [bairePrefix_value hf hn hin]
      exact hd.2.2 i (hsub i hin)

/-- **Source:** Jech, Chapter 4, Baire metric formula, p.42.
**Definition:** Equal sequences have distance zero; otherwise the distance
is the dyadic radius at the first disagreement.
**Rationale:** Longer agreement means smaller positive distance.
**Formalization:** Distances are actual Dedekind-cut reals, including an explicit diagonal clause. -/
noncomputable def baireDistance (f g : V) : V := by
  classical
  exact if f = g then realZero else dyadicRadius (baireFirstDifference f g)

/-- **Source:** Jech, Chapter 4, diagonal clause of the Baire metric, p.42.
**Statement:** A sequence has zero distance from itself.
**Proof:** Evaluate the equality branch.
**Formalization:** Does not assign a fictitious first disagreement to equal points. -/
theorem baireDistance_self (f : V) : baireDistance f f = realZero := by
  classical
  unfold baireDistance
  exact ite_eq_left rfl

/-- **Source:** Jech, Chapter 4, positive Baire distances, p.42.
**Statement:** Distinct points have the dyadic distance at their first disagreement.
**Proof:** Evaluate the unequal branch.
**Formalization:** Carrier hypotheses enter the first-disagreement specification separately. -/
theorem baireDistance_of_ne {f g : V} (hne : f ≠ g) :
    baireDistance f g = dyadicRadius (baireFirstDifference f g) := by
  classical
  exact ite_eq_right hne

/-- **Source:** Jech, Chapter 4, real-valued Baire distance, p.42.
**Statement:** Every distance assignment is a member of the real carrier.
**Proof:** Both zero and each dyadic radius are real cuts.
**Formalization:** Real-valuedness also holds for totalized off-carrier inputs. -/
theorem baireDistance_mem (f g : V) : baireDistance f g ∈ˢ (realSet : V) := by
  classical
  by_cases he : f = g
  · rw [he, baireDistance_self]
    exact real_zero_one_mem.1
  · rw [baireDistance_of_ne he]
    exact dyadicRadius_mem _

/-- **Source:** Jech, Chapter 4, nonnegative Baire distance, p.42.
**Statement:** All Baire distances are nonnegative.
**Proof:** Zero is nonnegative and every dyadic radius is positive.
**Formalization:** Non-strict comparison is inclusion of lower real cuts. -/
theorem baireDistance_nonnegative (f g : V) : realZero ⊆ˢ baireDistance f g := by
  classical
  by_cases he : f = g
  · rw [he, baireDistance_self]
    exact Subset.refl _
  · rw [baireDistance_of_ne he]
    exact (dyadicRadius_pos _).1

/-- **Source:** Jech, Chapter 4, separation by Baire distance, p.42.
**Statement:** A Baire distance vanishes exactly when its arguments agree.
**Proof:** A positive dyadic radius cannot equal zero.
**Formalization:** Positivity makes this assertion valid for the totalized assignment too. -/
theorem baireDistance_zero_iff (f g : V) : baireDistance f g = realZero ↔ f = g := by
  classical
  constructor
  · intro hz
    by_cases he : f = g
    · exact he
    · rw [baireDistance_of_ne he] at hz
      exact ((dyadicRadius_pos _).2 hz.symm).elim
  · rintro rfl
    exact baireDistance_self _

/-- **Source:** Jech, Chapter 4, symmetry of the Baire metric, p.42.
**Statement:** Baire distance is symmetric.
**Proof:** The equality branches coincide, and first disagreement is symmetric.
**Formalization:** Equality is equality of the actual real cuts. -/
theorem baireDistance_symm (f g : V) : baireDistance f g = baireDistance g f := by
  classical
  by_cases he : f = g
  · rw [he]
  · rw [baireDistance_of_ne he, baireDistance_of_ne (Ne.symm he),
      baireFirstDifference_symm]

/-- **Source:** Jech, Chapter 4, strengthened triangle estimate for the Baire metric, p.42.
**Statement:** The distance between the outer points is bounded by one
of the two distances through the middle point.
**Proof:** Its first disagreement cannot precede both other first disagreements.
**Formalization:** The disjunction expresses the maximum bound without introducing an external real maximum. -/
theorem baireDistance_ultrametric {f g h : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V))
    (hh : h ∈ˢ (baireSpace : V)) :
    baireDistance f h ⊆ˢ baireDistance f g ∨
      baireDistance f h ⊆ˢ baireDistance g h := by
  classical
  by_cases hfg : f = g
  · subst g
    exact Or.inr (Subset.refl _)
  by_cases hgh : g = h
  · subst h
    exact Or.inl (Subset.refl _)
  by_cases hfh : f = h
  · rw [hfh, baireDistance_self]
    exact Or.inl (baireDistance_nonnegative _ _)
  have ha := baireFirstDifference_spec hf hh hfh
  have hb := baireFirstDifference_spec hf hg hfg
  have hc := baireFirstDifference_spec hg hh hgh
  rw [baireDistance_of_ne hfh, baireDistance_of_ne hfg, baireDistance_of_ne hgh]
  by_cases hba : baireFirstDifference f g ⊆ˢ baireFirstDifference f h
  · exact Or.inl (dyadicRadius_antitone hb.1 ha.1 hba)
  by_cases hca : baireFirstDifference g h ⊆ˢ baireFirstDifference f h
  · exact Or.inr (dyadicRadius_antitone hc.1 ha.1 hca)
  have hab : baireFirstDifference f h ∈ˢ baireFirstDifference f g := by
    rcases (ordinal_natural ha.1).trichotomy (ordinal_natural hb.1) with h | h | h
    · exact h
    · exact (hba (h ▸ Subset.refl _)).elim
    · exact (hba ((ordinal_natural ha.1).subset_of_mem h)).elim
  have hac : baireFirstDifference f h ∈ˢ baireFirstDifference g h := by
    rcases (ordinal_natural ha.1).trichotomy (ordinal_natural hc.1) with h | h | h
    · exact h
    · exact (hca (h ▸ Subset.refl _)).elim
    · exact (hca ((ordinal_natural ha.1).subset_of_mem h)).elim
  exact (ha.2.1 ((hb.2.2 _ hab).trans (hc.2.2 _ hac))).elim

private theorem real_left_subset_sum {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : realZero ⊆ˢ b) : a ⊆ˢ realAdd a b := by
  have h := realAdd_mono_right (z := a) hb
  rw [realZero_add ha, realAdd_comm b a] at h
  exact h

/-- **Source:** Jech, Chapter 4, internal Baire metric, p.42.
**Definition:** The Baire metric is the graph of the distance assignment
on the square of Baire space.
**Rationale:** Packages the two-variable formula as the required internal function.
**Formalization:** Replacement forms an actual set graph with exact square domain. -/
noncomputable def baireMetric : V :=
  graph (prod baireSpace baireSpace)
    (fun p => baireDistance (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, evaluation of the Baire metric, p.42.
**Statement:** Evaluating the metric graph returns the first-disagreement distance.
**Proof:** Evaluate the graph on an ordered pair and its two projections.
**Formalization:** Both endpoint carrier hypotheses certify the graph domain. -/
theorem metricDistance_baire {f g : V} (hf : f ∈ˢ (baireSpace : V))
    (hg : g ∈ˢ (baireSpace : V)) :
    metricDistance baireMetric f g = baireDistance f g := by
  rw [metricDistance, baireMetric,
    value_graph_on _ _ (kpair_mem_prod.mpr ⟨hf, hg⟩), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, the Baire metric, p.42.
**Statement:** The internal first-disagreement graph is a metric on Baire space.
**Proof:** Real-valuedness, nonnegativity, separation, and symmetry hold
by the formula; the ultrametric estimate implies the triangle inequality.
**Formalization:** All metric fields use the constructed internal real carrier. -/
theorem baire_isMetric : IsMetricOn (baireMetric : V) baireSpace := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply graph_isFunctionFrom
    intro p _
    exact baireDistance_mem _ _
  · intro f hf g hg
    rw [metricDistance_baire hf hg]
    exact baireDistance_nonnegative _ _
  · intro f hf g hg
    rw [metricDistance_baire hf hg]
    exact baireDistance_zero_iff _ _
  · intro f hf g hg
    rw [metricDistance_baire hf hg, metricDistance_baire hg hf]
    exact baireDistance_symm _ _
  · intro f hf g hg h hh
    rw [metricDistance_baire hf hh, metricDistance_baire hf hg, metricDistance_baire hg hh]
    rcases baireDistance_ultrametric hf hg hh with hbound | hbound
    · exact Subset.trans hbound
        (real_left_subset_sum (baireDistance_mem _ _) (baireDistance_nonnegative _ _))
    · rw [realAdd_comm]
      exact Subset.trans hbound
        (real_left_subset_sum (baireDistance_mem _ _) (baireDistance_nonnegative _ _))

/-!
## The metric gives exactly the prefix topology

The strict ball of radius $2^{-(n+1)}$ about $f$ consists of the
sequences agreeing with $f$ at positions $0,\ldots,n$. In the
internal notation, this is precisely the cylinder determined by
$f\restriction(n+1)$. The successor in the prefix length matters:
agreement only before $n$ would permit distance equal to the radius,
and an open ball requires a strict inequality.

Every positive real radius admits a smaller dyadic radius. Thus the
dyadic balls form a neighborhood base. Conversely, a sufficiently
long prefix cylinder lies in any given finite-prefix neighborhood.
The metric topology and the previously constructed cylinder topology
are therefore equal as actual internal families of open sets.

<details class="proof" markdown="1">
<summary>Proof of the ball identity and topology equality</summary>

For distinct points, distance less than the radius at $n$ is equivalent
to first disagreement strictly after $n$, because dyadic radii strictly
decrease. This says exactly that the prefix of length $n+1$ is
retained. Equal points satisfy both sides as well.

At a point of a metric-open set, choose a smaller dyadic ball inside
the witnessing positive ball. The ball identity supplies a cylinder
neighborhood. At a point of a cylinder-open set, choose a prefix
cylinder inside it and use the ball for a one-step longer prefix.
These local refinements prove both inclusions of the two topologies.

</details>
-/

/-- **Source:** Jech, Chapter 4, metric description of Baire cylinders, p.42.
**Statement:** Distance below the n-th dyadic radius is equivalent to
agreement through the prefix of successor length n+1.
**Proof:** Compare the least disagreement with n, treating equal points separately.
**Formalization:** The strict ball boundary and successor indexing are explicit. -/
theorem baireDistance_lt_radius_iff {f g n : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V))
    (hn : n ∈ˢ (omega : V)) :
    RealLT (baireDistance f g) (dyadicRadius n) ↔ bairePrefix f (vsucc n) ⊆ˢ g := by
  classical
  by_cases he : f = g
  · subst g
    rw [baireDistance_self]
    exact ⟨fun _ => restrict_subset _ _, fun _ => dyadicRadius_pos _⟩
  · have hd := baireFirstDifference_spec hf hg he
    rw [baireDistance_of_ne he, dyadicRadius_lt_iff hn hd.1,
      bairePrefix_subset_iff_firstDifference hf hg (vsucc_mem_omega hn) he,
      (ordinal_natural hd.1).succ_subset_iff]

/-- **Source:** Jech, Chapter 4, Baire balls and finite cylinders, p.42.
**Statement:** The open dyadic ball at a Baire point equals its cylinder
of the corresponding successor-length prefix.
**Proof:** Apply the exact distance-versus-prefix equivalence pointwise.
**Formalization:** Equality is between actual internal subsets of Baire space. -/
theorem baireMetric_ball_dyadic {f n : V} (hf : f ∈ˢ (baireSpace : V))
    (hn : n ∈ˢ (omega : V)) :
    metricBall baireMetric baireSpace f (dyadicRadius n) =
      baireCylinder (bairePrefix f (vsucc n)) := by
  apply ext
  intro g
  constructor
  · intro h
    have h' := mem_metricBall.mp h
    rw [metricDistance_baire hf h'.1] at h'
    exact mem_baireCylinder.mpr ⟨h'.1, (baireDistance_lt_radius_iff hf h'.1 hn).mp h'.2⟩
  · intro h
    have h' := mem_baireCylinder.mp h
    apply mem_metricBall.mpr
    refine ⟨h'.1, ?_⟩
    rw [metricDistance_baire hf h'.1]
    exact (baireDistance_lt_radius_iff hf h'.1 hn).mpr h'.2

private theorem bairePrefix_mono (f : V) {m n : V} (h : m ⊆ˢ n) :
    bairePrefix f m ⊆ˢ bairePrefix f n := by
  intro p hp
  have hp' := mem_sep.mp hp
  apply mem_sep.mpr
  refine ⟨hp'.1, ?_⟩
  obtain ⟨x, y, he, hx⟩ := hp'.2
  exact ⟨x, y, he, h x hx⟩

/-- **Source:** Jech, Chapter 4, compatibility of the Baire metric, p.42.
**Statement:** The metric-open family is exactly the finite-cylinder topology.
**Proof:** Dyadic balls are prefix cylinders and shrink below every positive radius;
each prefix cylinder contains the next dyadic ball around any of its points.
**Formalization:** Proves equality of the internal topologies, not merely a claim of compatibility. -/
theorem baireMetric_topology :
    metricTopology (baireMetric : V) baireSpace = baireTopology := by
  apply ext
  intro U
  constructor
  · intro hU
    have h := mem_metricTopology.mp hU
    apply baire_isTopology.open_of_local
    intro f hf
    obtain ⟨e, he, hp, hball⟩ := h.2 f hf
    obtain ⟨n, hn, hne⟩ := dyadicRadius_small he hp
    refine ⟨baireCylinder (bairePrefix f (vsucc n)),
      baireCylinder_open (bairePrefix_mem (h.1 f hf) (vsucc_mem_omega hn)),
      bairePrefix_self_mem (h.1 f hf), ?_⟩
    rw [← baireMetric_ball_dyadic (h.1 f hf) hn]
    exact Subset.trans (metricBall_mono hne.1) hball
  · intro hU
    refine mem_metricTopology.mpr ⟨baire_isTopology.open_subset hU, ?_⟩
    intro f hf
    have hfB := baire_isTopology.open_subset hU f hf
    obtain ⟨n, hn, hsub⟩ := baire_open_prefix hU hf
    refine ⟨dyadicRadius n, dyadicRadius_mem n, dyadicRadius_pos n, ?_⟩
    rw [baireMetric_ball_dyadic hfB hn]
    apply Subset.trans (baireCylinder_antitone
      (bairePrefix_mono f (fun i hi => mem_vsucc.mpr (Or.inl hi)))) hsub

/-!
## Cauchy sequences stabilize coordinate by coordinate

Let $(f_k)_{k\in\omega}$ be a Cauchy sequence of Baire points.
For a fixed coordinate $i$, sufficiently late terms are closer than
$2^{-(i+1)}$. They therefore agree at every coordinate up to and
including $i$. In particular, the $i$-th coordinate eventually has
one constant natural value. Define $f(i)$ to be that eventual value.
The resulting graph is a function from omega to omega, so it is
itself a point of Baire space.

There is no need to make an arbitrary choice for each coordinate.
For every scale we select the **least natural Cauchy threshold**.
Stricter scales have thresholds at least as large as the thresholds
for weaker scales. Thus one threshold controls every coordinate in
a prescribed finite prefix. Beyond it, all terms agree with $f$ on
that prefix. This proves convergence in the prefix topology and in
its compatible metric.

Consequently the specified metric is complete. The countable dense
family of eventually-zero sequences already constructed proves
separability. Baire space is therefore a Polish space in the precise
internal sense of Definition 4.12.

<details class="proof" markdown="1">
<summary>Proof of completeness</summary>

For each natural $i$, let $N_i$ be the least threshold after which all
pairwise distances are below the dyadic radius at $i$. Cauchyness
provides such a threshold. Set $f(i)=f_{N_i}(i)$ by Replacement.
Every value is natural because each sequence term is a Baire point.

If $i\leq j$, any threshold satisfying the smaller radius at $j$
also satisfies the radius at $i$, so leastness gives $N_i\leq N_j$.
If $k\geq N_j$ and $i\leq j$, both $k$ and $N_i$ are past the
threshold at $i$. Their sequence values agree at coordinate $i$,
which says $f_k(i)=f(i)$. Hence $f_k$ and $f$ agree through the
prefix of length $j+1$, and their distance is below the radius at $j$.
An arbitrarily small dyadic radius supplies the desired estimate for
each positive real radius. All selections are least elements of
omega; this proof uses no countable choice principle.

</details>
-/

/-- **Source:** Jech, Chapter 4, coordinate agreement in the Baire metric, p.42.
**Statement:** A distance below the n-th dyadic radius forces equality
at every coordinate in the prefix of length n+1.
**Proof:** Read the values of the corresponding included prefix graph.
**Formalization:** Gives coordinate information directly from the metric estimate. -/
theorem baireDistance_lt_radius_agree {f g n i : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V))
    (hn : n ∈ˢ (omega : V))
    (h : RealLT (baireDistance f g) (dyadicRadius n)) (hi : i ∈ˢ vsucc n) :
    value f i = value g i := by
  have hp := bairePrefix_function hf (vsucc_mem_omega hn)
  have hsub := (baireDistance_lt_radius_iff hf hg hn).mp h
  have hv := ((function_subset_iff hp.1 (mem_baireSpace.mp hg).1).mp hsub).2
    i (hp.2.1.symm ▸ hi)
  rw [bairePrefix_value hf (vsucc_mem_omega hn) hi] at hv
  exact hv

/-- **Source:** Jech, Chapter 4, completeness of the Baire metric, p.42.
**Definition:** The cutoff at a dyadic scale is the least natural index
after which every pair of terms is closer than that scale.
**Rationale:** Least thresholds give canonical coordinate stabilization.
**Formalization:** The internal sequence graph is a parameter; existence
is proved under the Cauchy hypothesis in the following theorem. -/
noncomputable def baireCauchyCutoff (s i : V) : V :=
  ordinalLeast omega (fun N => ∀ m, m ∈ˢ (omega : V) → N ⊆ˢ m →
    ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n →
      RealLT (metricDistance baireMetric (value s m) (value s n)) (dyadicRadius i))

/-- **Source:** Jech, Chapter 4, canonical Cauchy thresholds, p.42.
**Statement:** For a Cauchy sequence, the selected cutoff is natural
and every two terms after it satisfy the prescribed dyadic bound.
**Proof:** Cauchyness makes the predicate inhabited, so ordinal least selection applies.
**Formalization:** Valid for every totalized radius index; intended uses take natural indices. -/
theorem baireCauchyCutoff_spec {s : V}
    (hs : IsCauchySequence baireMetric baireSpace s) (i : V) :
    baireCauchyCutoff s i ∈ˢ (omega : V) ∧
      ∀ m, m ∈ˢ (omega : V) → baireCauchyCutoff s i ⊆ˢ m →
        ∀ n, n ∈ˢ (omega : V) → baireCauchyCutoff s i ⊆ˢ n →
          RealLT (metricDistance baireMetric (value s m) (value s n)) (dyadicRadius i) := by
  have h := ordinalLeast_spec ordinal_omega _
    (hs.2 (dyadicRadius i) (dyadicRadius_mem i) (dyadicRadius_pos i))
  exact ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 4, nested stabilization scales, p.42.
**Statement:** Increasing a natural scale index cannot decrease its least Cauchy cutoff.
**Proof:** A threshold for a smaller radius also works for a larger one;
leastness compares the selected thresholds.
**Formalization:** Both index and threshold comparisons are ordinal inclusion. -/
theorem baireCauchyCutoff_mono {s i j : V}
    (hs : IsCauchySequence baireMetric baireSpace s)
    (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V)) (hij : i ⊆ˢ j) :
    baireCauchyCutoff s i ⊆ˢ baireCauchyCutoff s j := by
  have hjcut := baireCauchyCutoff_spec hs j
  apply ordinalLeast_subset ordinal_omega _ hjcut.1
  intro m hm hcm n hn hcn
  exact (hjcut.2 m hm hcm n hn hcn).of_lt_of_subset (dyadicRadius_antitone hi hj hij)

/-- **Source:** Jech, Chapter 4, limit construction for a Baire Cauchy sequence, p.42.
**Definition:** The proposed limit takes its i-th value from the term at
the least Cauchy cutoff for scale i.
**Rationale:** That coordinate has already stabilized at the chosen term.
**Formalization:** Replacement constructs an actual omega-domain graph,
with no arbitrary family of witness choices. -/
noncomputable def baireCauchyLimit (s : V) : V :=
  graph omega (fun i => value (value s (baireCauchyCutoff s i)) i)

/-- **Source:** Jech, Chapter 4, coordinatewise limit formula, p.42.
**Statement:** At each natural index the constructed limit has the
selected eventual coordinate value.
**Proof:** Evaluate its defining graph on the omega domain.
**Formalization:** The formula concerns the same internal function later proved to converge. -/
theorem baireCauchyLimit_value (s : V) {i : V} (hi : i ∈ˢ (omega : V)) :
    value (baireCauchyLimit s) i = value (value s (baireCauchyCutoff s i)) i :=
  value_graph_on _ _ hi

/-- **Source:** Jech, Chapter 4, closure of Baire space under Cauchy limits, p.42.
**Statement:** The canonical limit of a Baire Cauchy sequence belongs to Baire space.
**Proof:** Every cutoff is natural, each selected term is a Baire point,
and therefore every selected coordinate value is natural.
**Formalization:** Proves the exact function-set membership of the constructed graph. -/
theorem baireCauchyLimit_mem {s : V}
    (hs : IsCauchySequence baireMetric baireSpace s) :
    baireCauchyLimit s ∈ˢ (baireSpace : V) := by
  apply mem_baireSpace.mpr
  apply graph_isFunctionFrom
  intro i hi
  have hterm := function_value_mem hs.1 (baireCauchyCutoff_spec hs i).1
  exact function_value_mem (mem_baireSpace.mp hterm) hi

/-- **Source:** Jech, Chapter 4, eventual coordinate values, p.42.
**Statement:** After the cutoff for coordinate i, every sequence term
agrees with the constructed limit at i.
**Proof:** Compare that term with the term at the cutoff and apply the strict-ball agreement law.
**Formalization:** The retained coordinate is the final coordinate of the successor-length prefix. -/
theorem baireCauchyLimit_agrees {s i n : V}
    (hs : IsCauchySequence baireMetric baireSpace s)
    (hi : i ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hcut : baireCauchyCutoff s i ⊆ˢ n) :
    value (value s n) i = value (baireCauchyLimit s) i := by
  have hc := baireCauchyCutoff_spec hs i
  have hnB := function_value_mem hs.1 hn
  have hcB := function_value_mem hs.1 hc.1
  have hd := hc.2 n hn hcut _ hc.1 (Subset.refl _)
  rw [metricDistance_baire hnB hcB] at hd
  rw [baireCauchyLimit_value s hi]
  exact baireDistance_lt_radius_agree hnB hcB hi hd (self_mem_vsucc i)

/-- **Source:** Jech, Chapter 4, completeness of Baire space, p.42.
**Statement:** Every internal Baire Cauchy sequence converges to its canonical coordinate limit.
**Proof:** Monotonicity of least cutoffs makes one cutoff control a finite
prefix, hence the corresponding dyadic distance; dyadic radii are arbitrarily small.
**Formalization:** Produces the actual limit graph and the full real-radius convergence condition. -/
theorem baireCauchyLimit_converges {s : V}
    (hs : IsCauchySequence baireMetric baireSpace s) :
    MetricConverges baireMetric baireSpace s (baireCauchyLimit s) := by
  have hlim := baireCauchyLimit_mem hs
  refine ⟨hs.1, hlim, ?_⟩
  intro e he hp
  obtain ⟨j, hj, hje⟩ := dyadicRadius_small he hp
  have hc := baireCauchyCutoff_spec hs j
  refine ⟨baireCauchyCutoff s j, hc.1, ?_⟩
  intro n hn hcn
  have hnB := function_value_mem hs.1 hn
  rw [metricDistance_baire hnB hlim]
  apply RealLT.trans ?_ hje
  apply (baireDistance_lt_radius_iff hnB hlim hj).mpr
  have hprefix := bairePrefix_function hnB (vsucc_mem_omega hj)
  apply (function_subset_iff hprefix.1 (mem_baireSpace.mp hlim).1).mpr
  refine ⟨?_, ?_⟩
  · rw [hprefix.2.1, (mem_baireSpace.mp hlim).2.1]
    exact ordinal_omega.subset_of_mem (vsucc_mem_omega hj)
  · intro i hi
    have hij := hprefix.2.1 ▸ hi
    have hiω := ordinal_omega.transitive _ _ (vsucc_mem_omega hj) hij
    have hisub : i ⊆ˢ j := by
      rcases mem_vsucc.mp hij with h | h
      · exact (ordinal_natural hj).subset_of_mem h
      · exact h ▸ Subset.refl _
    rw [bairePrefix_value hnB (vsucc_mem_omega hj) hij]
    exact baireCauchyLimit_agrees hs hiω hn
      (Subset.trans (baireCauchyCutoff_mono hs hiω hj hisub) hcn)

/-- **Source:** Jech, Chapter 4, completeness of the displayed Baire metric, p.42.
**Statement:** The exact first-disagreement metric on Baire space is complete.
**Proof:** Every internal Cauchy sequence has the coordinate limit just constructed.
**Formalization:** Packages both the metric laws and actual internal convergence witnesses. -/
theorem baireMetric_complete : IsCompleteMetric (baireMetric : V) baireSpace :=
  ⟨baire_isMetric, fun _ hs => ⟨baireCauchyLimit _, baireCauchyLimit_converges hs⟩⟩

/-- **Source:** Jech, Chapter 4, separability of Baire space, p.42.
**Statement:** The specified Baire metric is separable.
**Proof:** Its topology is the cylinder topology, with the countable
dense family of eventually-zero sequences already proved.
**Formalization:** Reuses the existing internal density and countability witnesses. -/
theorem baireMetric_separable : IsSeparableMetric (baireMetric : V) baireSpace := by
  refine ⟨baire_isMetric, ?_⟩
  rw [baireMetric_topology]
  exact baire_separable

/-- **Source:** Jech, Chapter 4, Definition 4.12 and Baire-space example, p.44.
**Statement:** Baire space with its finite-cylinder topology is Polish.
**Proof:** The compatible metric is complete and separable.
**Formalization:** The general Polish-space theorem supplies an actual internal identity homeomorphism. -/
theorem baire_polish : IsPolishSpace (baireTopology : V) baireSpace := by
  rw [← baireMetric_topology]
  exact complete_separable_metric_isPolish baireMetric_complete baireMetric_separable.2

end Jech.Chapter04
