import Jech.Chapter04.MetricConstructions
import Jech.Chapter04.CantorSpace
import Jech.Chapter04.DyadicRadii
import Jech.Chapter04.HomeomorphismTransport

/-!
# A Cantor copy inside a perfect metric set

## Splitting neighborhoods without isolated points

Let $P$ be a nonempty perfect closed subset of a complete separable
metric space $X$. We will construct a closed copy of the binary
sequence space inside $P$. The construction is local: if an open set
$U$ meets $P$, the copy can be required to lie inside $P\cap U$.

The basic step splits one neighborhood meeting $P$ into two smaller
neighborhoods with disjoint closures, each still meeting $P$. Choose
a point of $P$ in the neighborhood. Since it is not isolated, the
same neighborhood contains a second, distinct point of $P$. Small
balls about these two points are disjoint. The dense-center refinement
theorem then gives positive-rational-radius balls whose closed balls
lie inside these small neighborhoods and whose diameters satisfy any
prescribed positive bound.

The centers used in the construction belong to one fixed at most
countable dense subset of $X$. They need not belong to $P$. Each
selected open ball meets $P$, and closedness of $P$ will put branch
limits back into $P$. This is why the construction does not require
selecting a countable dense subset of $P$ in advance.

<details class="proof" markdown="1">
<summary>Proof of the splitting step</summary>

Let $x,y\in P\cap U$ be distinct. Choose $t>0$ with
$t+t<d(x,y)$. Intersect $U$ with the radius-$t$ balls about the
two points. Their closures are controlled by the disjoint radius-$t$
closed balls. Refine each of these open neighborhoods to a ball with
a center from the given dense subset and a positive rational real
radius. The refined closed balls remain in the two original open
neighborhoods, hence are disjoint. The refinement theorem also bounds
each doubled radius by the prescribed error.

Only two local witnesses are used to establish existence. The actual
recursive construction then takes the least code of a successful pair
of parameters, using one fixed injection of all parameter pairs into
$\omega$.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, coded neighborhoods in the perfect-set
construction, pp. 40, 45. **Definition:** Interpret a center-radius
parameter as its open metric ball.
**Rationale:** Keeps the later tree indexed by actual parameter sets.
**Formalization:** The coordinates are the internal ordered-pair accessors. -/
noncomputable def parameterBall (d X p : V) : V :=
  metricBall d X (pairFirst p) (pairSecond p)

/-- **Source:** Jech, Chapter 4, closed neighborhoods in the perfect-set
construction, pp. 40, 45. **Definition:** Interpret a parameter as its
closed metric ball. **Rationale:** These are the closed sets retained
along each branch. **Formalization:** Uses the same parameter as its open ball. -/
noncomputable def parameterClosedBall (d X p : V) : V :=
  closedMetricBall d X (pairFirst p) (pairSecond p)

/-- **Source:** Jech, Chapter 4, initial local neighborhood in Theorem 4.5
and Exercise 4.19, pp. 40, 45.
**Definition:** A successful root parameter is a coded ball meeting the
perfect target, with its closed ball inside the prescribed open set and
its doubled radius below the initial dyadic bound.
**Rationale:** Starts the construction inside any required local region.
**Formalization:** All membership and containment assertions concern actual sets. -/
structure IsPerfectBallRoot (d X P D U p : V) : Prop where
  /-- The center and radius have the prescribed countable codes. -/
  parameter : p ∈ˢ metricBallParameters D
  /-- The open ball meets the perfect target. -/
  meets : ∃ x, x ∈ˢ P ∧ x ∈ˢ parameterBall d X p
  /-- The closed ball remains in the requested local open set. -/
  inside : parameterClosedBall d X p ⊆ˢ U
  /-- The initial diameter bound uses the common dyadic scale. -/
  small : RealLT (realAdd (pairSecond p) (pairSecond p)) (dyadicRadius empty)

/-- **Source:** Jech, Chapter 4, binary splitting of perfect neighborhoods,
pp. 40, 45. **Definition:** A successful split consists of two coded balls
meeting the target, with disjoint closed balls inside the parent open
set and doubled radii below a prescribed bound.
**Rationale:** Records the exact invariants of the binary neighborhood tree.
**Formalization:** The two parameter values are internal sets; this structure
only packages their proved properties. -/
structure IsPerfectBallSplit (d X P D U e p₀ p₁ : V) : Prop where
  /-- The first child has a valid center-radius code. -/
  left_parameter : p₀ ∈ˢ metricBallParameters D
  /-- The second child has a valid center-radius code. -/
  right_parameter : p₁ ∈ˢ metricBallParameters D
  /-- Each child remains relevant to the target. -/
  left_meets : ∃ x, x ∈ˢ P ∧ x ∈ˢ parameterBall d X p₀
  /-- The second child also meets the target. -/
  right_meets : ∃ x, x ∈ˢ P ∧ x ∈ˢ parameterBall d X p₁
  /-- The first child's closure lies inside the parent neighborhood. -/
  left_inside : parameterClosedBall d X p₀ ⊆ˢ U
  /-- The second child's closure lies inside the parent neighborhood. -/
  right_inside : parameterClosedBall d X p₁ ⊆ˢ U
  /-- Different child branches have separated closed neighborhoods. -/
  disjoint : inter (parameterClosedBall d X p₀) (parameterClosedBall d X p₁) = empty
  /-- The first child's diameter estimate satisfies the new scale. -/
  left_small : RealLT (realAdd (pairSecond p₀) (pairSecond p₀)) e
  /-- The second child satisfies the same scale. -/
  right_small : RealLT (realAdd (pairSecond p₁) (pairSecond p₁)) e

/-- **Source:** Jech, Chapter 4, local initial ball in the Cantor-copy
construction, pp. 40, 45. **Statement:** Any open set meeting the target
has a successful root parameter.
**Proof:** Apply the controlled dense-center refinement at one target point.
**Formalization:** This supplies the inhabited predicate needed by the
subsequent canonical least-code selection. -/
theorem perfectBallRoot_exists {d X P D U : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ U) :
    ∃ p, IsPerfectBallRoot d X P D U p := by
  obtain ⟨x, hxP, hxU⟩ := hmeet
  obtain ⟨p, hp, hxp, hpU, hsmall⟩ := metricBall_parameter_refinement hd hD hU hxU
    (dyadicRadius_mem empty) (dyadicRadius_pos empty)
  exact ⟨p, hp, ⟨x, hxP, hxp⟩, hpU, hsmall⟩

/-- **Source:** Jech, Chapter 4, binary neighborhood splitting in
Theorem 4.5 and Exercise 4.19, pp. 40, 45.
**Statement:** Every open neighborhood meeting a perfect set admits a
successful two-child split at any positive real scale.
**Proof:** Find two distinct target points, separate them by small balls,
then refine both neighborhoods using dense rational-radius parameters.
**Formalization:** Proves all split invariants before any recursive selection. -/
theorem perfectBallSplit_exists {d X P D U e : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hU : U ∈ˢ metricTopology d X) (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ p₀ p₁, IsPerfectBallSplit d X P D U e p₀ p₁ := by
  obtain ⟨x, hxP, hxU⟩ := hmeet
  obtain ⟨y, hyU, hyP, hyx⟩ := (hP.2.2 x hxP).2 U hU hxU
  have hxX := hP.2.1.1 x hxP
  have hyX := hP.2.1.1 y hyP
  obtain ⟨t, ht, htp, htt⟩ := real_positive_small_sum (hd.distance_mem hxX hyX)
    (hd.distance_pos hxX hyX (Ne.symm hyx))
  have hU₀ := (metricTopology_isTopology hd).inter_mem hU (metricBall_open hd hxX ht)
  have hU₁ := (metricTopology_isTopology hd).inter_mem hU (metricBall_open hd hyX ht)
  obtain ⟨p₀, hp₀, hx₀, hsub₀, hsmall₀⟩ := metricBall_parameter_refinement hd hD hU₀
    (mem_inter.mpr ⟨hxU, metricBall_center hd hxX htp⟩) he hep
  obtain ⟨p₁, hp₁, hy₁, hsub₁, hsmall₁⟩ := metricBall_parameter_refinement hd hD hU₁
    (mem_inter.mpr ⟨hyU, metricBall_center hd hyX htp⟩) he hep
  refine ⟨p₀, p₁, hp₀, hp₁, ⟨x, hxP, hx₀⟩, ⟨y, hyP, hy₁⟩,
    Subset.trans hsub₀ (inter_subset_left _ _),
    Subset.trans hsub₁ (inter_subset_left _ _), ?_, hsmall₀, hsmall₁⟩
  apply eq_empty
  intro z hz
  have hz₀ := (mem_inter.mp (hsub₀ z (mem_inter.mp hz).1)).2
  have hz₁ := (mem_inter.mp (hsub₁ z (mem_inter.mp hz).2)).2
  have hboth := mem_inter.mpr ⟨metricBall_subset_closed d X x t z hz₀,
    metricBall_subset_closed d X y t z hz₁⟩
  exact not_mem_empty z ((closedMetricBalls_disjoint hd hxX hyX htt) ▸ hboth)

/-- **Source:** Jech, Chapter 4, canonical initial Cantor neighborhood,
pp. 40, 45. **Definition:** The selected root is the least-coded
successful root parameter.
**Rationale:** Replaces an unspecified initial neighborhood by a fixed rule.
**Formalization:** The injection into omega is supplied once as an internal graph. -/
noncomputable def perfectRootParameter (d X P D U q : V) : V :=
  leastCodedMember q (metricBallParameters D) (IsPerfectBallRoot d X P D U)

/-- **Source:** Jech, Chapter 4, successful root selection, pp. 40, 45.
**Statement:** The selected root satisfies every initial invariant.
**Proof:** Combine root existence with the least-coded-member specification.
**Formalization:** No success condition is assumed without being proved. -/
theorem perfectRootParameter_spec {d X P D U q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ U)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    IsPerfectBallRoot d X P D U (perfectRootParameter d X P D U q) := by
  obtain ⟨p, hp⟩ := perfectBallRoot_exists hd hD hU hmeet
  exact (leastCodedMember_spec hq _ ⟨p, hp.parameter, hp⟩).2.1

/-- **Source:** Jech, Chapter 4, canonical binary child selection,
pp. 40, 45. **Definition:** Select the least-coded pair of successful
child parameters inside the parent ball at the indicated dyadic scale.
**Rationale:** The same parent and scale always produce the same two children.
**Formalization:** The pair-parameter domain is an actual countable product. -/
noncomputable def perfectSplitParameters (d X P D q p n : V) : V :=
  leastCodedMember q (prod (metricBallParameters D) (metricBallParameters D))
    (fun z => IsPerfectBallSplit d X P D (parameterBall d X p) (dyadicRadius n)
      (pairFirst z) (pairSecond z))

/-- **Source:** Jech, Chapter 4, successful binary splitting at every
stage, pp. 40, 45. **Statement:** The selected child pair satisfies all
split invariants whenever the parent is valid and meets the perfect target.
**Proof:** The parent is open, splitting exists, and least-code selection
preserves the successful predicate.
**Formalization:** This theorem justifies every later recursive successor step. -/
theorem perfectSplitParameters_spec {d X P D q p n : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hp : p ∈ˢ metricBallParameters D)
    (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ parameterBall d X p) :
    IsPerfectBallSplit d X P D (parameterBall d X p) (dyadicRadius n)
      (pairFirst (perfectSplitParameters d X P D q p n))
      (pairSecond (perfectSplitParameters d X P D q p n)) := by
  have hps := metricBallParameters_spec hp
  have hopen := metricBall_open hd (hD.1 _ hps.1) hps.2.1
  obtain ⟨p₀, p₁, hs⟩ := perfectBallSplit_exists hd hD hP hopen hmeet
    (dyadicRadius_mem n) (dyadicRadius_pos n)
  have hpair : kpair p₀ p₁ ∈ˢ prod (metricBallParameters D) (metricBallParameters D) :=
    kpair_mem_prod.mpr ⟨hs.left_parameter, hs.right_parameter⟩
  have hs' : IsPerfectBallSplit d X P D (parameterBall d X p) (dyadicRadius n)
      (pairFirst (kpair p₀ p₁)) (pairSecond (kpair p₀ p₁)) := by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact hs
  exact (leastCodedMember_spec hq
    (fun z => IsPerfectBallSplit d X P D (parameterBall d X p) (dyadicRadius n)
      (pairFirst z) (pairSecond z)) ⟨kpair p₀ p₁, hpair, hs'⟩).2.1

/-!
## A specified recursion reads one binary coordinate at a time

We now start with the chosen root and, at step $n$, read the $n$th
binary coordinate. Zero follows the first selected child; one follows
the second. A state records both the current natural index and its
ball parameter. The proved internal omega-recursion theorem constructs
the entire state graph.

The parameter at level $n$ depends only on the first $n$ coordinates.
This fact turns the branch notation into an actual tree indexed by
finite binary sequences and later supplies continuity: a sufficiently
long prefix keeps the image inside one sufficiently small closed ball.
-/

/-- **Source:** Jech, Chapter 4, reading a binary branch, pp. 40, 45.
**Definition:** Zero selects the first coordinate of a child pair; a
nonzero value selects the second. **Rationale:** Encapsulates the fixed
binary decision used by the recursion. **Formalization:** Binary input
membership will identify the second alternative with one. -/
noncomputable def perfectBallChild (z b : V) : V := by
  classical
  exact if b = empty then pairFirst z else pairSecond z

/-- **Source:** Jech, Chapter 4, the zero branch, pp. 40, 45.
**Statement:** A zero bit chooses the first child. **Proof:** Evaluate the
defining conditional. **Formalization:** An equality of parameter values. -/
theorem perfectBallChild_zero (z : V) : perfectBallChild z empty = pairFirst z := by
  classical
  exact ite_eq_left rfl

/-- **Source:** Jech, Chapter 4, the other binary branch, pp. 40, 45.
**Statement:** A nonzero bit chooses the second child. **Proof:** Evaluate
the defining conditional. **Formalization:** The later binary-domain proof
supplies the required inequality. -/
theorem perfectBallChild_nonzero (z : V) {b : V} (hb : b ≠ empty) :
    perfectBallChild z b = pairSecond z := by
  classical
  exact ite_eq_right hb

/-- **Source:** Jech, Chapter 4, binary neighborhood-tree successor rule,
pp. 40, 45. **Definition:** A recursion state advances its natural index
and follows the selected child named by the current binary coordinate.
**Rationale:** This is a fixed rule once the parameter coding graph is fixed.
**Formalization:** Both index and parameter are stored in an actual ordered pair. -/
noncomputable def perfectBallStateStep (d X P D q f state : V) : V := by
  classical
  let n := pairFirst state
  let p := pairSecond state
  let z := perfectSplitParameters d X P D q p (vsucc n)
  exact kpair (vsucc n) (perfectBallChild z (value f n))

/-- **Source:** Jech, Chapter 4, internal recursion along a binary branch,
pp. 40, 45. **Definition:** The state at a natural level is the corresponding
value of the internal omega iteration, starting with the zero-index root.
**Rationale:** Produces an actual state sequence for every input branch.
**Formalization:** Uses the previously proved omegaIteration construction. -/
noncomputable def perfectBallState (d X P D q p₀ f n : V) : V :=
  value (omegaIteration (perfectBallStateStep d X P D q f) (kpair empty p₀)) n

/-- **Source:** Jech, Chapter 4, initial binary-tree state, pp. 40, 45.
**Statement:** The initial state stores zero and the root parameter.
**Proof:** Apply the initial omega-iteration equation.
**Formalization:** An exact equality of internal ordered pairs. -/
theorem perfectBallState_zero (d X P D q p₀ f : V) :
    perfectBallState d X P D q p₀ f empty = kpair empty p₀ := omegaIteration_zero _ _

/-- **Source:** Jech, Chapter 4, binary-tree state recursion, pp. 40, 45.
**Statement:** Each successor state applies the specified next-state rule.
**Proof:** Apply the successor omega-iteration equation.
**Formalization:** The stage index belongs to internal omega. -/
theorem perfectBallState_succ (d X P D q p₀ f : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    perfectBallState d X P D q p₀ f (vsucc n) =
      perfectBallStateStep d X P D q f (perfectBallState d X P D q p₀ f n) :=
  omegaIteration_succ _ _ hn

/-- **Source:** Jech, Chapter 4, correctness of the stored branch level,
pp. 40, 45. **Statement:** The first coordinate of a natural state is
exactly its index. **Proof:** Natural induction uses the pair-coordinate
equations at each successor.
**Formalization:** Ensures the recursion reads precisely the intended bit. -/
theorem perfectBallState_index (d X P D q p₀ f : V) {n : V}
    (hn : n ∈ˢ (omega : V)) : pairFirst (perfectBallState d X P D q p₀ f n) = n := by
  apply natural_induction (fun n => pairFirst (perfectBallState d X P D q p₀ f n) = n) _ _ hn
  · rw [perfectBallState_zero, pairFirst_kpair]
  · intro m hm ih
    rw [perfectBallState_succ d X P D q p₀ f hm]
    unfold perfectBallStateStep
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 4, neighborhood parameter along a branch,
pp. 40, 45. **Definition:** The branch parameter is the state graph's
second coordinate. **Rationale:** Separates the geometric data from its
recursion bookkeeping. **Formalization:** Still evaluates the actual
internally constructed omega sequence. -/
noncomputable def perfectBranchParameter (d X P D q p₀ f n : V) : V :=
  pairSecond (perfectBallState d X P D q p₀ f n)

/-- **Source:** Jech, Chapter 4, common root of the neighborhood tree,
pp. 40, 45. **Statement:** Every branch starts at the root parameter.
**Proof:** Decode the initial state.
**Formalization:** This equality holds independently of branch validity. -/
theorem perfectBranchParameter_zero (d X P D q p₀ f : V) :
    perfectBranchParameter d X P D q p₀ f empty = p₀ := by
  rw [perfectBranchParameter, perfectBallState_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, exact binary neighborhood recursion,
pp. 40, 45. **Statement:** The next branch parameter is the first or
second child according to the next coordinate's zero test.
**Proof:** Decode the successor state and its proved natural index.
**Formalization:** Binary inputs make the nonzero alternative exactly one. -/
theorem perfectBranchParameter_succ (d X P D q p₀ f : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    perfectBranchParameter d X P D q p₀ f (vsucc n) =
      perfectBallChild
        (perfectSplitParameters d X P D q (perfectBranchParameter d X P D q p₀ f n) (vsucc n))
        (value f n) := by
  classical
  rw [perfectBranchParameter, perfectBallState_succ d X P D q p₀ f hn]
  unfold perfectBallStateStep
  rw [pairSecond_kpair, perfectBallState_index d X P D q p₀ f hn]
  rfl

/-- **Source:** Jech, Chapter 4, invariants of the binary neighborhood tree,
pp. 40, 45. **Statement:** Every natural-level branch parameter is valid,
its open ball meets the perfect target, and its doubled radius is below
that level's dyadic bound. **Proof:** Natural induction applies the proved
split specification to either selected child.
**Formalization:** The statement holds for every input set; binary function
membership is required later only for the embedding. -/
theorem perfectBranchParameter_spec {d X P D U q p₀ : V}
    (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (f : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    perfectBranchParameter d X P D q p₀ f n ∈ˢ metricBallParameters D ∧
    (∃ x, x ∈ˢ P ∧ x ∈ˢ parameterBall d X (perfectBranchParameter d X P D q p₀ f n)) ∧
    RealLT
      (realAdd (pairSecond (perfectBranchParameter d X P D q p₀ f n))
        (pairSecond (perfectBranchParameter d X P D q p₀ f n))) (dyadicRadius n) := by
  classical
  apply natural_induction (fun n =>
    perfectBranchParameter d X P D q p₀ f n ∈ˢ metricBallParameters D ∧
    (∃ x, x ∈ˢ P ∧ x ∈ˢ parameterBall d X (perfectBranchParameter d X P D q p₀ f n)) ∧
    RealLT
      (realAdd (pairSecond (perfectBranchParameter d X P D q p₀ f n))
        (pairSecond (perfectBranchParameter d X P D q p₀ f n))) (dyadicRadius n)) _ _ hn
  · rw [perfectBranchParameter_zero]
    exact ⟨hroot.parameter, hroot.meets, hroot.small⟩
  · intro m hm ih
    have hs := perfectSplitParameters_spec (n := vsucc m) hd hD hP hq ih.1 ih.2.1
    rw [perfectBranchParameter_succ d X P D q p₀ f hm]
    by_cases hb : value f m = empty
    · rw [hb, perfectBallChild_zero]
      exact ⟨hs.left_parameter, hs.left_meets, hs.left_small⟩
    · rw [perfectBallChild_nonzero _ hb]
      exact ⟨hs.right_parameter, hs.right_meets, hs.right_small⟩

/-- **Source:** Jech, Chapter 4, successor containment of the Cantor scheme,
pp. 40, 45. **Statement:** A child's closed ball lies inside its parent's
open ball. **Proof:** Decode the selected child and use its successful split.
**Formalization:** The conclusion is the strict geometric nesting used in
the branch construction. -/
theorem perfectBranchParameter_step_inside {d X P D U q p₀ : V}
    (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (f : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f (vsucc n)) ⊆ˢ
      parameterBall d X (perfectBranchParameter d X P D q p₀ f n) := by
  classical
  have hp := perfectBranchParameter_spec hd hD hP hq hroot f hn
  have hs := perfectSplitParameters_spec (n := vsucc n) hd hD hP hq hp.1 hp.2.1
  rw [perfectBranchParameter_succ d X P D q p₀ f hn]
  by_cases hb : value f n = empty
  · rw [hb, perfectBallChild_zero]
    exact hs.left_inside
  · rw [perfectBallChild_nonzero _ hb]
    exact hs.right_inside

/-- **Source:** Jech, Chapter 4, nesting along an entire branch,
pp. 40, 45. **Statement:** Every later closed ball lies in each earlier
closed ball. **Proof:** Natural induction composes successor containment
with open-ball containment in the corresponding closed ball.
**Formalization:** Both indices and their comparison are internal ordinals. -/
theorem perfectBranchParameter_nested {d X P D U q p₀ : V}
    (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (f : V)
    {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f n) ⊆ˢ
      parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f m) := by
  classical
  have hmain : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f n) ⊆ˢ
        parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f m) := by
    intro n hn
    apply natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f n) ⊆ˢ
        parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f m)) _ _ hn
    · intro m _ hm0
      have he := Subset.antisymm hm0 (empty_subset m)
      rw [he]
      exact Subset.refl _
    · intro k hk ih m hm hmk
      by_cases he : m = vsucc k
      · rw [he]
        exact Subset.refl _
      have hmem := (ordinal_natural hm).mem_of_subset_of_ne
        (ordinal_natural (vsucc_mem_omega hk)) hmk he
      have hmk' : m ⊆ˢ k := by
        rcases mem_vsucc.mp hmem with hlt | heq
        · exact (ordinal_natural hk).subset_of_mem hlt
        · rw [heq]
          exact Subset.refl _
      exact Subset.trans
        (perfectBranchParameter_step_inside hd hD hP hq hroot f hk)
        (Subset.trans (metricBall_subset_closed _ _ _ _) (ih m hm hmk'))
  exact hmain n hn m hm hmn

/-- **Source:** Jech, Chapter 4, finite dependence of the binary scheme,
pp. 40, 45. **Statement:** Inputs agreeing below a natural level determine
the same parameter at that level. **Proof:** Natural induction separates
the common parent and the next common bit.
**Formalization:** This statement does not assume the infinite inputs were
chosen simultaneously; the recursion is a fixed function of each input. -/
theorem perfectBranchParameter_prefix (d X P D q p₀ : V) {f g n : V}
    (hn : n ∈ˢ (omega : V))
    (hfg : ∀ i, i ∈ˢ n → value f i = value g i) :
    perfectBranchParameter d X P D q p₀ f n =
      perfectBranchParameter d X P D q p₀ g n := by
  have hmain : ∀ n, n ∈ˢ (omega : V) →
      (∀ i, i ∈ˢ n → value f i = value g i) →
      perfectBranchParameter d X P D q p₀ f n =
        perfectBranchParameter d X P D q p₀ g n := by
    intro n hn
    apply natural_induction (fun n =>
      (∀ i, i ∈ˢ n → value f i = value g i) →
      perfectBranchParameter d X P D q p₀ f n =
        perfectBranchParameter d X P D q p₀ g n) _ _ hn
    · intro _
      rw [perfectBranchParameter_zero, perfectBranchParameter_zero]
    · intro m hm ih hh
      rw [perfectBranchParameter_succ d X P D q p₀ f hm,
        perfectBranchParameter_succ d X P D q p₀ g hm,
        ih (fun i hi => hh i (mem_vsucc.mpr (Or.inl hi))), hh m (self_mem_vsucc m)]
  exact hmain n hn hfg

/-- **Source:** Jech, Chapter 4, the internal binary neighborhood tree,
pp. 40, 45. **Definition:** The tree graph sends each finite binary sequence
to the parameter obtained after reading exactly its domain.
**Rationale:** Makes the entire finite neighborhood scheme an actual set.
**Formalization:** Replacement forms one graph on the proved internal
finite-sequence carrier. -/
noncomputable def perfectBallTree (d X P D q p₀ : V) : V :=
  graph (finiteSequences (vnat 2))
    (fun s => perfectBranchParameter d X P D q p₀ s (dom s))

/-- **Source:** Jech, Chapter 4, well-defined internal neighborhood scheme,
pp. 40, 45. **Statement:** The tree graph is an internal function from all
finite binary sequences to the countable parameter carrier.
**Proof:** Every sequence has a natural domain, so the branch invariant
applies. **Formalization:** No finite-tree data are left as an external
family assumed in the final embedding theorem. -/
theorem perfectBallTree_function {d X P D U q p₀ : V}
    (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) :
    IsFunctionFrom (perfectBallTree d X P D q p₀)
      (finiteSequences (vnat 2)) (metricBallParameters D) := by
  apply graph_isFunctionFrom
  intro s hs
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  rw [hsn.2.1]
  exact (perfectBranchParameter_spec hd hD hP hq hroot s hn).1

/-- **Source:** Jech, Chapter 4, branches through the finite neighborhood
scheme, pp. 40, 45. **Statement:** Evaluating the tree on an infinite
binary sequence's finite prefix gives its branch parameter at that level.
**Proof:** The prefix has the indicated domain and preserves every earlier
coordinate. **Formalization:** Identifies the finite graph and the internal
omega-recursive branch construction exactly. -/
theorem perfectBallTree_prefix (d X P D q p₀ : V) {f n : V}
    (hf : f ∈ˢ (cantorSpace : V)) (hn : n ∈ˢ (omega : V)) :
    value (perfectBallTree d X P D q p₀) (bairePrefix f n) =
      perfectBranchParameter d X P D q p₀ f n := by
  have hpre : bairePrefix f n ∈ˢ finiteSequences (vnat 2 : V) := cantorPrefix_mem hf hn
  rw [perfectBallTree, value_graph_on _ _ hpre, (cantorPrefix_function hf hn).2.1]
  exact perfectBranchParameter_prefix d X P D q p₀ hn
    (fun i hi => bairePrefix_value (cantor_subset_baire f hf) hn hi)

/-!
## One limit for every infinite branch

The center of the ball at level $n$ gives the $n$th value of an actual
internal sequence. Every sufficiently late center lies in any prescribed
earlier closed ball. Two such centers have distance at most twice that
ball's radius. Since the doubled radii tend to zero, the center sequence
is Cauchy. Completeness gives its unique limit, and closedness of each
ball keeps that limit in every ball on the branch.

Although a center may lie outside $P$, the resulting limit lies in $P$.
Indeed, every selected ball meets $P$. A sufficiently small ball on the
branch puts one of those target points inside any given neighborhood of
the limit. Thus the limit belongs to the closure of $P$, which is $P$
itself. The root ball also keeps every limit inside the originally
prescribed open set $U$.

<details class="proof" markdown="1">
<summary>Proof of the branch limit assertions</summary>

For a positive error $e$, choose a dyadic scale below $e$. The parameter
invariant bounds the selected doubled radius by that scale. Nesting puts
all later centers in the corresponding closed ball, and the triangle
inequality bounds all their pairwise distances by its doubled radius.
The general nested-ball completeness theorem therefore gives a limit
in every selected closed ball. The same estimate compares the limit
with a point of $P$ in any one selected open ball, proving closure
membership. Finally, two points lying in every selected closed ball
have distance below every positive error and hence coincide.

This argument chooses no sequence of points of $P$: the recursively
specified centers supply the Cauchy sequence, and a single target-point
witness suffices for each individual neighborhood argument.

</details>
-/

/-- **Source:** Jech, Chapter 4, vanishing diameters in the perfect-set
construction, pp. 40, 45. **Statement:** Along each branch a doubled
radius is smaller than any prescribed positive real.
**Proof:** Combine the dyadic smallness theorem with the parameter invariant.
**Formalization:** Produces an actual natural level for every error. -/
theorem perfectBranchParameter_small {d X P D U q p₀ : V}
    (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (f : V)
    {e : V} (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ n, n ∈ˢ (omega : V) ∧
      RealLT
        (realAdd (pairSecond (perfectBranchParameter d X P D q p₀ f n))
          (pairSecond (perfectBranchParameter d X P D q p₀ f n))) e := by
  obtain ⟨n, hn, hne⟩ := dyadicRadius_small he hep
  exact ⟨n, hn, ((perfectBranchParameter_spec hd hD hP hq hroot f hn).2.2).trans hne⟩

/-- **Source:** Jech, Chapter 4, center sequences of Cantor branches,
pp. 40, 45. **Definition:** The center sequence is the graph on omega
of the first coordinate of each branch parameter.
**Rationale:** Supplies a specified Cauchy sequence without selecting
points of the target set. **Formalization:** Replacement produces an
actual internally indexed sequence. -/
noncomputable def perfectCenterSequence (d X P D q p₀ f : V) : V :=
  graph omega (fun n => pairFirst (perfectBranchParameter d X P D q p₀ f n))

/-- **Source:** Jech, Chapter 4, the point assigned to a binary branch,
pp. 40, 45. **Definition:** The branch point is the unique metric limit
of its specified center sequence.
**Rationale:** Gives the concrete assignment used by the Cantor embedding.
**Formalization:** The following theorem proves convergence before this
totalized limit assignment is used mathematically. -/
noncomputable def perfectBranchPoint (d X P D q p₀ f : V) : V :=
  metricLimit d X (perfectCenterSequence d X P D q p₀ f)

/-- **Source:** Jech, Chapter 4, existence of the branch intersection,
pp. 40, 45. **Statement:** In a complete metric space the center sequence
converges to the branch point, which lies in every selected closed ball.
**Proof:** Apply nested closed-ball completeness with the proved parameter,
nesting, and dyadic bounds. **Formalization:** Both the sequence and its
selected limit are the explicit constructions above. -/
theorem perfectBranchPoint_spec {d X P D U q p₀ : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (f : V) :
    MetricConverges d X (perfectCenterSequence d X P D q p₀ f)
      (perfectBranchPoint d X P D q p₀ f) ∧
    ∀ n, n ∈ˢ (omega : V) →
      perfectBranchPoint d X P D q p₀ f ∈ˢ
        parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f n) := by
  have hp := fun n hn => metricBallParameters_spec
    (perfectBranchParameter_spec hcomplete.1 hD hP hq hroot f (n := n) hn).1
  exact nested_closedMetricBalls_limit hcomplete
    (fun n => pairFirst (perfectBranchParameter d X P D q p₀ f n))
    (fun n => pairSecond (perfectBranchParameter d X P D q p₀ f n))
    (fun n hn => hD.1 _ (hp n hn).1)
    (fun n hn => (hp n hn).2.1)
    (fun n hn => (hp n hn).2.2.1)
    (fun _ hm _ hn hmn => perfectBranchParameter_nested hcomplete.1 hD hP hq hroot f hm hn hmn)
    (fun _ he hep => perfectBranchParameter_small hcomplete.1 hD hP hq hroot f he hep)

/-- **Source:** Jech, Chapter 4, uniqueness of the branch intersection,
pp. 40, 45. **Statement:** A carrier point lying in all the selected
closed balls equals the constructed branch point.
**Proof:** Arbitrarily small common-ball diameter bounds force equality.
**Formalization:** Gives the exact singleton-intersection content of the
source's shrinking-neighborhood argument. -/
theorem perfectBranchPoint_unique {d X P D U q p₀ x : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (f : V) (hx : x ∈ˢ X)
    (hxb : ∀ n, n ∈ˢ (omega : V) →
      x ∈ˢ parameterClosedBall d X (perfectBranchParameter d X P D q p₀ f n)) :
    x = perfectBranchPoint d X P D q p₀ f := by
  have hlim := perfectBranchPoint_spec hcomplete hD hP hq hroot f
  apply nested_closedMetricBalls_unique hcomplete.1
    (fun n => pairFirst (perfectBranchParameter d X P D q p₀ f n))
    (fun n => pairSecond (perfectBranchParameter d X P D q p₀ f n))
    (fun _ hn => hD.1 _ (metricBallParameters_spec
      (perfectBranchParameter_spec hcomplete.1 hD hP hq hroot f hn).1).1)
    (fun _ he hep => perfectBranchParameter_small hcomplete.1 hD hP hq hroot f he hep)
    hx hlim.1.2.1 hxb hlim.2

/-- **Source:** Jech, Chapter 4, target membership of branch limits,
pp. 40, 45. **Statement:** Every branch point belongs to the perfect
target and to the prescribed local open region.
**Proof:** Small selected balls meet the target and converge to the branch
point, so closedness gives target membership; the root gives local membership.
**Formalization:** Centers are allowed outside the target, and no target
point sequence is selected. -/
theorem perfectBranchPoint_mem {d X P D U q p₀ : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (f : V) :
    perfectBranchPoint d X P D q p₀ f ∈ˢ P ∧
      perfectBranchPoint d X P D q p₀ f ∈ˢ U := by
  have hlim := perfectBranchPoint_spec hcomplete hD hP hq hroot f
  constructor
  · have hclosure : perfectBranchPoint d X P D q p₀ f ∈ˢ
        topologicalClosure (metricTopology d X) X P := by
      apply (mem_topologicalClosure (metricTopology_isTopology hcomplete.1)).mpr
      refine ⟨hlim.1.2.1, ?_⟩
      intro W hW hxW
      obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hW).2 _ hxW
      obtain ⟨n, hn, hsmall⟩ := perfectBranchParameter_small hcomplete.1 hD hP hq hroot f he hep
      have hp := perfectBranchParameter_spec hcomplete.1 hD hP hq hroot f hn
      obtain ⟨y, hyP, hyball⟩ := hp.2.1
      refine ⟨y, hball y (mem_metricBall.mpr ⟨hP.2.1.1 y hyP, ?_⟩), hyP⟩
      exact RealLT.of_subset_of_lt (closedMetricBall_pair_bound hcomplete.1
        (hD.1 _ (metricBallParameters_spec hp.1).1) (hlim.2 n hn)
        (metricBall_subset_closed _ _ _ _ y hyball)) hsmall
    rw [closure_eq_of_closed (metricTopology_isTopology hcomplete.1) hP.2.1] at hclosure
    exact hclosure
  · have hzero := hlim.2 empty empty_mem_omega
    rw [perfectBranchParameter_zero] at hzero
    exact hroot.inside _ hzero

/-!
## Distinct branches, nearby branches, and a closed image

Two different binary sequences first differ at some natural coordinate.
They have followed the same neighborhood tree until then, so their next
closed balls are the two disjoint children of one parent. Their limits
therefore cannot coincide. This proves injectivity of the branch map.

Conversely, two branches with a common prefix of length $n$ have their
limits in the same level-$n$ closed ball. Their distance is less than
the $n$th dyadic bound. Prefix cylinders are open in Cantor space, so
this estimate proves continuity.

We have already proved that Cantor space is compact. A continuous
injection from a compact space into a metric space has closed image and
is a homeomorphism onto that image. Applying that theorem finishes the
topological part of the construction: the actual range of the internal
branch graph is the required closed Cantor copy.

<details class="proof" markdown="1">
<summary>Proof of injectivity, continuity, and closedness</summary>

Choose the least differing coordinate of two binary sequences. Leastness
gives agreement at all previous coordinates, and therefore equality of
the parent parameters. The two distinct binary values select opposite
children. Since each limit lies in its child's closed ball, equality of
the limits would put a point in the empty intersection of those balls.

For continuity, fix a neighborhood of one branch limit and choose a
positive-radius ball around that limit inside the neighborhood. Choose
a dyadic scale below this radius. Every binary sequence extending the
corresponding finite prefix has its limit in the same small closed
ball, so its image belongs to the chosen neighborhood. Thus the
preimage is open. Compactness then yields closedness of the image and
continuity of the inverse map onto the image.

</details>
-/

/-- **Source:** Jech, Chapter 4, injectivity of the perfect-set branching
map, Theorem 4.5 and Exercise 4.19, pp. 40, 45.
**Statement:** Equal branch points of binary sequences imply equal sequences.
**Proof:** The least differing bit would put the common limit in two
disjoint child balls. **Formalization:** Leastness uses internal omega;
the proof includes both possible orders of the binary values. -/
theorem perfectBranchPoint_injective {d X P D U q p₀ f g : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀)
    (hf : f ∈ˢ (cantorSpace : V)) (hg : g ∈ˢ (cantorSpace : V))
    (he : perfectBranchPoint d X P D q p₀ f = perfectBranchPoint d X P D q p₀ g) :
    f = g := by
  classical
  apply Classical.byContradiction
  intro hfg
  have hex := baire_points_differ (cantor_subset_baire f hf) (cantor_subset_baire g hg) hfg
  let n := ordinalLeast omega (fun i => value f i ≠ value g i)
  have hleast := ordinalLeast_spec ordinal_omega (fun i => value f i ≠ value g i) hex
  have hn : n ∈ˢ (omega : V) := hleast.1
  have hdiff : value f n ≠ value g n := hleast.2.1
  have hprior : ∀ i, i ∈ˢ n → value f i = value g i := by
    intro i hi
    apply Classical.byContradiction
    intro hneq
    have hiω := ordinal_omega.transitive _ _ hn hi
    have hni := ordinalLeast_subset ordinal_omega (fun j => value f j ≠ value g j) hiω hneq
    exact (ordinal_natural hiω).not_mem_self (hni i hi)
  have hparent := perfectBranchParameter_prefix d X P D q p₀ hn hprior
  have hp := perfectBranchParameter_spec hcomplete.1 hD hP hq hroot f hn
  have hsplit := perfectSplitParameters_spec (n := vsucc n) hcomplete.1 hD hP hq hp.1 hp.2.1
  have hflim := (perfectBranchPoint_spec hcomplete hD hP hq hroot f).2
    (vsucc n) (vsucc_mem_omega hn)
  have hglim := (perfectBranchPoint_spec hcomplete hD hP hq hroot g).2
    (vsucc n) (vsucc_mem_omega hn)
  rw [perfectBranchParameter_succ d X P D q p₀ f hn] at hflim
  rw [perfectBranchParameter_succ d X P D q p₀ g hn, ← hparent] at hglim
  by_cases hfzero : value f n = empty
  · have hgnonzero : value g n ≠ empty := fun hgzero => hdiff (hfzero.trans hgzero.symm)
    rw [hfzero, perfectBallChild_zero] at hflim
    rw [perfectBallChild_nonzero _ hgnonzero] at hglim
    have hboth := mem_inter.mpr ⟨hflim, he.symm ▸ hglim⟩
    exact not_mem_empty _ (hsplit.disjoint ▸ hboth)
  · have hgzero : value g n = empty := by
      rcases mem_two_iff.mp (function_value_mem (mem_cantorSpace.mp hf) hn) with hf0 | hf1
      · exact (hfzero hf0).elim
      · rcases mem_two_iff.mp (function_value_mem (mem_cantorSpace.mp hg) hn) with hg0 | hg1
        · exact hg0
        · exact (hdiff (hf1.trans hg1.symm)).elim
    rw [perfectBallChild_nonzero _ hfzero] at hflim
    rw [hgzero, perfectBallChild_zero] at hglim
    have hboth := mem_inter.mpr ⟨he.symm ▸ hglim, hflim⟩
    exact not_mem_empty _ (hsplit.disjoint ▸ hboth)

/-- **Source:** Jech, Chapter 4, continuity estimate for the Cantor map,
pp. 40, 45. **Statement:** Branches agreeing below level n have limits
at distance less than the nth dyadic bound.
**Proof:** Prefix agreement gives a common closed ball, whose doubled
radius bounds their distance. **Formalization:** The estimate uses the
actual branch assignment and internal natural level. -/
theorem perfectBranchPoint_prefix_close {d X P D U q p₀ f g n : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) (hn : n ∈ˢ (omega : V))
    (hfg : ∀ i, i ∈ˢ n → value f i = value g i) :
    RealLT (metricDistance d (perfectBranchPoint d X P D q p₀ f)
      (perfectBranchPoint d X P D q p₀ g)) (dyadicRadius n) := by
  have hp := perfectBranchParameter_spec hcomplete.1 hD hP hq hroot f hn
  have hflim := (perfectBranchPoint_spec hcomplete hD hP hq hroot f).2 n hn
  have hglim := (perfectBranchPoint_spec hcomplete hD hP hq hroot g).2 n hn
  rw [← perfectBranchParameter_prefix d X P D q p₀ hn hfg] at hglim
  exact RealLT.of_subset_of_lt (closedMetricBall_pair_bound hcomplete.1
    (hD.1 _ (metricBallParameters_spec hp.1).1) hflim hglim) hp.2.2

/-- **Source:** Jech, Chapter 4, the Cantor embedding graph, pp. 40, 45.
**Definition:** The graph maps each infinite binary sequence to its
constructed branch limit. **Rationale:** Makes the embedding an internal
function. **Formalization:** Its domain is the actual binary function
space, not an external sequence type. -/
noncomputable def perfectCantorMap (d X P D q p₀ : V) : V :=
  graph cantorSpace (perfectBranchPoint d X P D q p₀)

/-- **Source:** Jech, Chapter 4, actual injection into a perfect metric
set, pp. 40, 45. **Statement:** The branch graph injects Cantor space
into the ambient metric carrier.
**Proof:** Branch limits belong to the carrier and the branch assignment
is injective. **Formalization:** Supplies the exact internal injection
needed by cardinal and compactness arguments. -/
theorem perfectCantorMap_injection {d X P D U q p₀ : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) :
    IsInjectionFrom (perfectCantorMap d X P D q p₀) cantorSpace X :=
  graph_isInjectionFrom
    (fun f _ => (perfectBranchPoint_spec hcomplete hD hP hq hroot f).1.2.1)
    (fun _ _ hf hg he => perfectBranchPoint_injective hcomplete hD hP hq hroot hf hg he)

/-- **Source:** Jech, Chapter 4, continuity of the perfect-set embedding,
pp. 40, 45. **Statement:** The internal branch map is continuous from
Cantor space to the metric space.
**Proof:** A sufficiently long finite-prefix cylinder maps into a chosen
small metric neighborhood. **Formalization:** Proves openness of every
actual inverse image, using the existing Cantor topology. -/
theorem perfectCantorMap_continuous {d X P D U q p₀ : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) :
    IsContinuousFrom (perfectCantorMap d X P D q p₀) cantorSpace cantorTopology X
      (metricTopology d X) := by
  have hfunction := (perfectCantorMap_injection hcomplete hD hP hq hroot).1
  refine ⟨hfunction, ?_⟩
  intro W hW
  apply cantor_isTopology.open_of_local
  intro f hf
  have hfp := (preimage_mem_iff hfunction).mp hf
  have hfW := hfp.2
  rw [perfectCantorMap, value_graph_on _ _ hfp.1] at hfW
  obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hW).2 _ hfW
  obtain ⟨n, hn, hne⟩ := dyadicRadius_small he hep
  refine ⟨cantorCylinder (bairePrefix f n), cantorCylinder_open (cantorPrefix_mem hfp.1 hn),
    cantorPrefix_self_mem hfp.1, ?_⟩
  intro g hg
  have hgp := mem_cantorCylinder.mp hg
  have hcoords : ∀ i, i ∈ˢ n → value f i = value g i := by
    intro i hi
    have hv := ((function_subset_iff (cantorPrefix_function hfp.1 hn).1
      (mem_cantorSpace.mp hgp.1).1).mp hgp.2).2 i
      ((cantorPrefix_function hfp.1 hn).2.1.symm ▸ hi)
    rw [bairePrefix_value (cantor_subset_baire f hfp.1) hn hi] at hv
    exact hv
  apply (preimage_mem_iff hfunction).mpr
  refine ⟨hgp.1, ?_⟩
  rw [perfectCantorMap, value_graph_on _ _ hgp.1]
  apply hball _ (mem_metricBall.mpr ⟨
    (perfectBranchPoint_spec hcomplete hD hP hq hroot g).1.2.1, ?_⟩)
  exact (perfectBranchPoint_prefix_close hcomplete hD hP hq hroot hn hcoords).trans hne

/-- **Source:** Jech, Chapter 4, exact finite binary-tree recursion,
pp. 40, 45. **Statement:** Appending a binary bit to a finite node selects
the indicated child of that node's parameter.
**Proof:** Appending preserves previous values and supplies the new last
value, so finite dependence and the branch successor equation apply.
**Formalization:** The equation concerns evaluation of the actual finite
tree graph. -/
theorem perfectBallTree_append (d X P D q p₀ : V) {s a : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) (ha : a ∈ˢ (vnat 2 : V)) :
    value (perfectBallTree d X P D q p₀) (sequenceAppend s (dom s) a) =
      perfectBallChild
        (perfectSplitParameters d X P D q (value (perfectBallTree d X P D q p₀) s)
          (vsucc (dom s))) a := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  have hdom : dom s ∈ˢ (omega : V) := hsn.2.1.symm ▸ hn
  have hseq : IsSequence s (dom s) := ⟨ordinal_natural hdom, hsn.1, rfl⟩
  have hprefix := perfectBranchParameter_prefix d X P D q p₀ hdom
    (fun i hi => value_sequenceAppend_of_mem hseq a hi)
  unfold perfectBallTree
  rw [value_graph_on _ _ (binarySequence_append hs ha), value_graph_on _ _ hs,
    (hseq.append a).2.2, perfectBranchParameter_succ d X P D q p₀ _ hdom,
    hprefix, value_sequenceAppend_last hseq a]

/-- **Source:** Jech, Chapter 4, full finite splitting scheme,
pp. 40, 45. **Statement:** Every node of the actual finite binary tree
has two successful children: they meet the target, their closed balls
are disjoint inside its open ball, and they satisfy the next scale.
**Proof:** The exact append equations identify both children with the
canonically successful split. **Formalization:** Verifies the finite-tree
geometry in addition to its equivalent branch formulation. -/
theorem perfectBallTree_children {d X P D U q p₀ s : V}
    (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀)
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    IsPerfectBallSplit d X P D (parameterBall d X (value (perfectBallTree d X P D q p₀) s))
      (dyadicRadius (vsucc (dom s)))
      (value (perfectBallTree d X P D q p₀) (sequenceAppend s (dom s) empty))
      (value (perfectBallTree d X P D q p₀) (sequenceAppend s (dom s) (vsucc empty))) := by
  have hzero : (empty : V) ∈ˢ vnat 2 := mem_two_iff.mpr (Or.inl rfl)
  have hone : vsucc (empty : V) ∈ˢ vnat 2 := mem_two_iff.mpr (Or.inr rfl)
  have hne : vsucc (empty : V) ≠ empty :=
    fun he => not_mem_empty empty (he ▸ self_mem_vsucc empty)
  rw [perfectBallTree_append d X P D q p₀ hs hzero, perfectBallChild_zero,
    perfectBallTree_append d X P D q p₀ hs hone, perfectBallChild_nonzero _ hne]
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  have hp := perfectBranchParameter_spec hd hD hP hq hroot s (hsn.2.1.symm ▸ hn)
  have he : value (perfectBallTree d X P D q p₀) s =
      perfectBranchParameter d X P D q p₀ s (dom s) := value_graph_on _ _ hs
  rw [he]
  exact perfectSplitParameters_spec hd hD hP hq hp.1 hp.2.1

/-- **Source:** Jech, Chapter 4, closed Cantor copy supplied by the
branch graph, pp. 40, 45. **Statement:** The range lies inside the local
target intersection, is ambiently closed, and carries an actual
homeomorphism from Cantor space.
**Proof:** Target membership gives containment; compactness and the proved
continuous injection give the other two conclusions.
**Formalization:** The image is exactly the internal graph's range. -/
theorem perfectCantorMap_closed_copy {d X P D U q p₀ : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hq : IsInjectionFrom q (prod (metricBallParameters D) (metricBallParameters D)) omega)
    (hroot : IsPerfectBallRoot d X P D U p₀) :
    ran (perfectCantorMap d X P D q p₀) ⊆ˢ inter P U ∧
    IsClosed (metricTopology d X) X (ran (perfectCantorMap d X P D q p₀)) ∧
    IsHomeomorphismFrom (perfectCantorMap d X P D q p₀) cantorSpace cantorTopology
      (ran (perfectCantorMap d X P D q p₀))
      (subspaceTopology (metricTopology d X) (ran (perfectCantorMap d X P D q p₀))) := by
  refine ⟨?_, compact_continuous_injection_metric cantor_isTopology cantor_compact hcomplete.1
    (perfectCantorMap_injection hcomplete hD hP hq hroot)
    (perfectCantorMap_continuous hcomplete hD hP hq hroot)⟩
  intro x hx
  rw [perfectCantorMap, ran_graph_eq_image] at hx
  obtain ⟨f, _, rfl⟩ := mem_image.mp hx
  exact mem_inter.mpr (perfectBranchPoint_mem hcomplete hD hP hq hroot f)

/-- **Source:** Jech, Chapter 4, local perfect-set construction for
Theorem 4.5 and Exercise 4.19, pp. 40, 45.
**Statement:** Every open set meeting a nonempty perfect subset of a
complete separable metric space contains a closed Cantor copy inside
that subset. **Proof:** Countability supplies fixed injections coding
the ball parameters and their pairs; least-code root and splitting rules
produce the proved continuous branch injection.
**Formalization:** No scheme or expansion is assumed: the theorem builds
the actual internal copy and its homeomorphism from the stated hypotheses. -/
theorem perfect_metric_local_closed_cantor_copy {d X P U : V}
    (hcomplete : IsCompleteMetric d X)
    (hseparable : IsSeparable (metricTopology d X) X)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hU : U ∈ˢ metricTopology d X) (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ U) :
    ∃ C f, C ⊆ˢ inter P U ∧ IsClosed (metricTopology d X) X C ∧
      IsHomeomorphismFrom f cantorSpace cantorTopology C
        (subspaceTopology (metricTopology d X) C) := by
  obtain ⟨D, hD, hDcount⟩ := hseparable
  have hparams := metricBallParameters_countable hDcount
  obtain ⟨q₀, hq₀⟩ := hparams.cardinalLE
  obtain ⟨q, hq⟩ := (atMostCountable_prod hparams hparams).cardinalLE
  let p₀ := perfectRootParameter d X P D U q₀
  have hroot : IsPerfectBallRoot d X P D U p₀ :=
    perfectRootParameter_spec hcomplete.1 hD hU hmeet hq₀
  exact ⟨ran (perfectCantorMap d X P D q p₀), perfectCantorMap d X P D q p₀,
    perfectCantorMap_closed_copy hcomplete hD hP hq hroot⟩

/-- **Source:** Jech, Chapter 4, local continuum lower bound,
Theorem 4.5 and Exercise 4.8, pp. 40, 45.
**Statement:** Cantor space injects into the intersection of a perfect
metric subset with any open set that meets it.
**Proof:** The constructed closed copy is equinumerous with Cantor space
and is a subset of the intersection.
**Formalization:** The local intersection need not itself be closed. -/
theorem perfect_metric_local_cardinalLE {d X P U : V}
    (hcomplete : IsCompleteMetric d X)
    (hseparable : IsSeparable (metricTopology d X) X)
    (hP : IsPerfectSet (metricTopology d X) X P)
    (hU : U ∈ˢ metricTopology d X) (hmeet : ∃ x, x ∈ˢ P ∧ x ∈ˢ U) :
    CardinalLE cantorSpace (inter P U) := by
  obtain ⟨C, f, hC, _, hf⟩ := perfect_metric_local_closed_cantor_copy
    hcomplete hseparable hP hU hmeet
  exact (show EquinumerousSets cantorSpace C from ⟨f, hf.1⟩).cardinalLE.trans
    (cardinalLE_of_subset hC)

/-!
## Exercise 4.19: A closed Cantor copy in a perfect Polish space

**Statement.** Every nonempty perfect Polish space contains a closed
subspace homeomorphic to Cantor space.

Here “perfect” means that the space has no isolated points, and the
nonempty hypothesis is retained. The given topology need not come
with a specified complete metric. By the definition of Polish, however,
there is a homeomorphism from the space to a complete separable metric
space. Perfectness transfers to that presentation, where the preceding
construction applies. Transporting the resulting continuous Cantor
injection back to the original space finishes the exercise.

<details class="proof" markdown="1">
<summary>Solution to Exercise 4.19</summary>

Let $h:X\longrightarrow Y$ be a homeomorphism with $Y$ carrying a
complete separable metric. The whole carrier $Y$ is nonempty perfect,
because homeomorphisms preserve this property. Apply the local metric
construction with target and open region both equal to $Y$. It produces
a closed subset $C\subseteq Y$ and a homeomorphism from Cantor space
onto $C$. Compose its ambient continuous injection with $h^{-1}$.

The composite is an actual internal continuous injection into $X$.
The space $X$ is Hausdorff because it is homeomorphic to the metric
space $Y$. Compactness of Cantor space therefore makes the composite's
range closed in $X$ and makes the composite a homeomorphism onto that
range. This proves the assertion for the original topology, not merely
for a particular metric presentation.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.19, p. 45.
**Statement:** A nonempty perfect Polish space has an actual closed
subspace homeomorphic to Cantor space.
**Proof:** Transfer perfectness to a complete separable metric
presentation, construct its closed Cantor copy, and compose with the
inverse presentation map; compactness gives the closed image in the
original Hausdorff topology.
**Formalization:** Uses the full homeomorphic definition of Polish and
returns both the internal subset and its internal homeomorphism graph. -/
theorem exercise_4_19 {T X : V} (hpolish : IsPolishSpace T X)
    (hperfect : IsPerfectSet T X X) :
    ∃ C f, IsClosed T X C ∧
      IsHomeomorphismFrom f cantorSpace cantorTopology C (subspaceTopology T C) := by
  classical
  obtain ⟨hT, Y, d, h, hcomplete, hseparable, hh⟩ := hpolish
  have hYperfect := hh.perfect_target hperfect
  have hmeet : ∃ y, y ∈ˢ Y ∧ y ∈ˢ Y := by
    apply Classical.byContradiction
    intro hnone
    exact hYperfect.1 (eq_empty (fun y hy => hnone ⟨y, hy, hy⟩))
  obtain ⟨C, f, _, hC, hf⟩ := perfect_metric_local_closed_cantor_copy
    hcomplete hseparable hYperfect (metricTopology_isTopology hcomplete.1).whole_mem hmeet
  have hfambient := hf.2.1.toAmbient hC.1
  have hfinj : IsInjectionFrom f cantorSpace Y := ⟨hfambient.1, hf.1.2.1⟩
  have hinv := inverse_isBijectionFrom hh.1
  have hhinj : IsInjectionFrom (Jech.Chapter01.inverse h) Y X := ⟨hinv.1, hinv.2.1⟩
  let g := compose (Jech.Chapter01.inverse h) f
  have hginj : IsInjectionFrom g cantorSpace X := hhinj.comp hfinj
  have hgcont : IsContinuousFrom g cantorSpace cantorTopology X T := hh.2.2.comp hfambient
  have hhaus : IsHausdorffSpace T X := hh.symm.hausdorff_target
    (metricTopology_hausdorff hcomplete.1)
  exact ⟨ran g, g, compact_continuous_injection_embedding cantor_isTopology hT
    cantor_compact hhaus hginj hgcont⟩

end Jech.Chapter04
