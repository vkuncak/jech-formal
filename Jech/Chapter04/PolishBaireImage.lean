import Jech.Chapter04.PerfectMetricCantor

/-!
# Every nonempty Polish space is a continuous image of Baire space

The assertion on page 44 uses the flexibility of natural-valued
sequences. Binary sequences supported a separated two-child construction
inside a perfect space. Here a node may have countably many children,
and those children must cover its entire open region. No perfectness
assumption is needed, and the resulting map need not be injective.

We retain one at most countable dense subset of the metric space and
the positive rational real radii. A fixed injection assigns natural
codes to their center-radius pairs. Inside a nonempty open region,
call a parameter successful when its closed ball stays inside the
region and its doubled radius is smaller than the specified positive
scale. Every point of the region belongs to such a successful ball,
by the dense-center refinement theorem.

Every natural number must name a child, including unused codes. At a
successful code we use its corresponding parameter; at any other code
we repeat the least-coded successful parameter. This gives an actual
omega-indexed cover, with repetitions allowed. The same rule works
uniformly for every region and every level, so there is no need to
choose a separate enumeration for each node.

<details class="proof" markdown="1">
<summary>Proof of the coded cover construction</summary>

A successful parameter exists because the open region is nonempty.
Injectivity of the fixed coding graph makes its inverse recover the
unique parameter at every occupied code. If a code is unused or its
parameter is unsuccessful, least-code selection supplies a successful
replacement. Conversely, each successful parameter occurs at its own
code. Dense-center refinement at an arbitrary point of the region
therefore puts that point in some enumerated ball. Each enumerated
open ball is contained in its closed ball and hence in the parent
region, proving equality between the union of the cover and the region.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, the continuous Baire-image assertion,
p. 44. **Definition:** Decode a successful natural code, and otherwise
repeat the least-coded successful member.
**Rationale:** Gives a total enumeration with repetitions from one fixed
injection. **Formalization:** The least successful member is specified
by the previously proved internal least-code construction. -/
noncomputable def codedEnumerationValue (q C : V) (Q : V → Prop) (n : V) : V := by
  classical
  exact if ∃ p, p ∈ˢ C ∧ Q p ∧ value q p = n
    then value (Jech.Chapter01.inverse q) n else leastCodedMember q C Q

/-- **Source:** Jech, Chapter 4, countable covers in the Baire-image
construction, p. 44. **Statement:** Every decoded value is a successful
member when the successful predicate is inhabited.
**Proof:** A successful code is inverted exactly; the other case is the
proved least successful member. **Formalization:** The rule remains valid
even for totalized inputs outside omega. -/
theorem codedEnumerationValue_spec {q C n : V} (Q : V → Prop)
    (hq : IsInjectionFrom q C omega) (hne : ∃ p, p ∈ˢ C ∧ Q p) :
    codedEnumerationValue q C Q n ∈ˢ C ∧ Q (codedEnumerationValue q C Q n) := by
  classical
  unfold codedEnumerationValue
  by_cases hn : ∃ p, p ∈ˢ C ∧ Q p ∧ value q p = n
  · rw [ite_eq_left hn]
    obtain ⟨p, hp, hQ, hcode⟩ := hn
    rw [← hcode, bijection_inverse_value hq.toRange hp]
    exact ⟨hp, hQ⟩
  · rw [ite_eq_right hn]
    have h := leastCodedMember_spec hq Q hne
    exact ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 4, coverage by the natural coding scheme,
p. 44. **Statement:** Every successful member is recovered at its own
natural code. **Proof:** Its own witness activates decoding and injection
inversion. **Formalization:** This exact recovery equation drives both
covering and surjectivity later in the construction. -/
theorem codedEnumerationValue_recovers {q C p : V} (Q : V → Prop)
    (hq : IsInjectionFrom q C omega) (hp : p ∈ˢ C) (hQ : Q p) :
    codedEnumerationValue q C Q (value q p) = p := by
  classical
  unfold codedEnumerationValue
  rw [ite_eq_left ⟨p, hp, hQ, rfl⟩, bijection_inverse_value hq.toRange hp]

/-- **Source:** Jech, Chapter 4, controlled neighborhood covers for the
Baire-image theorem, p. 44. **Definition:** A successful parameter has a
center and positive rational radius from the fixed countable carrier,
its closed ball stays inside the given open region, and its doubled
radius is below the prescribed scale.
**Rationale:** These are the geometric invariants needed by every branch.
**Formalization:** No point of the region is selected as part of the data. -/
structure IsMetricBallRefinement (d X D U e p : V) : Prop where
  /-- The parameter has an allowed center and radius. -/
  parameter : p ∈ˢ metricBallParameters D
  /-- The closed child ball remains inside its parent region. -/
  inside : parameterClosedBall d X p ⊆ˢ U
  /-- Its doubled radius satisfies the requested scale. -/
  small : RealLT (realAdd (pairSecond p) (pairSecond p)) e

/-- **Source:** Jech, Chapter 4, the actual covering step in the
Baire-image theorem, p. 44. **Statement:** Every point of an open region
lies in a successful refining ball at any positive real scale.
**Proof:** Apply the dense-center rational-radius refinement theorem.
**Formalization:** Proves coverage point by point before any enumeration
or branch recursion is used. -/
theorem metricBallRefinement_at {d X D U e x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hx : x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ p, IsMetricBallRefinement d X D U e p ∧ x ∈ˢ parameterBall d X p := by
  obtain ⟨p, hp, hxp, hpU, hsmall⟩ := metricBall_parameter_refinement hd hD hU hx he hep
  exact ⟨p, ⟨hp, hpU, hsmall⟩, hxp⟩

/-- **Source:** Jech, Chapter 4, uniformly specified countable covers,
p. 44. **Definition:** The cover value decodes a successful ball parameter
at the supplied code, with the fixed least-code fallback.
**Rationale:** One rule defines all covers at all nodes.
**Formalization:** The successful predicate contains the complete geometric
refinement conditions. -/
noncomputable def metricBallCoverValue (d X D U e q n : V) : V :=
  codedEnumerationValue q (metricBallParameters D) (IsMetricBallRefinement d X D U e) n

/-- **Source:** Jech, Chapter 4, successful cover values, p. 44.
**Statement:** Every cover value is a successful refining parameter when
the parent region is nonempty open.
**Proof:** Refinement at one point proves the successful predicate inhabited;
the total coding rule preserves it.
**Formalization:** All natural and fallback cases are justified. -/
theorem metricBallCoverValue_spec {d X D U e q n : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hne : ∃ x, x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    IsMetricBallRefinement d X D U e (metricBallCoverValue d X D U e q n) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp, _⟩ := metricBallRefinement_at hd hD hU hx he hep
  exact (codedEnumerationValue_spec _ hq ⟨p, hp.parameter, hp⟩).2

/-- **Source:** Jech, Chapter 4, recovering a refining ball by its code,
p. 44. **Statement:** A successful parameter is the cover value at its
own code. **Proof:** Apply the generic successful-code recovery equation.
**Formalization:** The coding graph is the same for all parent regions. -/
theorem metricBallCoverValue_recovers {d X D U e q p : V}
    (hq : IsInjectionFrom q (metricBallParameters D) omega)
    (hp : IsMetricBallRefinement d X D U e p) :
    metricBallCoverValue d X D U e q (value q p) = p :=
  codedEnumerationValue_recovers _ hq hp.parameter hp

/-- **Source:** Jech, Chapter 4, internal omega-indexed neighborhood
covers, p. 44. **Definition:** The cover graph records the parameter
named by each natural code.
**Rationale:** Makes the countably branching cover an actual internal
sequence. **Formalization:** Repetitions fill unused codes. -/
noncomputable def metricBallCover (d X D U e q : V) : V :=
  graph omega (metricBallCoverValue d X D U e q)

/-- **Source:** Jech, Chapter 4, well-defined countable neighborhood
covers, p. 44. **Statement:** The cover graph is an internal omega
sequence of valid ball parameters.
**Proof:** Each coded value satisfies the refinement specification.
**Formalization:** Both the domain and parameter codomain are exact sets. -/
theorem metricBallCover_function {d X D U e q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hne : ∃ x, x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    IsFunctionFrom (metricBallCover d X D U e q) omega (metricBallParameters D) :=
  graph_isFunctionFrom (fun _ _ => (metricBallCoverValue_spec hd hD hU hne he hep hq).parameter)

/-- **Source:** Jech, Chapter 4, covering every target point, p. 44.
**Statement:** Every point of the parent open region lies in a ball
named by some natural code.
**Proof:** Refine at the point and use the parameter's own code.
**Formalization:** Supplies an actual natural index and evaluation of the
internal cover graph. -/
theorem metricBallCover_covers {d X D U e q x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hx : x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ parameterBall d X (value (metricBallCover d X D U e q) n) := by
  obtain ⟨p, hp, hxp⟩ := metricBallRefinement_at hd hD hU hx he hep
  have hn := function_value_mem hq.1 hp.parameter
  refine ⟨value q p, hn, ?_⟩
  rw [metricBallCover, value_graph_on _ _ hn, metricBallCoverValue_recovers hq hp]
  exact hxp

/-- **Source:** Jech, Chapter 4, exact countable union of the cover,
p. 44. **Statement:** The union of the balls in the internal cover is
exactly the parent open region.
**Proof:** Successful balls stay inside the region, and the preceding
coverage theorem supplies the reverse inclusion.
**Formalization:** The ball family is an actual Replacement image of the
internal sequence's range. -/
theorem metricBallCover_union {d X D U e q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hne : ∃ x, x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    sUnion (image (parameterBall d X) (ran (metricBallCover d X D U e q))) = U := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hB
    rw [metricBallCover, ran_graph_eq_image] at hp
    obtain ⟨n, _, rfl⟩ := mem_image.mp hp
    exact (metricBallCoverValue_spec hd hD hU hne he hep hq).inside x
      (metricBall_subset_closed _ _ _ _ x hxB)
  · intro hx
    obtain ⟨n, hn, hxn⟩ := metricBallCover_covers hd hD hU hx he hep hq
    have hf := metricBallCover_function hd hD hU hne he hep hq
    exact mem_sUnion.mpr ⟨_, mem_image.mpr
      ⟨_, value_mem_ran hf.1 (hf.2.1.symm ▸ hn), rfl⟩, hxn⟩

/-!
## Decoding an infinite sequence into a nested branch

The first coordinate chooses a small ball from a cover of the whole
space. The next coordinate chooses a ball from the prescribed cover
of that first ball, and so on. The selected child's closed ball lies
inside its parent's open ball. At level $n$ the doubled radius is
smaller than the $n$th dyadic radius.

A recursion state stores the current natural level and its ball
parameter. The internal omega-recursion theorem forms the state
sequence. The parameter at level $n$ depends only on the first $n+1$
input coordinates. This indexing convention accounts for the first
coordinate having already selected the initial ball.
-/

/-- **Source:** Jech, Chapter 4, initial neighborhood of a decoded Baire
branch, p. 44. **Definition:** The first input coordinate chooses a
small refining ball from the cover of the whole metric carrier.
**Rationale:** A single small root ball would not cover an unbounded
target. **Formalization:** The top-level countable cover is included in
the decoding rule. -/
noncomputable def baireImageRoot (d X D q f : V) : V :=
  metricBallCoverValue d X D X (dyadicRadius empty) q (value f empty)

/-- **Source:** Jech, Chapter 4, successful initial Baire-image
neighborhoods, p. 44. **Statement:** Every initial decoded parameter is
a successful small refinement of the whole carrier.
**Proof:** Apply the coded-cover specification to the nonempty whole
space. **Formalization:** Nonemptiness of the target is explicit. -/
theorem baireImageRoot_spec {d X D q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (f : V) :
    IsMetricBallRefinement d X D X (dyadicRadius empty) (baireImageRoot d X D q f) :=
  metricBallCoverValue_spec hd hD (metricTopology_isTopology hd).whole_mem hX
    (dyadicRadius_mem empty) (dyadicRadius_pos empty) hq

/-- **Source:** Jech, Chapter 4, next neighborhood along a Baire input,
p. 44. **Definition:** Advance the stored level and use the next input
coordinate in the countable cover of the current ball.
**Rationale:** Specifies all successors by one rule.
**Formalization:** The state is an actual ordered pair of level and parameter. -/
noncomputable def baireImageStateStep (d X D q f state : V) : V :=
  let n := pairFirst state
  let p := pairSecond state
  kpair (vsucc n)
    (metricBallCoverValue d X D (parameterBall d X p) (dyadicRadius (vsucc n)) q
      (value f (vsucc n)))

/-- **Source:** Jech, Chapter 4, internal Baire-branch recursion,
p. 44. **Definition:** The state sequence is the internal omega
iteration starting at the selected initial ball.
**Rationale:** Produces the whole branch as a set-coded recursion.
**Formalization:** Every evaluation is at an internal natural index. -/
noncomputable def baireImageState (d X D q f n : V) : V :=
  value (omegaIteration (baireImageStateStep d X D q f)
    (kpair empty (baireImageRoot d X D q f))) n

/-- **Source:** Jech, Chapter 4, initial branch state, p. 44.
**Statement:** The zero state stores zero and the decoded root parameter.
**Proof:** Apply the initial omega-iteration equation.
**Formalization:** An exact internal pair equality. -/
theorem baireImageState_zero (d X D q f : V) :
    baireImageState d X D q f empty = kpair empty (baireImageRoot d X D q f) :=
  omegaIteration_zero _ _

/-- **Source:** Jech, Chapter 4, branch-state recursion, p. 44.
**Statement:** The next natural state applies the specified decoding rule.
**Proof:** Apply the omega-iteration successor equation.
**Formalization:** The natural-index premise is explicit. -/
theorem baireImageState_succ (d X D q f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    baireImageState d X D q f (vsucc n) =
      baireImageStateStep d X D q f (baireImageState d X D q f n) :=
  omegaIteration_succ _ _ hn

/-- **Source:** Jech, Chapter 4, level bookkeeping for the Baire
decoding recursion, p. 44. **Statement:** The stored first coordinate
is exactly the current natural level.
**Proof:** Natural induction decodes the initial and successor pairs.
**Formalization:** Justifies reading precisely the next input coordinate. -/
theorem baireImageState_index (d X D q f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (baireImageState d X D q f n) = n := by
  apply natural_induction (fun n => pairFirst (baireImageState d X D q f n) = n) _ _ hn
  · rw [baireImageState_zero, pairFirst_kpair]
  · intro m hm ih
    rw [baireImageState_succ d X D q f hm, baireImageStateStep, pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 4, decoded neighborhood parameter,
p. 44. **Definition:** The parameter at a level is the second coordinate
of its recursion state.
**Rationale:** Separates the geometric branch data from the stored index.
**Formalization:** The underlying state sequence is internally constructed. -/
noncomputable def baireImageParameter (d X D q f n : V) : V :=
  pairSecond (baireImageState d X D q f n)

/-- **Source:** Jech, Chapter 4, the first ball of a Baire branch,
p. 44. **Statement:** Level zero uses the parameter selected by the
first coordinate. **Proof:** Decode the initial state.
**Formalization:** Keeps the top-level cover visible in the recurrence. -/
theorem baireImageParameter_zero (d X D q f : V) :
    baireImageParameter d X D q f empty = baireImageRoot d X D q f := by
  rw [baireImageParameter, baireImageState_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, exact Baire-branch neighborhood recurrence,
p. 44. **Statement:** The next parameter is the cover value indexed by
the next input coordinate inside the current open ball.
**Proof:** Decode the successor state and its proved index.
**Formalization:** All cover values use the same internal coding graph. -/
theorem baireImageParameter_succ (d X D q f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    baireImageParameter d X D q f (vsucc n) =
      metricBallCoverValue d X D (parameterBall d X (baireImageParameter d X D q f n))
        (dyadicRadius (vsucc n)) q (value f (vsucc n)) := by
  rw [baireImageParameter, baireImageState_succ d X D q f hn, baireImageStateStep,
    pairSecond_kpair, baireImageState_index d X D q f hn]
  rfl

/-- **Source:** Jech, Chapter 4, validity and shrinking scales along
Baire branches, p. 44. **Statement:** Every decoded parameter belongs
to the prescribed countable carrier and has doubled radius below the
current dyadic bound.
**Proof:** Natural induction uses the nonempty open ball about each
valid center as the next parent region.
**Formalization:** The total cover rule makes these invariants hold for
every input set, before specializing to Baire points. -/
theorem baireImageParameter_spec {d X D q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (f : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    baireImageParameter d X D q f n ∈ˢ metricBallParameters D ∧
      RealLT (realAdd (pairSecond (baireImageParameter d X D q f n))
        (pairSecond (baireImageParameter d X D q f n))) (dyadicRadius n) := by
  apply natural_induction (fun n =>
    baireImageParameter d X D q f n ∈ˢ metricBallParameters D ∧
      RealLT (realAdd (pairSecond (baireImageParameter d X D q f n))
        (pairSecond (baireImageParameter d X D q f n))) (dyadicRadius n)) _ _ hn
  · rw [baireImageParameter_zero]
    have hroot := baireImageRoot_spec hd hD hX hq f
    exact ⟨hroot.parameter, hroot.small⟩
  · intro m hm ih
    have hp := metricBallParameters_spec ih.1
    have hc := hD.1 _ hp.1
    have hchild := metricBallCoverValue_spec (n := value f (vsucc m)) hd hD (metricBall_open hd hc hp.2.1)
      ⟨_, metricBall_center hd hc hp.2.2⟩
      (dyadicRadius_mem (vsucc m)) (dyadicRadius_pos (vsucc m)) hq
    rw [baireImageParameter_succ d X D q f hm]
    exact ⟨hchild.parameter, hchild.small⟩

/-- **Source:** Jech, Chapter 4, successful successor refinement on
every decoded branch, p. 44. **Statement:** A successor parameter is a
successful refining ball inside its parent's open ball.
**Proof:** The preceding invariant makes the parent ball nonempty open,
so its coded-cover specification applies.
**Formalization:** Includes exact closed-ball containment and the next
diameter scale. -/
theorem baireImageParameter_step {d X D q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (f : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    IsMetricBallRefinement d X D (parameterBall d X (baireImageParameter d X D q f n))
      (dyadicRadius (vsucc n)) (baireImageParameter d X D q f (vsucc n)) := by
  have hp := metricBallParameters_spec (baireImageParameter_spec hd hD hX hq f hn).1
  have hc := hD.1 _ hp.1
  rw [baireImageParameter_succ d X D q f hn]
  exact metricBallCoverValue_spec hd hD (metricBall_open hd hc hp.2.1)
    ⟨_, metricBall_center hd hc hp.2.2⟩
    (dyadicRadius_mem (vsucc n)) (dyadicRadius_pos (vsucc n)) hq

/-- **Source:** Jech, Chapter 4, nested closed balls in the Baire-image
construction, p. 44. **Statement:** Every later closed ball lies in each
earlier closed ball of the same decoded branch.
**Proof:** Induct on the later natural index and compose the successful
successor containment with open-ball containment in its closed ball.
**Formalization:** The comparison of levels is internal ordinal inclusion. -/
theorem baireImageParameter_nested {d X D q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (f : V)
    {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    parameterClosedBall d X (baireImageParameter d X D q f n) ⊆ˢ
      parameterClosedBall d X (baireImageParameter d X D q f m) := by
  classical
  have hmain : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      parameterClosedBall d X (baireImageParameter d X D q f n) ⊆ˢ
        parameterClosedBall d X (baireImageParameter d X D q f m) := by
    intro n hn
    apply natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n →
      parameterClosedBall d X (baireImageParameter d X D q f n) ⊆ˢ
        parameterClosedBall d X (baireImageParameter d X D q f m)) _ _ hn
    · intro m _ hm0
      rw [Subset.antisymm hm0 (empty_subset m)]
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
      exact Subset.trans (baireImageParameter_step hd hD hX hq f hk).inside
        (Subset.trans (metricBall_subset_closed _ _ _ _) (ih m hm hmk'))
  exact hmain n hn m hm hmn

/-- **Source:** Jech, Chapter 4, finite dependence of Baire decoding,
p. 44. **Statement:** Agreement on the first n plus one coordinates
gives the same level-n parameter.
**Proof:** Natural induction uses the common initial coordinate and then
the next common code. **Formalization:** The successor in the prefix
length records that coordinate zero already selects the initial ball. -/
theorem baireImageParameter_prefix (d X D q : V) {f g n : V}
    (hn : n ∈ˢ (omega : V))
    (hfg : ∀ i, i ∈ˢ vsucc n → value f i = value g i) :
    baireImageParameter d X D q f n = baireImageParameter d X D q g n := by
  have hmain : ∀ n, n ∈ˢ (omega : V) →
      (∀ i, i ∈ˢ vsucc n → value f i = value g i) →
      baireImageParameter d X D q f n = baireImageParameter d X D q g n := by
    intro n hn
    apply natural_induction (fun n =>
      (∀ i, i ∈ˢ vsucc n → value f i = value g i) →
      baireImageParameter d X D q f n = baireImageParameter d X D q g n) _ _ hn
    · intro hh
      rw [baireImageParameter_zero, baireImageParameter_zero]
      unfold baireImageRoot
      rw [hh empty (self_mem_vsucc empty)]
    · intro m hm ih hh
      rw [baireImageParameter_succ d X D q f hm, baireImageParameter_succ d X D q g hm,
        ih (fun i hi => hh i (mem_vsucc.mpr (Or.inl hi))),
        hh (vsucc m) (self_mem_vsucc (vsucc m))]
  exact hmain n hn hfg

/-!
## Limits turn the decoding rule into a continuous map

The centers along a decoded branch form an internal Cauchy sequence.
Indeed, all sufficiently late centers lie in one earlier closed ball,
whose doubled radius bounds their pairwise distances. The dyadic bounds
make these distances arbitrarily small. Completeness supplies a unique
limit in every closed ball of the branch.

Assign that limit to the input sequence. If two inputs agree on their
first $n+1$ coordinates, both limits lie in the same level-$n$ closed
ball, so their distance is below the $n$th dyadic bound. Prefix cylinders
are open in Baire space, and this estimate proves continuity of the
actual internal assignment graph.

<details class="proof" markdown="1">
<summary>Proof of existence, uniqueness, and continuity of branch limits</summary>

The parameter invariant gives a center in the carrier and a positive
real radius at every natural level. Successor containment gives nesting
for all later levels by induction. Given a positive error, choose a
smaller dyadic radius; the corresponding doubled ball radius is smaller
still. The previously proved nested closed-ball theorem therefore
applies to the actual center graph on omega and supplies a limit in
every ball. Two carrier points in all these balls have arbitrarily
small distance and hence agree.

For continuity at an input, choose a positive-radius ball about its
limit inside the desired target neighborhood. A dyadic bound below that
radius determines a finite prefix. Every extension of that prefix has
its limit in the same small closed ball and consequently inside the
desired neighborhood. The preimage is therefore open.

</details>
-/

/-- **Source:** Jech, Chapter 4, shrinking Baire-image branches,
p. 44. **Statement:** Some doubled branch radius is below any prescribed
positive real error. **Proof:** Combine the dyadic smallness theorem
with the parameter invariant.
**Formalization:** Returns an actual internal natural level. -/
theorem baireImageParameter_small {d X D q : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (f : V)
    {e : V} (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ n, n ∈ˢ (omega : V) ∧
      RealLT (realAdd (pairSecond (baireImageParameter d X D q f n))
        (pairSecond (baireImageParameter d X D q f n))) e := by
  obtain ⟨n, hn, hne⟩ := dyadicRadius_small he hep
  exact ⟨n, hn, ((baireImageParameter_spec hd hD hX hq f hn).2).trans hne⟩

/-- **Source:** Jech, Chapter 4, center sequence of a decoded Baire
branch, p. 44. **Definition:** The graph on omega lists the centers of
the decoded parameters.
**Rationale:** This specified sequence will be Cauchy; no auxiliary sequence
of witnesses is chosen. **Formalization:** It is an internal function graph. -/
noncomputable def baireImageCenterSequence (d X D q f : V) : V :=
  graph omega (fun n => pairFirst (baireImageParameter d X D q f n))

/-- **Source:** Jech, Chapter 4, limit assigned to a Baire input,
p. 44. **Definition:** The decoded point is the metric limit of the
specified center sequence.
**Rationale:** Converts the infinite neighborhood branch into a target point.
**Formalization:** The next theorem proves existence and the full
intersection property of this totalized limit assignment. -/
noncomputable def baireImagePoint (d X D q f : V) : V :=
  metricLimit d X (baireImageCenterSequence d X D q f)

/-- **Source:** Jech, Chapter 4, convergence of every decoded branch,
p. 44. **Statement:** The center sequence converges to its decoded point,
and that point belongs to every branch closed ball.
**Proof:** Apply nested closed-ball completeness with the proved invariants.
**Formalization:** Handles all valid Baire inputs through one uniform
internally defined branch assignment. -/
theorem baireImagePoint_spec {d X D q : V} (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (f : V) :
    MetricConverges d X (baireImageCenterSequence d X D q f) (baireImagePoint d X D q f) ∧
      ∀ n, n ∈ˢ (omega : V) →
        baireImagePoint d X D q f ∈ˢ parameterClosedBall d X (baireImageParameter d X D q f n) := by
  have hp := fun n hn => metricBallParameters_spec
    (baireImageParameter_spec hcomplete.1 hD hX hq f (n := n) hn).1
  exact nested_closedMetricBalls_limit hcomplete
    (fun n => pairFirst (baireImageParameter d X D q f n))
    (fun n => pairSecond (baireImageParameter d X D q f n))
    (fun n hn => hD.1 _ (hp n hn).1)
    (fun n hn => (hp n hn).2.1)
    (fun n hn => (hp n hn).2.2.1)
    (fun _ hm _ hn hmn => baireImageParameter_nested hcomplete.1 hD hX hq f hm hn hmn)
    (fun _ he hep => baireImageParameter_small hcomplete.1 hD hX hq f he hep)

/-- **Source:** Jech, Chapter 4, identifying the decoded target point,
p. 44. **Statement:** Any carrier point in all the decoded closed balls
equals the decoded branch limit.
**Proof:** Arbitrarily small common-ball diameter bounds force equality.
**Formalization:** This theorem will identify the limit of the explicitly
constructed input branch for each target point. -/
theorem baireImagePoint_unique {d X D q x : V} (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (f : V) (hx : x ∈ˢ X)
    (hxb : ∀ n, n ∈ˢ (omega : V) →
      x ∈ˢ parameterClosedBall d X (baireImageParameter d X D q f n)) :
    x = baireImagePoint d X D q f := by
  have hlim := baireImagePoint_spec hcomplete hD hX hq f
  exact nested_closedMetricBalls_unique hcomplete.1
    (fun n => pairFirst (baireImageParameter d X D q f n))
    (fun n => pairSecond (baireImageParameter d X D q f n))
    (fun _ hn => hD.1 _ (metricBallParameters_spec
      (baireImageParameter_spec hcomplete.1 hD hX hq f hn).1).1)
    (fun _ he hep => baireImageParameter_small hcomplete.1 hD hX hq f he hep)
    hx hlim.1.2.1 hxb hlim.2

/-- **Source:** Jech, Chapter 4, the finite-prefix continuity estimate,
p. 44. **Statement:** Agreement on the first n plus one coordinates
puts the decoded points at distance below the nth dyadic bound.
**Proof:** Both points lie in the same small closed ball.
**Formalization:** Uses exact prefix dependence of the actual recursion. -/
theorem baireImagePoint_prefix_close {d X D q f g n : V}
    (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (hn : n ∈ˢ (omega : V))
    (hfg : ∀ i, i ∈ˢ vsucc n → value f i = value g i) :
    RealLT (metricDistance d (baireImagePoint d X D q f) (baireImagePoint d X D q g))
      (dyadicRadius n) := by
  have hp := baireImageParameter_spec hcomplete.1 hD hX hq f hn
  have hflim := (baireImagePoint_spec hcomplete hD hX hq f).2 n hn
  have hglim := (baireImagePoint_spec hcomplete hD hX hq g).2 n hn
  rw [← baireImageParameter_prefix d X D q hn hfg] at hglim
  exact RealLT.of_subset_of_lt (closedMetricBall_pair_bound hcomplete.1
    (hD.1 _ (metricBallParameters_spec hp.1).1) hflim hglim) hp.2

/-- **Source:** Jech, Chapter 4, the continuous Baire-image map,
p. 44. **Definition:** The graph sends every Baire input to its decoded
branch limit. **Rationale:** Gives the actual function claimed by the
theorem. **Formalization:** Its domain is the internal natural function
space on omega. -/
noncomputable def baireImageMap (d X D q : V) : V :=
  graph baireSpace (baireImagePoint d X D q)

/-- **Source:** Jech, Chapter 4, the internal branch map is a function,
p. 44. **Statement:** The Baire-image graph is a function from Baire
space to the metric carrier.
**Proof:** Every branch limit belongs to that carrier.
**Formalization:** The exact domain is the whole Baire space. -/
theorem baireImageMap_function {d X D q : V} (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    IsFunctionFrom (baireImageMap d X D q) baireSpace X :=
  graph_isFunctionFrom (fun f _ => (baireImagePoint_spec hcomplete hD hX hq f).1.2.1)

/-- **Source:** Jech, Chapter 4, continuity of the Baire-image map,
p. 44. **Statement:** The internal branch graph is continuous from
Baire space to the metric topology.
**Proof:** Each target neighborhood contains the image of a sufficiently
long input-prefix cylinder.
**Formalization:** Proves openness of every actual inverse image. -/
theorem baireImageMap_continuous {d X D q : V} (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    IsContinuousFrom (baireImageMap d X D q) baireSpace baireTopology X (metricTopology d X) := by
  have hfunction := baireImageMap_function hcomplete hD hX hq
  refine ⟨hfunction, ?_⟩
  intro W hW
  apply baire_isTopology.open_of_local
  intro f hf
  have hfp := (preimage_mem_iff hfunction).mp hf
  have hfW := hfp.2
  rw [baireImageMap, value_graph_on _ _ hfp.1] at hfW
  obtain ⟨e, he, hep, hball⟩ := (mem_metricTopology.mp hW).2 _ hfW
  obtain ⟨n, hn, hne⟩ := dyadicRadius_small he hep
  have hlength := vsucc_mem_omega hn
  refine ⟨baireCylinder (bairePrefix f (vsucc n)),
    baireCylinder_open (bairePrefix_mem hfp.1 hlength), bairePrefix_self_mem hfp.1, ?_⟩
  intro g hg
  have hgp := mem_baireCylinder.mp hg
  have hcoords : ∀ i, i ∈ˢ vsucc n → value f i = value g i := by
    intro i hi
    have hv := ((function_subset_iff (bairePrefix_function hfp.1 hlength).1
      (mem_baireSpace.mp hgp.1).1).mp hgp.2).2 i
      ((bairePrefix_function hfp.1 hlength).2.1.symm ▸ hi)
    rw [bairePrefix_value hfp.1 hlength hi] at hv
    exact hv
  apply (preimage_mem_iff hfunction).mpr
  refine ⟨hgp.1, ?_⟩
  rw [baireImageMap, value_graph_on _ _ hgp.1]
  apply hball _ (mem_metricBall.mpr ⟨(baireImagePoint_spec hcomplete hD hX hq g).1.2.1, ?_⟩)
  exact (baireImagePoint_prefix_close hcomplete hD hX hq hn hcoords).trans hne

/-!
## Constructing an input for each target point

Continuity alone does not show that the map reaches every point. Fix
a target point $x$. In the initial cover, choose the least-coded
successful ball containing $x$. Within that ball choose, by the same
least-code rule, a successful next ball containing $x$, and continue.
Coverage guarantees success at every step.

This is a second specified internal omega recursion, now depending on
the single parameter $x$. Its successive natural parameter codes form
an actual member of Baire space. When the general decoder reads that
code sequence, it recovers the prescribed ball at every level: a
successful parameter is always decoded at its own code. Thus $x$ lies
in every ball of the decoded branch. Uniqueness of the branch
intersection makes its decoded limit exactly $x$.

<details class="proof" markdown="1">
<summary>Proof of surjectivity without an unspecified sequence of choices</summary>

For the initial region and for every later parent ball, refine at $x$
and retain the least successful parameter whose open ball contains $x$.
Induction proves validity and membership of $x$ at every level. Form
the graph on omega of these parameters' natural codes. Its values lie
in omega, so the graph is a Baire input.

An induction compares the two recursions. At zero the decoder recovers
the chosen initial parameter from its code. At a successor, the
induction hypothesis identifies the parent ball; the chosen next
parameter satisfies precisely that parent's refinement predicate, so
successful-code recovery identifies the next ball as well. The fixed
point $x$ therefore belongs to every decoded closed ball. The
shrinking-intersection uniqueness theorem identifies it with the
decoded branch limit. All choices throughout this construction use
the same least-natural-code rule.

</details>
-/

/-- **Source:** Jech, Chapter 4, constructing a preimage of each target
point in the Baire-image theorem, p. 44.
**Definition:** Select the least-coded successful refining parameter
whose open ball contains the specified point.
**Rationale:** Makes the point-dependent branch canonical relative to the
fixed coding graph. **Formalization:** Existence is proved by refinement
at that point, rather than assumed as a countable choice family. -/
noncomputable def pointedBallRefinement (d X D U e q x : V) : V :=
  leastCodedMember q (metricBallParameters D)
    (fun p => IsMetricBallRefinement d X D U e p ∧ x ∈ˢ parameterBall d X p)

/-- **Source:** Jech, Chapter 4, successful pointed refinements,
p. 44. **Statement:** The least-coded pointed refinement satisfies the
geometric conditions and still contains the specified point.
**Proof:** Refinement at that point inhabits the selected predicate.
**Formalization:** Includes every condition needed by the next recursive step. -/
theorem pointedBallRefinement_spec {d X D U e q x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hU : U ∈ˢ metricTopology d X) (hx : x ∈ˢ U)
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    IsMetricBallRefinement d X D U e (pointedBallRefinement d X D U e q x) ∧
      x ∈ˢ parameterBall d X (pointedBallRefinement d X D U e q x) := by
  obtain ⟨p, hp, hxp⟩ := metricBallRefinement_at hd hD hU hx he hep
  exact (leastCodedMember_spec hq
    (fun p => IsMetricBallRefinement d X D U e p ∧ x ∈ˢ parameterBall d X p)
    ⟨p, hp.parameter, hp, hxp⟩).2.1

/-- **Source:** Jech, Chapter 4, initial ball for the preimage branch,
p. 44. **Definition:** The initial pointed parameter refines the whole
carrier at the first dyadic scale.
**Rationale:** Starts a branch that contains the prescribed target point.
**Formalization:** Uses the same parameter carrier and coding graph as decoding. -/
noncomputable def bairePreimageRoot (d X D q x : V) : V :=
  pointedBallRefinement d X D X (dyadicRadius empty) q x

/-- **Source:** Jech, Chapter 4, initial preimage-branch invariants,
p. 44. **Statement:** The initial pointed parameter is successful and
contains its target point.
**Proof:** Refine the whole open carrier at that point.
**Formalization:** Target membership itself supplies nonemptiness. -/
theorem bairePreimageRoot_spec {d X D q x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (hx : x ∈ˢ X) :
    IsMetricBallRefinement d X D X (dyadicRadius empty) (bairePreimageRoot d X D q x) ∧
      x ∈ˢ parameterBall d X (bairePreimageRoot d X D q x) :=
  pointedBallRefinement_spec hd hD (metricTopology_isTopology hd).whole_mem hx
    (dyadicRadius_mem empty) (dyadicRadius_pos empty) hq

/-- **Source:** Jech, Chapter 4, recursive pointed refinement,
p. 44. **Definition:** Advance the stored level and take the least-coded
successful child that still contains the fixed target point.
**Rationale:** Specifies one complete preimage branch for that point.
**Formalization:** The recursion state is an internal ordered pair. -/
noncomputable def bairePreimageStateStep (d X D q x state : V) : V :=
  let n := pairFirst state
  let p := pairSecond state
  kpair (vsucc n)
    (pointedBallRefinement d X D (parameterBall d X p) (dyadicRadius (vsucc n)) q x)

/-- **Source:** Jech, Chapter 4, actual point-dependent branch sequence,
p. 44. **Definition:** The internal omega iteration of the pointed
refinement rule starts from the successful pointed root.
**Rationale:** Replaces an unspecified countable sequence of choices.
**Formalization:** The target point is a fixed parameter of one defined recursion. -/
noncomputable def bairePreimageState (d X D q x n : V) : V :=
  value (omegaIteration (bairePreimageStateStep d X D q x)
    (kpair empty (bairePreimageRoot d X D q x))) n

/-- **Source:** Jech, Chapter 4, initial pointed recursion state,
p. 44. **Statement:** The zero state stores zero and the pointed root.
**Proof:** Apply the omega-iteration initial equation.
**Formalization:** An equality of internal ordered pairs. -/
theorem bairePreimageState_zero (d X D q x : V) :
    bairePreimageState d X D q x empty = kpair empty (bairePreimageRoot d X D q x) :=
  omegaIteration_zero _ _

/-- **Source:** Jech, Chapter 4, successor pointed recursion state,
p. 44. **Statement:** Each successor applies the pointed refinement rule.
**Proof:** Apply the internal omega-iteration successor equation.
**Formalization:** The index is an internal natural. -/
theorem bairePreimageState_succ (d X D q x : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    bairePreimageState d X D q x (vsucc n) =
      bairePreimageStateStep d X D q x (bairePreimageState d X D q x n) :=
  omegaIteration_succ _ _ hn

/-- **Source:** Jech, Chapter 4, pointed-recursion level bookkeeping,
p. 44. **Statement:** The stored first coordinate is the actual level.
**Proof:** Natural induction decodes the ordered-pair recurrence.
**Formalization:** Matches the scales used by the general decoding recursion. -/
theorem bairePreimageState_index (d X D q x : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (bairePreimageState d X D q x n) = n := by
  apply natural_induction (fun n => pairFirst (bairePreimageState d X D q x n) = n) _ _ hn
  · rw [bairePreimageState_zero, pairFirst_kpair]
  · intro m hm ih
    rw [bairePreimageState_succ d X D q x hm, bairePreimageStateStep, pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 4, parameters on the preimage branch,
p. 44. **Definition:** The pointed parameter is the second coordinate
of its internally constructed state.
**Rationale:** These parameters determine the natural code sequence.
**Formalization:** All parameters arise from the single pointed recursion. -/
noncomputable def bairePreimageParameter (d X D q x n : V) : V :=
  pairSecond (bairePreimageState d X D q x n)

/-- **Source:** Jech, Chapter 4, first pointed parameter, p. 44.
**Statement:** The zero-level pointed parameter equals the pointed root.
**Proof:** Decode the initial state.
**Formalization:** The equality will identify the decoder's first successful code. -/
theorem bairePreimageParameter_zero (d X D q x : V) :
    bairePreimageParameter d X D q x empty = bairePreimageRoot d X D q x := by
  rw [bairePreimageParameter, bairePreimageState_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, exact pointed parameter recurrence,
p. 44. **Statement:** The next parameter is the least pointed refinement
inside the current ball at the next scale.
**Proof:** Decode the successor state and its natural index.
**Formalization:** Uses the same parent region and dyadic scale as decoding. -/
theorem bairePreimageParameter_succ (d X D q x : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    bairePreimageParameter d X D q x (vsucc n) =
      pointedBallRefinement d X D (parameterBall d X (bairePreimageParameter d X D q x n))
        (dyadicRadius (vsucc n)) q x := by
  rw [bairePreimageParameter, bairePreimageState_succ d X D q x hn, bairePreimageStateStep,
    pairSecond_kpair, bairePreimageState_index d X D q x hn]
  rfl

/-- **Source:** Jech, Chapter 4, persistence of a target point in its
preimage branch, p. 44. **Statement:** Every pointed parameter is valid,
and its open ball contains the fixed target point.
**Proof:** Natural induction refines each open parent ball at that same
point. **Formalization:** Establishes success of the full point-dependent
recursion without a choice principle. -/
theorem bairePreimageParameter_spec {d X D q x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (hx : x ∈ˢ X)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    bairePreimageParameter d X D q x n ∈ˢ metricBallParameters D ∧
      x ∈ˢ parameterBall d X (bairePreimageParameter d X D q x n) := by
  apply natural_induction (fun n =>
    bairePreimageParameter d X D q x n ∈ˢ metricBallParameters D ∧
      x ∈ˢ parameterBall d X (bairePreimageParameter d X D q x n)) _ _ hn
  · rw [bairePreimageParameter_zero]
    have hroot := bairePreimageRoot_spec hd hD hq hx
    exact ⟨hroot.1.parameter, hroot.2⟩
  · intro m hm ih
    have hp := metricBallParameters_spec ih.1
    have hstep := pointedBallRefinement_spec hd hD
      (metricBall_open hd (hD.1 _ hp.1) hp.2.1) ih.2
      (dyadicRadius_mem (vsucc m)) (dyadicRadius_pos (vsucc m)) hq
    rw [bairePreimageParameter_succ d X D q x hm]
    exact ⟨hstep.1.parameter, hstep.2⟩

/-- **Source:** Jech, Chapter 4, successful pointed successor parameters,
p. 44. **Statement:** Each pointed successor satisfies exactly the
decoder's refinement predicate and contains the fixed point.
**Proof:** Apply pointed refinement to the current valid open ball.
**Formalization:** This exact predicate match is used in the recovery induction. -/
theorem bairePreimageParameter_step {d X D q x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (hx : x ∈ˢ X)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    IsMetricBallRefinement d X D (parameterBall d X (bairePreimageParameter d X D q x n))
      (dyadicRadius (vsucc n)) (bairePreimageParameter d X D q x (vsucc n)) ∧
      x ∈ˢ parameterBall d X (bairePreimageParameter d X D q x (vsucc n)) := by
  have hp := bairePreimageParameter_spec hd hD hq hx hn
  have hps := metricBallParameters_spec hp.1
  rw [bairePreimageParameter_succ d X D q x hn]
  exact pointedBallRefinement_spec hd hD
    (metricBall_open hd (hD.1 _ hps.1) hps.2.1) hp.2
    (dyadicRadius_mem (vsucc n)) (dyadicRadius_pos (vsucc n)) hq

/-- **Source:** Jech, Chapter 4, the explicit Baire preimage of a target
point, p. 44. **Definition:** The graph on omega records the natural
code of each pointed branch parameter.
**Rationale:** Supplies a concrete infinite input for the decoder.
**Formalization:** It is a Replacement graph over internal omega. -/
noncomputable def bairePreimageCode (d X D q x : V) : V :=
  graph omega (fun n => value q (bairePreimageParameter d X D q x n))

/-- **Source:** Jech, Chapter 4, validity of the constructed Baire input,
p. 44. **Statement:** The pointed code graph is an actual member of
Baire space. **Proof:** Every pointed parameter belongs to the coding
graph's domain, so every output code belongs to omega.
**Formalization:** Proves the exact infinite-sequence function-space membership. -/
theorem bairePreimageCode_mem {d X D q x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (hx : x ∈ˢ X) :
    bairePreimageCode d X D q x ∈ˢ (baireSpace : V) :=
  mem_baireSpace.mpr (graph_isFunctionFrom
    (fun _ hn => function_value_mem hq.1 (bairePreimageParameter_spec hd hD hq hx hn).1))

/-- **Source:** Jech, Chapter 4, exact recovery of the constructed input
branch, p. 44. **Statement:** Decoding the pointed code sequence recovers
the pointed parameter at every natural level.
**Proof:** Induct on the level, using successful-code recovery at the root
and at each matched parent region.
**Formalization:** This compares two actual internal recursions, rather
than assuming a branch with the required properties. -/
theorem baireImageParameter_preimage {d X D q x : V} (hd : IsMetricOn d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (hx : x ∈ˢ X)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    baireImageParameter d X D q (bairePreimageCode d X D q x) n =
      bairePreimageParameter d X D q x n := by
  apply natural_induction (fun n =>
    baireImageParameter d X D q (bairePreimageCode d X D q x) n =
      bairePreimageParameter d X D q x n) _ _ hn
  · rw [baireImageParameter_zero, baireImageRoot, bairePreimageCode,
      value_graph_on _ _ empty_mem_omega, bairePreimageParameter_zero]
    exact metricBallCoverValue_recovers hq (bairePreimageRoot_spec hd hD hq hx).1
  · intro m hm ih
    rw [baireImageParameter_succ d X D q _ hm, ih, bairePreimageCode,
      value_graph_on _ _ (vsucc_mem_omega hm)]
    exact metricBallCoverValue_recovers hq (bairePreimageParameter_step hd hD hq hx hm).1

/-- **Source:** Jech, Chapter 4, surjectivity at the level of actual
branch values, p. 44. **Statement:** The constructed Baire input decodes
to its prescribed target point.
**Proof:** Recovery puts the point in every decoded closed ball, whose
intersection has a unique carrier point.
**Formalization:** The preimage is the explicit code graph already proved
to belong to Baire space. -/
theorem baireImagePoint_preimage {d X D q x : V} (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) (hx : x ∈ˢ X) :
    baireImagePoint d X D q (bairePreimageCode d X D q x) = x := by
  symm
  apply baireImagePoint_unique hcomplete hD ⟨x, hx⟩ hq _ hx
  intro n hn
  rw [baireImageParameter_preimage hcomplete.1 hD hq hx hn]
  exact metricBall_subset_closed _ _ _ _ x (bairePreimageParameter_spec hcomplete.1 hD hq hx hn).2

/-- **Source:** Jech, Chapter 4, the actual continuous-image surjection,
p. 44. **Statement:** The internal Baire-image graph maps onto the entire
metric carrier. **Proof:** Every target point has the constructed Baire
preimage with exactly that output.
**Formalization:** Proves equality of the graph's range with the target set. -/
theorem baireImageMap_onto {d X D q : V} (hcomplete : IsCompleteMetric d X)
    (hD : IsTopologicallyDense (metricTopology d X) X D) (hX : ∃ x, x ∈ˢ X)
    (hq : IsInjectionFrom q (metricBallParameters D) omega) :
    IsFunctionOnto (baireImageMap d X D q) baireSpace X := by
  have hfunction := baireImageMap_function hcomplete hD hX hq
  refine ⟨hfunction, Subset.antisymm hfunction.2.2 ?_⟩
  intro x hx
  rw [baireImageMap, ran_graph_eq_image]
  exact mem_image.mpr ⟨bairePreimageCode d X D q x,
    bairePreimageCode_mem hcomplete.1 hD hq hx, (baireImagePoint_preimage hcomplete hD hq hx).symm⟩

/-!
## The continuous-image theorem and its nonempty boundary

**Statement.** Every nonempty Polish space is the continuous image of
Baire space under an actual surjective function.

For a complete separable metric space, separability supplies the single
dense carrier and its countable parameter coding. The preceding
construction gives the desired continuous surjection. For an arbitrary
Polish topology, take the homeomorphic complete metric presentation
provided by the definition and compose the constructed surjection with
the inverse presentation map.

The nonempty hypothesis is necessary under our convention that empty
spaces may be Polish. Baire space contains the constant-zero sequence,
so there is no function from all of Baire space to the empty carrier.
The final equivalence records this precise boundary. It makes explicit
the nonempty-space convention implicit in the abbreviated statement
on page 44; no assertion about an empty continuous image is included.

<details class="proof" markdown="1">
<summary>Proof for metric spaces and for general Polish presentations</summary>

Choose a dense at most countable subset from separability. Its
center-radius parameter carrier is at most countable, so fix one
injection of that carrier into omega. The previously defined branch
graph is continuous by finite-prefix estimates and onto by the
explicit pointed-code construction. These are finite existential
choices of initial data; the entire ensuing recursion uses the fixed
least-code rules.

Now let a homeomorphism present the original nonempty space as a
complete separable metric space. The metric carrier is nonempty by
bijectivity. Construct its Baire surjection, then compose with the
internal inverse homeomorphism. Composition preserves continuity and
surjectivity, giving the required graph on the original carrier.
Conversely, any function from Baire space into a carrier gives a
member of that carrier by evaluating the constant-zero Baire sequence;
its carrier therefore cannot be empty.

</details>
-/

/-- **Source:** Jech, Chapter 4, the continuous-image assertion following
Definition 4.12, p. 44.
**Statement:** Every nonempty complete separable metric space is the
continuous image of Baire space under an internal surjection graph.
**Proof:** Fix a countable dense parameter coding, then apply the proved
continuous branch map and its explicit pointed-code surjectivity theorem.
**Formalization:** Neither a covering scheme nor a family of preimage
branches is assumed; both have been constructed and verified. -/
theorem complete_separable_metric_baire_image {d X : V}
    (hcomplete : IsCompleteMetric d X)
    (hseparable : IsSeparable (metricTopology d X) X) (hne : X ≠ empty) :
    ∃ f, IsFunctionOnto f baireSpace X ∧
      IsContinuousFrom f baireSpace baireTopology X (metricTopology d X) := by
  classical
  have hX : ∃ x, x ∈ˢ X := by
    apply Classical.byContradiction
    intro hnone
    exact hne (eq_empty (fun x hx => hnone ⟨x, hx⟩))
  obtain ⟨D, hD, hDcount⟩ := hseparable
  obtain ⟨q, hq⟩ := (metricBallParameters_countable hDcount).cardinalLE
  exact ⟨baireImageMap d X D q, baireImageMap_onto hcomplete hD hX hq,
    baireImageMap_continuous hcomplete hD hX hq⟩

/-- **Source:** Jech, Chapter 4, every Polish space as a continuous
Baire image, p. 44, with the necessary nonempty boundary made explicit.
**Statement:** Every nonempty Polish space admits an actual continuous
surjection from Baire space.
**Proof:** Use the complete separable metric presentation and compose
its constructed Baire surjection with the inverse presentation map.
**Formalization:** Proves the full homeomorphic definition of Polish,
rather than only the case of a preassigned complete metric. -/
theorem polish_baire_image {T X : V} (hpolish : IsPolishSpace T X) (hne : X ≠ empty) :
    ∃ f, IsFunctionOnto f baireSpace X ∧ IsContinuousFrom f baireSpace baireTopology X T := by
  obtain ⟨_, Y, d, h, hcomplete, hseparable, hh⟩ := hpolish
  have hY : Y ≠ empty := by
    intro hempty
    apply hne
    apply eq_empty
    intro x hx
    exact not_mem_empty (value h x) (hempty ▸ function_value_mem hh.1.1 hx)
  obtain ⟨f, hf, hfc⟩ := complete_separable_metric_baire_image hcomplete hseparable hY
  have hinv := inverse_isBijectionFrom hh.1
  exact ⟨compose (Jech.Chapter01.inverse h) f,
    compose_isFunctionOnto ⟨hinv.1, hinv.2.2⟩ hf, hh.2.2.comp hfc⟩

/-- **Source:** Jech, Chapter 4, the nonempty convention in the
continuous Baire-image assertion, p. 44.
**Statement:** A Polish carrier is the continuous surjective image of
Baire space exactly when it is nonempty.
**Proof:** The forward direction evaluates a constant-zero Baire input;
the reverse direction is the constructed surjection theorem.
**Formalization:** Rules out the empty carrier explicitly even though
empty spaces are permitted by the definition of Polish. -/
theorem polish_baire_image_iff_nonempty {T X : V} (hpolish : IsPolishSpace T X) :
    (∃ f, IsFunctionOnto f baireSpace X ∧ IsContinuousFrom f baireSpace baireTopology X T) ↔
      X ≠ empty := by
  constructor
  · rintro ⟨f, hf, _⟩ hempty
    have hzero : graph omega (fun _ : V => empty) ∈ˢ (baireSpace : V) :=
      mem_baireSpace.mpr (graph_isFunctionFrom (fun _ _ => empty_mem_omega))
    exact not_mem_empty _ (hempty ▸ function_value_mem hf.1 hzero)
  · exact polish_baire_image hpolish

end Jech.Chapter04
