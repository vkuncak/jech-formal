import Jech.Chapter04.TopologicalCardinals

/-!
# Continuous functions are determined by countable data

## Agreement on a dense set determines every value

Suppose two continuous real-valued functions agree on a dense subset
of their common domain. They agree everywhere. If their values differed
at some point, disjoint real neighborhoods would separate those two
values. Continuity would give two source neighborhoods of the point
whose images lie in the disjoint target neighborhoods. Their
intersection is open and nonempty, so it meets the dense subset. At
that meeting point the two functions would both agree and have values
in disjoint sets, which is impossible.

On the real line we may take the dense subset to be the embedded
rationals. A continuous function is consequently determined by a
countable sequence of real values. This statement concerns uniqueness,
not existence: an arbitrary assignment on the rationals need not
extend continuously to the real line.

<details class="proof" markdown="1">
<summary>Proof of uniqueness from dense data</summary>

Distinct reals have disjoint open interval neighborhoods: choose a
point strictly between them, then one endpoint below the smaller
point and one above the larger point. The two intervals on opposite
sides of the middle point are disjoint. Pull them back by the two
continuous functions. The common source point belongs to the
intersection of the preimages, so density gives a point of the dense
set there. Equal function values at that point contradict disjointness
of the target intervals. Function extensionality then identifies the
two internal graphs.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, real separation used in Exercise 4.1, p.44.
**Statement:** Strictly ordered real points have disjoint open neighborhoods.
**Proof:** Put a middle point between them and choose outside endpoints.
**Formalization:** The neighborhoods are actual open-interval subsets of the real carrier. -/
theorem real_disjoint_neighborhoods_of_lt {x y : V}
    (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) (hxy : RealLT x y) :
    ∃ U W, U ∈ˢ realTopology ∧ W ∈ˢ realTopology ∧ x ∈ˢ U ∧ y ∈ˢ W ∧ DisjointSets U W := by
  obtain ⟨c, hc, hxc, hcy⟩ := real_dense.between hx hy hxy
  obtain ⟨a, ha, hax⟩ := real_noEndpoints.below x hx
  obtain ⟨b, hb, hyb⟩ := real_noEndpoints.above y hy
  have hB := intervals_basis_orderTopology (V := V) real_dense real_noEndpoints
  refine ⟨orderInterval RealLT realSet a c, orderInterval RealLT realSet c b,
    hB.1 _ (mem_intervalBasis.mpr ⟨a, ha, c, hc, rfl⟩),
    hB.1 _ (mem_intervalBasis.mpr ⟨c, hc, b, hb, rfl⟩),
    mem_orderInterval.mpr ⟨hx, hax, hxc⟩, mem_orderInterval.mpr ⟨hy, hcy, hyb⟩, ?_⟩
  intro z hzU hzW
  obtain ⟨hz, _, hzc⟩ := mem_orderInterval.mp hzU
  have hcz := (mem_orderInterval.mp hzW).2.1
  exact real_complete.irrefl hz (real_complete.trans hz hc hz hzc hcz)

/-- **Source:** Jech, Chapter 4, uniqueness of continuous real-valued extensions,
Exercise 4.1, p.44. **Statement:** Continuous real-valued maps agreeing on a dense
source subset are equal. **Proof:** Different values have disjoint open
neighborhoods whose preimages intersect the dense subset, a contradiction.
**Formalization:** Both maps have the same actual source graph domain. -/
theorem continuous_real_ext_on_dense {T X D f g : V} (hT : IsTopologyOn T X)
    (hD : IsTopologicallyDense T X D)
    (hf : IsContinuousFrom f X T realSet realTopology)
    (hg : IsContinuousFrom g X T realSet realTopology)
    (hagree : ∀ d, d ∈ˢ D → value f d = value g d) : f = g := by
  have hnot : ∀ p q, IsContinuousFrom p X T realSet realTopology →
      IsContinuousFrom q X T realSet realTopology →
      (∀ d, d ∈ˢ D → value p d = value q d) →
      ∀ x, x ∈ˢ X → ¬ RealLT (value p x) (value q x) := by
    intro p q hp hq he x hx hlt
    obtain ⟨U, W, hU, hW, hxU, hxW, hdis⟩ :=
      real_disjoint_neighborhoods_of_lt (function_value_mem hp.1 hx) (function_value_mem hq.1 hx) hlt
    let A := inter (inverseImage p U) (inverseImage q W)
    have hA : A ∈ˢ T := hT.inter_mem (hp.2 U hU) (hq.2 W hW)
    have hxA : x ∈ˢ A := mem_inter.mpr
      ⟨(preimage_mem_iff hp.1).mpr ⟨hx, hxU⟩, (preimage_mem_iff hq.1).mpr ⟨hx, hxW⟩⟩
    obtain ⟨d, hdA, hd⟩ := hD.2 A hA (ne_empty_of_mem hxA)
    have hdU := ((preimage_mem_iff hp.1).mp (mem_inter.mp hdA).1).2
    have hdW := ((preimage_mem_iff hq.1).mp (mem_inter.mp hdA).2).2
    exact hdis (value p d) hdU ((he d hd).symm ▸ hdW)
  apply function_ext hf.1.1 hg.1.1 (hf.1.2.1.trans hg.1.2.1.symm)
  intro x hx
  have hxX : x ∈ˢ X := hf.1.2.1 ▸ hx
  rcases real_complete.trichotomy (function_value_mem hf.1 hxX) (function_value_mem hg.1 hxX) with h | h | h
  · exact (hnot f g hf hg hagree x hxX h).elim
  · exact h
  · exact (hnot g f hg hf (fun d hd => (hagree d hd).symm) x hxX h).elim

/-- **Source:** Jech, Chapter 4, Exercise 4.1, p.44.
**Definition:** The continuous-function carrier is the subset of the real function
space consisting of maps continuous for the real interval topology.
**Rationale:** Cardinality counts actual maps satisfying the topological condition.
**Formalization:** Separation bounds this family by the internal function set. -/
noncomputable def continuousRealFunctions : V :=
  sep (functionSet realSet realSet) (fun f => IsContinuousFrom f realSet realTopology realSet realTopology)

/-- **Source:** Jech, Chapter 4, continuous-function family, Exercise 4.1, p.44.
**Statement:** Membership in the continuous-function carrier is exactly continuity
between the two real spaces. **Proof:** Continuity already includes graph typing.
**Formalization:** Removes the redundant function-space clause of Separation. -/
theorem mem_continuousRealFunctions {f : V} :
    f ∈ˢ continuousRealFunctions ↔ IsContinuousFrom f realSet realTopology realSet realTopology := by
  constructor
  · intro hf
    exact (mem_sep.mp hf).2
  · intro hf
    exact mem_sep.mpr ⟨mem_functionSet.mpr hf.1, hf⟩

/-- **Source:** Jech, Chapter 4, constant functions in Exercise 4.1, p.44.
**Statement:** Every real-valued constant graph on the real carrier is continuous.
**Proof:** The preimage of an open set is the whole source if it contains the
constant value, and is empty otherwise.
**Formalization:** Uses the internal graph and checks its exact preimage sets. -/
theorem real_constant_continuous {y : V} (hy : y ∈ˢ realSet) :
    IsContinuousFrom (graph realSet (fun _ => y)) realSet realTopology realSet realTopology := by
  classical
  have hf : IsFunctionFrom (graph (realSet : V) (fun _ => y)) realSet realSet :=
    graph_isFunctionFrom (fun _ _ => hy)
  refine ⟨hf, ?_⟩
  intro U _
  by_cases hyU : y ∈ˢ U
  · have he : inverseImage (graph (realSet : V) (fun _ => y)) U = realSet := by
      apply ext
      intro x
      constructor
      · intro hx
        exact ((preimage_mem_iff hf).mp hx).1
      · intro hx
        apply (preimage_mem_iff hf).mpr
        exact ⟨hx, (value_graph_on realSet (fun _ => y) hx).symm ▸ hyU⟩
    rw [he]
    exact real_topology.whole_mem
  · have he : inverseImage (graph (realSet : V) (fun _ => y)) U = empty := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxR, hv⟩ := (preimage_mem_iff hf).mp hx
        rw [value_graph_on realSet (fun _ => y) hxR] at hv
        exact (hyU hv).elim
      · intro hx
        exact (not_mem_empty x hx).elim
    rw [he]
    exact real_topology.empty_mem

/-!
## Exercise 4.1 — continuous functions versus arbitrary functions

**Statement.** Prove that the set of continuous functions from the
real line to itself has continuum cardinality, while the set of all
real-to-real functions has cardinality $2^{|\mathbb R|}$.

The dense-set uniqueness principle provides the decisive upper bound
for continuous functions. Constants supply the matching lower bound.
Without continuity, the values at irrational arguments are unrestricted,
and the full function-space computation from the preceding section
gives the larger binary power.

<details class="proof" markdown="1">
<summary>Solution</summary>

Restrict each continuous function to the rational image. This operation
is injective by agreement on a dense set. The space of such restrictions
has the size of the space of omega sequences of reals, because the
rational image is countable. That sequence space has continuum size.
Conversely, send each real to its constant function. These functions
are continuous and distinct constants give distinct graphs. Apply
Cantor–Bernstein.

For arbitrary functions, replace the real codomain by binary sequences,
uncurry to a binary function on $\omega\times\mathbb R$, and use
$|\omega\times\mathbb R|=|\mathbb R|$. Characteristic functions then
identify the result with the power set of the real line. Cantor's
theorem makes this size strictly larger than the continuum.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.1, p.44.
**Statement:** The continuous real-function carrier has continuum cardinality.
**Proof:** Rational restriction injects it into a countable real sequence space;
constant graphs give the reverse comparison.
**Formalization:** The restriction assignment is itself internalized as a graph. -/
theorem continuousRealFunctions_equinumerous_reals :
    EquinumerousSets (continuousRealFunctions : V) realSet := by
  apply cantor_bernstein
  · have hcode : CardinalLE (continuousRealFunctions : V) (functionSet rationalRealImage realSet) := by
      refine ⟨graph continuousRealFunctions (fun f => graph rationalRealImage (value f)),
        graph_isInjectionFrom ?_ ?_⟩
      · intro f hf
        exact mem_functionSet.mpr (graph_isFunctionFrom (fun _ hd =>
          function_value_mem (mem_continuousRealFunctions.mp hf).1 (rationalRealImage_dense.1 _ hd)))
      · intro f g hf hg he
        apply continuous_real_ext_on_dense real_topology
          (orderDense_topologicallyDense real_dense real_noEndpoints rationalRealImage_dense)
          (mem_continuousRealFunctions.mp hf) (mem_continuousRealFunctions.mp hg)
        intro d hd
        have h := congrArg (fun F => value F d) he
        simpa only [value_graph_on rationalRealImage _ hd] using h
    exact hcode.trans ((cardinalPower_congr (EquinumerousSets.refl (realSet : V))
      rationalRealImage_countable).trans real_sequences_equinumerous_reals).cardinalLE
  · refine ⟨graph realSet (fun y => graph realSet (fun _ => y)), graph_isInjectionFrom ?_ ?_⟩
    · intro y hy
      exact mem_continuousRealFunctions.mpr (real_constant_continuous hy)
    · intro x y _ _ he
      have h := congrArg (fun F => value F (realZero : V)) he
      simpa only [value_graph_on realSet _ real_zero_one_mem.1] using h

/-- **Source:** Jech, Chapter 4, Exercise 4.1, p.44.
**Statement:** Continuous functions have continuum size and all real functions
have the size of the power set of the continuum.
**Proof:** Combine the continuous restriction/constant comparison with the
proved full function-space exponent identity.
**Formalization:** Packages both requested conclusions without identifying their different carriers. -/
theorem exercise_4_1 : EquinumerousSets (continuousRealFunctions : V) realSet ∧
    EquinumerousSets (functionSet (realSet : V) realSet) (power realSet) :=
  ⟨continuousRealFunctions_equinumerous_reals, real_functions_equinumerous_power_reals⟩

end Jech.Chapter04
