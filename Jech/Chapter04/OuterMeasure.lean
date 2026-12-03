import Jech.Chapter04.SeriesApproximation
import Jech.Chapter04.MeasureChoice

/-!
# Outer measure from countable covers

The source assumes basic Lebesgue theory before introducing Borel
sets and later the product probability on Baire space. We supply a
construction rather than assuming a measure with the required values.
The same general cover construction will serve both examples.

Fix a carrier $X$, a set $C$ of cover codes, an internal map assigning
a subset of $X$ to every code, and an internal nonnegative extended
cost map on $C$. A cover is an actual omega-sequence of codes. It covers
$A$ when the union of its coded sets includes $A$. Its cost is the
nonnegative series of its individual costs. The outer measure of
$A$ is the infimum of all such cover costs. The empty infimum is
infinity, so this definition also handles sets admitting no cover.

We require one code for the empty set with cost zero. Repeating it
gives a zero-cost cover of the empty set and permits padding finite
covers. Larger sets have fewer available covers, so their infima
cannot be smaller.

The significant step is countable subadditivity. If the sum of the
individual outer measures is finite, choose for its n-th set a cover
within a positive dyadic error of its infimum. The explicit countable
choice hypothesis selects these cover graphs simultaneously. An
internal bijection between omega and its square flattens them to one
cover. The proved double-series identity bounds its cost by the sum
of the outer measures plus the total error budget. Letting that
arbitrary positive budget decrease removes the error. When the sum
of outer measures is infinite, the desired bound is immediate.

<details class="proof" markdown="1">
<summary>Why the countable choice premise occurs here</summary>

Each near-optimal cover exists by the infimum approximation theorem.
Its possible values lie in the one fixed internal set of functions
from omega to the cover-code carrier. Countable choice is applied
precisely to these nonempty fibres. All later choices are specified
transformations: form the cost array, flatten along one supplied
pairing bijection, and take its union. The proof does not call the
ambient global set selector or import a later Choice chapter.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, measure-theory prerequisites on p. 42
and product-measure construction on p. 44.
**Definition:** An outer measure is an actual function on the power set,
zero at the empty set, monotone, and countably subadditive for internal
omega-sequences of subsets.
**Rationale:** These are the exact hypotheses of the subsequent
Carathéodory measurable-set construction.
**Formalization:** Values lie in the constructed internal extended
nonnegative carrier; no external measure type replaces the graph. -/
structure IsOuterMeasure (m X : V) : Prop where
  function : IsFunctionFrom m (power X) ennrealSet
  empty_eq : value m empty = realZero
  monotone : ∀ A B, A ⊆ˢ X → B ⊆ˢ X → A ⊆ˢ B → value m A ⊆ˢ value m B
  countable_subadd : ∀ F, IsFunctionFrom F omega (power X) →
    value m (sUnion (ran F)) ⊆ˢ ennSum (graph omega (fun n => value m (value F n)))

/-- **Source:** Jech, Chapter 4, union of an indexed cover, pp. 42, 44.
**Definition:** The cover union is the union of the coded set at every
natural position of the cover graph.
**Rationale:** Defines coverage without requiring the covered set itself
to be a generator.
**Formalization:** The family is a Replacement image of internal omega. -/
noncomputable def coverUnion (U f : V) : V :=
  sUnion (image (fun n => value U (value f n)) omega)

/-- **Source:** Jech, Chapter 4, membership in an indexed cover,
pp. 42, 44. **Statement:** A point is covered exactly when it lies in
the coded set at some natural position.
**Proof:** Unpack union and image membership.
**Formalization:** The witnessing index belongs to internal omega. -/
theorem mem_coverUnion {U f x : V} :
    x ∈ˢ coverUnion U f ↔ ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ value U (value f n) := by
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact ⟨n, hn, hxA⟩
  · rintro ⟨n, hn, hx⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 4, internal families of countable covers,
pp. 42, 44. **Definition:** Separate from the actual function set those
omega-sequences of codes whose coded union includes A.
**Rationale:** Bounds the cover family, allowing its costs and infimum
to be formed internally.
**Formalization:** Arbitrary predicates are used only in the established
semantic Separation operation on a specified set. -/
noncomputable def outerCovers (U C A : V) : V :=
  sep (functionSet omega C) (fun f => A ⊆ˢ coverUnion U f)

/-- **Source:** Jech, Chapter 4, cover-family specification, pp. 42, 44.
**Statement:** A cover-family member is exactly a code sequence with
the required covering inclusion.
**Proof:** Unpack bounded Separation and the function-set predicate.
**Formalization:** Both graph validity and actual coverage are explicit. -/
theorem mem_outerCovers {U C A f : V} :
    f ∈ˢ outerCovers U C A ↔ IsFunctionFrom f omega C ∧ A ⊆ˢ coverUnion U f := by
  simp only [outerCovers, mem_sep, mem_functionSet]

/-- **Source:** Jech, Chapter 4, total cover cost, pp. 42, 44.
**Definition:** Sum the code cost at every natural position of a cover.
**Rationale:** Repeated codes contribute repeatedly, as in a cover sum.
**Formalization:** The summands form an actual omega-domain graph. -/
noncomputable def coverCost (c f : V) : V :=
  ennSum (graph omega (fun n => value c (value f n)))

/-- **Source:** Jech, Chapter 4, validity of total cover costs,
pp. 42, 44. **Statement:** A valid code-cost map and code sequence give
a valid extended nonnegative cover cost.
**Proof:** Each evaluated code cost belongs to the extended carrier;
apply closure of nonnegative series.
**Formalization:** Infinite cover costs are permitted. -/
theorem coverCost_mem {c f C : V} (hc : IsFunctionFrom c C ennrealSet)
    (hf : IsFunctionFrom f omega C) : coverCost c f ∈ˢ (ennrealSet : V) :=
  ennSum_mem (graph_isFunctionFrom (fun _ hn =>
    function_value_mem hc (function_value_mem hf hn)))

/-- **Source:** Jech, Chapter 4, outer-cover infimum, pp. 42, 44.
**Definition:** The outer value of A is the infimum of the costs of
all actual countable code covers of A.
**Rationale:** Gives infinity to an uncovered set and includes finite
covers after zero-cost padding.
**Formalization:** The infimum family is a Replacement image of a bounded
set of actual cover graphs. -/
noncomputable def coverOuterValue (U c C A : V) : V :=
  ennInf (image (coverCost c) (outerCovers U C A))

/-- **Source:** Jech, Chapter 4, internal outer-measure graph,
pp. 42, 44. **Definition:** Assign the constructed outer-cover value
to every member of the power set of X.
**Rationale:** The principal measure artifact is a set-coded map.
**Formalization:** This graph has a proved exact domain and value carrier. -/
noncomputable def coverOuterMeasure (U c C X : V) : V :=
  graph (power X) (coverOuterValue U c C)

/-- **Source:** Jech, Chapter 4, validity of outer-cover costs,
pp. 42, 44. **Statement:** Every member of the cover-cost family is a
valid extended nonnegative value.
**Proof:** Decode the cover and use its code-sequence validity.
**Formalization:** Supplies the family-bound hypothesis for infimum laws. -/
theorem coverCosts_subset {U c C A : V} (hc : IsFunctionFrom c C ennrealSet) :
    image (coverCost c) (outerCovers U C A) ⊆ˢ (ennrealSet : V) := by
  intro y hy
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
  exact coverCost_mem hc (mem_outerCovers.mp hf).1

/-- **Source:** Jech, Chapter 4, outer-value membership, pp. 42, 44.
**Statement:** Every outer-cover value is extended nonnegative.
**Proof:** Apply existence of the bounded extended infimum.
**Formalization:** Valid even when the cover family is empty. -/
theorem coverOuterValue_mem (U c C A : V) :
    coverOuterValue U c C A ∈ˢ (ennrealSet : V) := ennInf_mem _

/-- **Source:** Jech, Chapter 4, validity of the outer-measure graph,
pp. 42, 44. **Statement:** The constructed graph is a function from
the whole power set to the extended nonnegative carrier.
**Proof:** Every assigned infimum belongs to that carrier.
**Formalization:** Establishes the actual internal measure-map interface. -/
theorem coverOuterMeasure_function (U c C X : V) :
    IsFunctionFrom (coverOuterMeasure U c C X) (power X) ennrealSet :=
  graph_isFunctionFrom (fun A _ => coverOuterValue_mem U c C A)

/-- **Source:** Jech, Chapter 4, outer-cover upper bounds, pp. 42, 44.
**Statement:** The outer value is at most the cost of any valid cover.
**Proof:** The cover cost belongs to the infimum's family.
**Formalization:** Cover validity and coverage are supplied together. -/
theorem coverOuterValue_le_cover {U c C A f : V}
    (hc : IsFunctionFrom c C ennrealSet) (hf : f ∈ˢ outerCovers U C A) :
    coverOuterValue U c C A ⊆ˢ coverCost c f :=
  ennInf_subset (coverCosts_subset hc) (mem_image.mpr ⟨f, hf, rfl⟩)

/-- **Source:** Jech, Chapter 4, monotonicity of outer cover values,
pp. 42, 44. **Statement:** A subset has no larger outer value.
**Proof:** Every cover of the larger set covers the smaller one;
the resulting larger cost family has smaller infimum.
**Formalization:** No common ambient carrier is needed for this inclusion law. -/
theorem coverOuterValue_mono {U c C A B : V}
    (hc : IsFunctionFrom c C ennrealSet) (hAB : A ⊆ˢ B) :
    coverOuterValue U c C A ⊆ˢ coverOuterValue U c C B := by
  apply ennInf_antitone (coverCosts_subset hc)
  intro y hy
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
  have h := mem_outerCovers.mp hf
  exact mem_image.mpr ⟨f, mem_outerCovers.mpr ⟨h.1, Subset.trans hAB h.2⟩, rfl⟩

/-- **Source:** Jech, Chapter 4, zero outer value of the empty set,
pp. 42, 44. **Statement:** A zero-cost code gives a zero-cost constant
cover of the empty set, whose outer value is consequently zero.
**Proof:** All constant-cover terms are zero; compare its cost with
the nonnegative infimum.
**Formalization:** The empty set is covered regardless of the coded subset,
so only code membership and zero cost are required for this lemma. -/
theorem coverOuterValue_empty {U c C z : V} (hc : IsFunctionFrom c C ennrealSet)
    (hz : z ∈ˢ C) (hz0 : value c z = realZero) : coverOuterValue U c C empty = realZero := by
  let f : V := graph omega (fun _ => z)
  have hf : IsFunctionFrom f omega C := graph_isFunctionFrom (fun _ _ => hz)
  have hcost : coverCost c f = (realZero : V) := by
    apply (ennSum_eq_zero_iff (graph_isFunctionFrom (fun _ hn =>
      function_value_mem hc (function_value_mem hf hn)))).mpr
    intro n hn
    rw [value_graph_on _ _ hn]
    have hv : value f n = z := value_graph_on _ _ hn
    rw [hv, hz0]
  apply Subset.antisymm
  · have h := coverOuterValue_le_cover (U := U) hc (mem_outerCovers.mpr ⟨hf, empty_subset _⟩)
    rw [hcost] at h
    exact h
  · exact enn_nonnegative (coverOuterValue_mem U c C empty)

/-- **Source:** Jech, Chapter 4, bounded coded cover unions,
pp. 42, 44. **Statement:** If every code denotes a subset of X, every
valid code-sequence union is also a subset of X.
**Proof:** Every covered point lies in one coded subset of X.
**Formalization:** Verifies the interpretation graph's actual carrier bound. -/
theorem coverUnion_subset {U C X f : V} (hU : IsFunctionFrom U C (power X))
    (hf : IsFunctionFrom f omega C) : coverUnion U f ⊆ˢ X := by
  intro x hx
  obtain ⟨n, hn, hx⟩ := mem_coverUnion.mp hx
  exact mem_power.mp (function_value_mem hU (function_value_mem hf hn)) x hx

/-- **Source:** Jech, Chapter 4, near-optimal covers, pp. 42, 44.
**Statement:** A finite outer value admits a cover whose cost is
strictly below it plus any positive finite error.
**Proof:** Apply the proved approximation theorem for the infimum of
the bounded cost family and decode its image witness.
**Formalization:** This selects just one witness; no CountableChoice
premise is needed until such witnesses are selected simultaneously. -/
theorem coverOuterValue_approx {U c C A e : V} (hc : IsFunctionFrom c C ennrealSet)
    (hfinite : coverOuterValue U c C A ∈ˢ (realSet : V))
    (he : e ∈ˢ (realSet : V)) (hep : RealLT realZero e) :
    ∃ f, f ∈ˢ outerCovers U C A ∧ CutLT (coverCost c f) (ennAdd (coverOuterValue U c C A) e) := by
  obtain ⟨a, ha, hlt⟩ := ennInf_approx (coverCosts_subset hc) hfinite he hep
  obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
  exact ⟨f, hf, hlt⟩

/-- **Source:** Jech, Chapter 4, natural pair coordinates in countable
cover flattening, pp. 42, 44. **Statement:** A member of omega squared
has natural coordinates and reconstructs as their ordered pair.
**Proof:** Decode its Cartesian-product membership witness.
**Formalization:** This excludes malformed set codes from the flattening argument. -/
theorem omegaPair_coordinates {p : V} (hp : p ∈ˢ prod (omega : V) omega) :
    pairFirst p ∈ˢ (omega : V) ∧ pairSecond p ∈ˢ (omega : V) ∧
      p = kpair (pairFirst p) (pairSecond p) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hp
  simpa only [pairFirst_kpair, pairSecond_kpair] using
    (show i ∈ˢ (omega : V) ∧ j ∈ˢ (omega : V) ∧ kpair i j = kpair i j from ⟨hi, hj, rfl⟩)

/-- **Source:** Jech, Chapter 4, flattening a countable family of
countable covers, pp. 42, 44. **Definition:** Read the first and second
coordinates of the supplied pair enumeration as the row and position
of a code in the family of cover graphs.
**Rationale:** Gives one explicit cover sequence for the full family.
**Formalization:** The output is an actual internal omega graph. -/
noncomputable def flattenCovers (G p : V) : V :=
  graph omega (fun n => value (value G (pairFirst (value p n))) (pairSecond (value p n)))

/-- **Source:** Jech, Chapter 4, validity of the flattened cover,
pp. 42, 44. **Statement:** Flattening a code-sequence family along a
map into omega squared gives a valid code sequence.
**Proof:** Both decoded coordinates are natural, so each of the two
internal function evaluations lies in its required codomain.
**Formalization:** Bijection is unnecessary for validity alone. -/
theorem flattenCovers_function {G p C : V}
    (hG : IsFunctionFrom G omega (functionSet omega C))
    (hp : IsFunctionFrom p omega (prod omega omega)) :
    IsFunctionFrom (flattenCovers G p) omega C := by
  apply graph_isFunctionFrom
  intro n hn
  have hc := omegaPair_coordinates (function_value_mem hp hn)
  exact function_value_mem (mem_functionSet.mp (function_value_mem hG hc.1)) hc.2.1

/-- **Source:** Jech, Chapter 4, exact coverage after flattening,
pp. 42, 44. **Statement:** The flattened cover union equals the union
of all original row cover unions.
**Proof:** Decode a flattened position to its row and column; conversely
use the surjectivity of the pair enumeration on any specified row-column pair.
**Formalization:** This is an exact equality of internal sets, not just
a cardinality or enumeration assertion. -/
theorem coverUnion_flatten {G p U : V}
    (hp : IsBijectionFrom p omega (prod omega omega)) :
    coverUnion U (flattenCovers G p) = sUnion (image (fun i => coverUnion U (value G i)) omega) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, hx⟩ := mem_coverUnion.mp hx
    have hc := omegaPair_coordinates (function_value_mem hp.1 hn)
    have hv : value (flattenCovers G p) n =
        value (value G (pairFirst (value p n))) (pairSecond (value p n)) := value_graph_on _ _ hn
    rw [hv] at hx
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨pairFirst (value p n), hc.1, rfl⟩,
      mem_coverUnion.mpr ⟨pairSecond (value p n), hc.2.1, hx⟩⟩
  · intro hx
    obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    obtain ⟨j, hj, hx⟩ := mem_coverUnion.mp hx
    obtain ⟨n, hn, he⟩ := surjection_value_surjective ⟨hp.1, hp.2.2⟩ (kpair_mem_prod.mpr ⟨hi, hj⟩)
    apply mem_coverUnion.mpr
    refine ⟨n, hn, ?_⟩
    have hv : value (flattenCovers G p) n =
        value (value G (pairFirst (value p n))) (pairSecond (value p n)) := value_graph_on _ _ hn
    rw [hv, he, pairFirst_kpair, pairSecond_kpair]
    exact hx

/-- **Source:** Jech, Chapter 4, exact cost after flattening,
pp. 42, 44. **Statement:** The flattened cover's cost is exactly the
sum of the costs of the original covers.
**Proof:** Form the actual cost array, identify its row and flattened
sequences, and apply the proved nonnegative double-series identity.
**Formalization:** Infinite costs are included; no unproved interchange
of infinite sums is assumed. -/
theorem coverCost_flatten {G p c C : V} (hc : IsFunctionFrom c C ennrealSet)
    (hG : IsFunctionFrom G omega (functionSet omega C))
    (hp : IsBijectionFrom p omega (prod omega omega)) :
    coverCost c (flattenCovers G p) = ennSum (graph omega (fun i => coverCost c (value G i))) := by
  let a : V := graph (prod omega omega)
    (fun z => value c (value (value G (pairFirst z)) (pairSecond z)))
  have ha : IsFunctionFrom a (prod omega omega) ennrealSet := by
    apply graph_isFunctionFrom
    intro z hz
    have hcoord := omegaPair_coordinates hz
    exact function_value_mem hc
      (function_value_mem (mem_functionSet.mp (function_value_mem hG hcoord.1)) hcoord.2.1)
  have hflat := flattenCovers_function hG hp.1
  have hcost : coverCost c (flattenCovers G p) = ennSum (ennFlatten a p) := by
    apply ennSum_congr (graph_isFunctionFrom (fun _ hn =>
      function_value_mem hc (function_value_mem hflat hn))) (ennFlatten_function ha hp.1)
    intro n hn
    rw [value_graph_on _ _ hn]
    have hvf : value (flattenCovers G p) n =
        value (value G (pairFirst (value p n))) (pairSecond (value p n)) := value_graph_on _ _ hn
    have hv : value (ennFlatten a p) n = value a (value p n) := value_graph_on _ _ hn
    have hva : value a (value p n) =
        value c (value (value G (pairFirst (value p n))) (pairSecond (value p n))) :=
      value_graph_on _ _ (function_value_mem hp.1 hn)
    rw [hvf, hv, hva]
  have hrow : ∀ i, i ∈ˢ (omega : V) → ennSum (ennRow a i) = coverCost c (value G i) := by
    intro i hi
    have hGi := mem_functionSet.mp (function_value_mem hG hi)
    apply ennSum_congr (ennRow_function ha hi)
      (graph_isFunctionFrom (fun _ hj => function_value_mem hc (function_value_mem hGi hj)))
    intro j hj
    have hvr : value (ennRow a i) j = value a (kpair i j) := value_graph_on _ _ hj
    have hva : value a (kpair i j) =
        value c (value (value G (pairFirst (kpair i j))) (pairSecond (kpair i j))) :=
      value_graph_on _ _ (kpair_mem_prod.mpr ⟨hi, hj⟩)
    rw [hvr, hva, pairFirst_kpair, pairSecond_kpair, value_graph_on _ _ hj]
  rw [hcost, ← ennSum_double ha hp]
  apply ennSum_congr (graph_isFunctionFrom (fun i hi => ennSum_mem (ennRow_function ha hi)))
    (graph_isFunctionFrom (fun i hi => coverCost_mem hc (mem_functionSet.mp (function_value_mem hG hi))))
  intro i hi
  rw [value_graph_on _ _ hi, value_graph_on _ _ hi]
  exact hrow i hi

/-!
## Countable subadditivity

All the ingredients can now be assembled. The family of possible
near-optimal covers is bounded by the one internal function set
$C^\omega$. The selected family is therefore an internal graph, not
an unrecorded external sequence. Its flattened union covers the union
of the original sets, and its cost has already been identified with
the sum of its row costs.

<details class="proof" markdown="1">
<summary>Proof of countable subadditivity of the constructed outer value</summary>

Write $b$ for the sum of the individual outer values. If $b$ is
infinite there is nothing to prove. Otherwise each individual value
is finite, because it is bounded by this nonnegative series. Fix any
positive real error budget. Give the n-th set its positive scaled
dyadic error, and apply countable choice to choose a cover within
that error of the infimum. Flatten the selected covers using an
internal bijection of omega with omega squared. Its cost is the sum
of the selected cover costs, hence at most $b$ plus the sum of the
errors, and thus at most $b$ plus the original budget. The outer value
of the union is no larger than the cost of this cover. Since this
holds for every positive budget, removal of arbitrary error gives
the desired inequality.

</details>
-/

/-- **Source:** Jech, Chapter 4, countable subadditivity in the
Lebesgue and product-measure constructions, pp. 42, 44.
**Statement:** Under the explicit countable-choice hypothesis, the
outer-cover value of an internal countable union is at most the sum
of its members' outer-cover values.
**Proof:** Choose near-optimal covers with a summable positive error
budget, flatten their actual graphs, use the proved double-series
cost identity, and remove the arbitrary error.
**Formalization:** Covers are chosen from the bounded internal carrier
of omega-to-code graphs; the infinite-bound case is handled separately.
**Axiom note:** CountableChoice is an explicit argument used exactly
for simultaneous near-optimal-cover selection. No global selector or
later Choice chapter is imported. -/
theorem coverOuterValue_countable_subadd {U c C X F : V}
    (hc : IsFunctionFrom c C ennrealSet) (hCC : CountableChoice V)
    (hF : IsFunctionFrom F omega (power X)) :
    coverOuterValue U c C (sUnion (ran F)) ⊆ˢ
      ennSum (graph omega (fun n => coverOuterValue U c C (value F n))) := by
  classical
  let s : V := graph omega (fun n => coverOuterValue U c C (value F n))
  have hs : IsFunctionFrom s omega ennrealSet :=
    graph_isFunctionFrom (fun n _ => coverOuterValue_mem U c C (value F n))
  change coverOuterValue U c C (sUnion (ran F)) ⊆ˢ ennSum s
  by_cases htop : ennSum s = ennTop
  · rw [htop]
    exact enn_subset_top (coverOuterValue_mem U c C (sUnion (ran F)))
  have hsumR := (enn_finite_of_ne_top (ennSum_mem hs) htop).1
  have hfinite : ∀ n, n ∈ˢ (omega : V) → coverOuterValue U c C (value F n) ∈ˢ (realSet : V) := by
    intro n hn
    have h := ennSum_term_subset hs hn
    have hv : value s n = coverOuterValue U c C (value F n) := value_graph_on _ _ hn
    rw [hv] at h
    exact enn_finite_of_subset_real (coverOuterValue_mem U c C (value F n)) hsumR h
  apply enn_subset_of_forall_pos_add (coverOuterValue_mem U c C (sUnion (ran F))) hsumR
  intro e he hep
  have herr := ennErrorSequence_function he hep
  obtain ⟨G, hG, hGspec⟩ := hCC.select (functionSet omega C)
    (fun n f => f ∈ˢ outerCovers U C (value F n) ∧
      CutLT (coverCost c f) (ennAdd (coverOuterValue U c C (value F n)) (value (ennErrorSequence e) n)))
    (by
      intro n hn
      have heterm := ennErrorSequence_term he hep hn
      obtain ⟨f, hf, hcost⟩ := coverOuterValue_approx hc (hfinite n hn) heterm.1 heterm.2
      exact ⟨f, mem_functionSet.mpr (mem_outerCovers.mp hf).1, hf, hcost⟩)
  obtain ⟨p, hp⟩ := (omega_square_equinumerous (V := V)).symm
  have hflat := flattenCovers_function hG hp.1
  have hcover : flattenCovers G p ∈ˢ outerCovers U C (sUnion (ran F)) := by
    apply mem_outerCovers.mpr
    refine ⟨hflat, ?_⟩
    rw [coverUnion_flatten hp]
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨n, hpair⟩ := mem_ran.mp hA
    have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hpair⟩
    have hv : value F n = A := value_eq_of_pair hF.1 hpair
    have hxFn : x ∈ˢ value F n := hv.symm ▸ hxA
    have hrow := (mem_outerCovers.mp (hGspec n hn).1).2 x hxFn
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, hrow⟩
  have hrows : IsFunctionFrom (graph omega (fun i => coverCost c (value G i))) omega ennrealSet :=
    graph_isFunctionFrom (fun i hi => coverCost_mem hc (mem_functionSet.mp (function_value_mem hG hi)))
  have hcomparison : ennSum (graph omega (fun i => coverCost c (value G i))) ⊆ˢ
      ennSum (ennSequenceAdd s (ennErrorSequence e)) := by
    apply ennSum_mono (ennSequenceAdd_function hs herr)
    intro n hn
    rw [value_graph_on _ _ hn]
    have hv : value (ennSequenceAdd s (ennErrorSequence e)) n =
        ennAdd (value s n) (value (ennErrorSequence e) n) := value_graph_on _ _ hn
    have hvs : value s n = coverOuterValue U c C (value F n) := value_graph_on _ _ hn
    rw [hv, hvs]
    exact (hGspec n hn).2.1
  have hcost := coverOuterValue_le_cover hc hcover
  rw [coverCost_flatten hc hG hp] at hcost
  rw [ennSum_add hs herr] at hcomparison
  exact Subset.trans hcost (Subset.trans hcomparison
    (ennAdd_mono (Subset.refl _) (ennErrorSequence_sum_le he hep)))

/-- **Source:** Jech, Chapter 4, unions of internal subset sequences,
pp. 42, 44. **Statement:** The union of the range of a sequence of
subsets of X is again a subset of X.
**Proof:** Each union witness is a range member and hence a power-set member.
**Formalization:** Supplies the exact domain membership for measure evaluation. -/
theorem setSequenceUnion_subset {F X : V} (hF : IsFunctionFrom F omega (power X)) :
    sUnion (ran F) ⊆ˢ X := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  exact mem_power.mp (hF.2.2 A hA) x hxA

/-- **Source:** Jech, Chapter 4, construction of the outer measures
underlying Lebesgue measure and Baire product probability, pp. 42, 44.
**Statement:** A coded family of subsets, an extended nonnegative
cost graph, and a zero-cost code produce an actual outer-measure graph
under explicit countable choice.
**Proof:** The graph has the declared power-set domain; combine its
zero value, monotonicity, and the established countable-subadditivity theorem.
**Formalization:** The interpretation graph is checked as subset-valued.
The outer-measure laws themselves also hold for arbitrary totalized
interpretations, so boundedness is verified separately by coverUnion_subset.
**Axiom note:** CountableChoice remains an explicit premise inherited
only by the countable-subadditivity component. -/
theorem coverOuterMeasure_isOuterMeasure {U c C X z : V}
    (_hU : IsFunctionFrom U C (power X)) (hc : IsFunctionFrom c C ennrealSet)
    (hCC : CountableChoice V) (hz : z ∈ˢ C) (hz0 : value c z = realZero) :
    IsOuterMeasure (coverOuterMeasure U c C X) X := by
  have hm := coverOuterMeasure_function U c C X
  refine ⟨hm, ?_, ?_, ?_⟩
  · have hv : value (coverOuterMeasure U c C X) empty = coverOuterValue U c C empty :=
      value_graph_on _ _ (mem_power.mpr (empty_subset X))
    rw [hv]
    exact coverOuterValue_empty hc hz hz0
  · intro A B hA hB hAB
    have hvA : value (coverOuterMeasure U c C X) A = coverOuterValue U c C A :=
      value_graph_on _ _ (mem_power.mpr hA)
    have hvB : value (coverOuterMeasure U c C X) B = coverOuterValue U c C B :=
      value_graph_on _ _ (mem_power.mpr hB)
    rw [hvA, hvB]
    exact coverOuterValue_mono hc hAB
  · intro F hF
    have hvU : value (coverOuterMeasure U c C X) (sUnion (ran F)) =
        coverOuterValue U c C (sUnion (ran F)) :=
      value_graph_on _ _ (mem_power.mpr (setSequenceUnion_subset hF))
    have he : ennSum (graph omega (fun n => value (coverOuterMeasure U c C X) (value F n))) =
        ennSum (graph omega (fun n => coverOuterValue U c C (value F n))) := by
      apply ennSum_congr
        (graph_isFunctionFrom (fun _ hn => function_value_mem hm (function_value_mem hF hn)))
        (graph_isFunctionFrom (fun n _ => coverOuterValue_mem U c C (value F n)))
      intro n hn
      rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
      exact value_graph_on _ _ (function_value_mem hF hn)
    rw [hvU, he]
    exact coverOuterValue_countable_subadd hc hCC hF

end Jech.Chapter04
