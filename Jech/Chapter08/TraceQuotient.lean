import Jech.Chapter08.StationaryComparison
import Jech.Chapter08.StationaryQuotient

/-!
# Trace on the quotient by nonstationary sets

## An operation on actual equivalence classes

Exercise 8.11 says more than that two expressions happen to
have the same size: changing a representative on a
nonstationary set leaves its trace class unchanged. Thus trace
defines an operation on the actual Boolean algebra
$\mathcal P(\kappa)/I_{\mathrm{NS}}$ constructed earlier.

There is no need to choose one representative from every class.
For a quotient element, collect all of its representatives
inside $\mathcal P(\kappa)$ and all their trace classes.
The trace-equivalence theorem says that the latter collection
is a singleton. Its union is the required trace class. This
gives a representative-independent operation using Separation,
Replacement, and Union.

The reflection comparison similarly gives an actual relation
on the stationary part of the quotient. Its set of ordered
pairs is constructed below, and membership is proved
equivalent to the representative comparison. The later
well-foundedness theorem can therefore refer either to
stationary sets or to their actual quotient classes.

<details class="proof" markdown="1">
<summary>Why the quotient constructions are well defined</summary>

Two representatives of the same class have nonstationary
symmetric difference. Their trace classes are equal by
Exercise 8.11, so the collected output classes have exactly one
member. This proves the evaluation law for the quotient
operation. For the relation, Lemma 8.19 gives the same truth
value for all choices of the two representatives. All carrier
and graph conditions are then checked directly on the
constructed image and relation sets.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, trace operation on P(k)/INS after Definition 8.17, p.99.
**Definition:** The quotient trace value is the union of all trace classes obtained from representatives of the input quotient class.
**Rationale:** All such output classes agree, so this union extracts their unique common value without a representative-choice function.
**Formalization:** Representatives are bounded by the actual power set and output classes belong to the previously constructed quotient. -/
noncomputable def traceQuotientValue (k U : V) : V :=
  sUnion (image (fun S => setIdealClass k (nonstationaryIdeal k) (stationaryTrace k S))
    (sep (power k) (fun S => U = setIdealClass k (nonstationaryIdeal k) S)))

/-- **Source:** Jech, Chapter 8, representative independence of trace, p.99.
**Statement:** Applying the quotient trace value to the class of a carrier subset gives the class of its trace.
**Proof:** Trace equivalence makes the collected output-class image exactly the singleton of the prescribed trace class; take its union.
**Formalization:** Proves the exact value identity for the representative-free construction. -/
theorem traceQuotientValue_class {k S : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hS : S ⊆ˢ k) :
    traceQuotientValue k (setIdealClass k (nonstationaryIdeal k) S) =
      setIdealClass k (nonstationaryIdeal k) (stationaryTrace k S) := by
  have hI := nonstationaryIdeal_isIdeal hk hu
  unfold traceQuotientValue
  have he : image (fun T => setIdealClass k (nonstationaryIdeal k) (stationaryTrace k T))
      (sep (power k) (fun T => setIdealClass k (nonstationaryIdeal k) S = setIdealClass k (nonstationaryIdeal k) T)) =
      sing (setIdealClass k (nonstationaryIdeal k) (stationaryTrace k S)) := by
    apply ext
    intro U
    constructor
    · intro hU
      obtain ⟨T, hT, hUT⟩ := mem_image.mp hU
      have hTd := mem_sep.mp hT
      have hTS := (hI.class_eq_iff hS (mem_power.mp hTd.1)).mp hTd.2
      have htr := (hI.class_eq_iff (stationaryTrace_subset k S) (stationaryTrace_subset k T)).mpr
        (stationaryTrace_congr_mod_nonstationary hk hu hTS)
      exact mem_sing.mpr (hUT.trans htr.symm)
    · intro hU
      exact mem_image.mpr ⟨S, mem_sep.mpr ⟨mem_power.mpr hS, rfl⟩, mem_sing.mp hU⟩
  rw [he, sUnion_sing]

/-- **Source:** Jech, Chapter 8, the trace operation on the quotient Boolean algebra, p.99.
**Definition:** The quotient trace map is the internal graph of the representative-free quotient value on the full quotient carrier.
**Rationale:** The operation acts on actual equivalence classes, not on an auxiliary external quotient type.
**Formalization:** Its full-domain function certificate is proved next. -/
noncomputable def traceQuotientMap (k : V) : V :=
  graph (setIdealQuotient k (nonstationaryIdeal k)) (traceQuotientValue k)

/-- **Source:** Jech, Chapter 8, trace as an operation on P(k)/INS, p.99.
**Statement:** The quotient trace map is an internal self-function of the actual quotient Boolean algebra carrier.
**Proof:** Every quotient member has a carrier representative; the exact value formula places its image in the quotient.
**Formalization:** The witness for one representative is used locally, with no simultaneous representative selection. -/
theorem traceQuotientMap_isFunction {k : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsFunctionFrom (traceQuotientMap k) (setIdealQuotient k (nonstationaryIdeal k))
      (setIdealQuotient k (nonstationaryIdeal k)) := by
  apply graph_isFunctionFrom
  intro U hU
  obtain ⟨S, hS, rfl⟩ := mem_setIdealQuotient.mp hU
  rw [traceQuotientValue_class hk hu hS]
  exact setIdealClass_mem (stationaryTrace_subset k S)

/-- **Source:** Jech, Chapter 8, trace evaluation on quotient representatives, p.99.
**Statement:** The internal quotient map evaluates the class of a subset to the class of its trace.
**Proof:** Evaluate the graph at the quotient member and use the proved quotient-value equation.
**Formalization:** This is the complete graph/code bridge for the source operation. -/
theorem traceQuotientMap_value {k S : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) :
    value (traceQuotientMap k) (setIdealClass k (nonstationaryIdeal k) S) =
      setIdealClass k (nonstationaryIdeal k) (stationaryTrace k S) := by
  rw [show value (traceQuotientMap k) (setIdealClass k (nonstationaryIdeal k) S) =
      traceQuotientValue k (setIdealClass k (nonstationaryIdeal k) S)
    from value_graph_on _ _ (setIdealClass_mem hS)]
  exact traceQuotientValue_class hk hu hS

/-- **Source:** Jech, Chapter 8, stationary part of P(k)/INS for the reflection relation, pp.99–100.
**Definition:** The stationary quotient carrier is the image of the actual stationary-subset set under the canonical quotient-class assignment.
**Rationale:** It retains exactly classes represented by stationary sets, the domain of the source comparison.
**Formalization:** The carrier is an actual image set inside the established quotient. -/
noncomputable def stationaryQuotient (k : V) : V :=
  image (setIdealClass k (nonstationaryIdeal k)) (stationarySubsets k)

/-- **Source:** Jech, Chapter 8, stationary quotient representatives, p.100.
**Statement:** Stationary quotient membership is exactly representation by a stationary subset.
**Proof:** Expand image membership and the stationary-subset carrier specification.
**Formalization:** Represents one class without making a choice across classes. -/
theorem mem_stationaryQuotient {k U : V} :
    U ∈ˢ stationaryQuotient k ↔ ∃ S, IsStationary k S ∧ U = setIdealClass k (nonstationaryIdeal k) S := by
  constructor
  · intro h
    obtain ⟨S, hS, he⟩ := mem_image.mp h
    exact ⟨S, mem_stationarySubsets.mp hS, he⟩
  · rintro ⟨S, hS, he⟩
    exact mem_image.mpr ⟨S, mem_stationarySubsets.mpr hS, he⟩

/-- **Source:** Jech, Chapter 8, relation on the quotient after Lemma 8.19, p.100.
**Definition:** Two quotient classes are ordered when some carrier representatives satisfy the stationary reflection comparison.
**Rationale:** Representative independence will identify this existential relation with the comparison for every pair of representatives.
**Formalization:** The definition concerns actual class sets and includes actual source subset witnesses. -/
def StationaryClassBelow (k U W : V) : Prop :=
  ∃ S T, S ⊆ˢ k ∧ T ⊆ˢ k ∧ U = setIdealClass k (nonstationaryIdeal k) S ∧
    W = setIdealClass k (nonstationaryIdeal k) T ∧ StationaryBelow k S T

/-- **Source:** Jech, Chapter 8, quotient interpretation of Lemma 8.19(iii), p.100.
**Statement:** The quotient-class comparison is exactly the original comparison on any chosen carrier representatives.
**Proof:** Equality of the two class representatives yields their nonstationary symmetric differences; use the two-way comparison invariance.
**Formalization:** Establishes the actual relation-descending bridge, not only a predicate-invariance slogan. -/
theorem stationaryClassBelow_iff {k S T : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) (hT : T ⊆ˢ k) :
    StationaryClassBelow k (setIdealClass k (nonstationaryIdeal k) S)
      (setIdealClass k (nonstationaryIdeal k) T) ↔ StationaryBelow k S T := by
  constructor
  · rintro ⟨A, B, hA, hB, heA, heB, hAB⟩
    have hI := nonstationaryIdeal_isIdeal hk hu
    exact (stationaryBelow_congr_iff hk hu hS hT hA hB
      ((hI.class_eq_iff hS hA).mp heA) ((hI.class_eq_iff hT hB).mp heB)).mpr hAB
  · intro h
    exact ⟨S, T, hS, hT, rfl, rfl, h⟩

/-- **Source:** Jech, Chapter 8, actual relation on stationary quotient classes, p.100.
**Definition:** The quotient ordering graph consists of the ordered pairs in the stationary quotient carrier that satisfy the class comparison.
**Rationale:** Makes the source's relation on P(k)/INS an internal set of ordered pairs.
**Formalization:** Reuses the canonical relationGraph construction on the actual stationary class carrier. -/
noncomputable def stationaryQuotientOrder (k : V) : V :=
  relationGraph (StationaryClassBelow k) (stationaryQuotient k)

/-- **Source:** Jech, Chapter 8, graph membership for the quotient reflection comparison, p.100.
**Statement:** A pair of carrier-subset classes belongs to the actual quotient ordering graph exactly when their representatives satisfy the stationary comparison.
**Proof:** Expand relation-graph membership, use representative independence, and use the two stationarity clauses for class-carrier membership in the converse.
**Formalization:** Connects every relation-graph membership clause to the existing source predicate. -/
theorem stationaryQuotientOrder_iff {k S T : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) (hT : T ⊆ˢ k) :
    RelationHolds (stationaryQuotientOrder k) (setIdealClass k (nonstationaryIdeal k) S)
      (setIdealClass k (nonstationaryIdeal k) T) ↔ StationaryBelow k S T := by
  rw [stationaryQuotientOrder, relationHolds_graph]
  constructor
  · intro h
    exact (stationaryClassBelow_iff hk hu hS hT).mp h.2.2
  · intro h
    exact ⟨mem_stationaryQuotient.mpr ⟨S, h.1, rfl⟩,
      mem_stationaryQuotient.mpr ⟨T, h.2.1, rfl⟩, (stationaryClassBelow_iff hk hu hS hT).mpr h⟩

end Jech.Chapter08
