import Jech.Chapter08.StationaryWellFounded

/-!
# The order of a stationary set and of an ordinal

## Ranks measure successive reflection

Theorem 8.20 permits well-founded recursion on the reflection
comparison. The **order** of a stationary set $A$, written
$o(A)$ with the ambient cardinal understood, is its rank:

$$o(A)=\sup\{o(X)+1:X<A\}.$$

The **order** of the regular uncountable cardinal $\kappa$
is the height of the relation:

$$o(\kappa)=\sup\{o(A)+1:A\subseteq\kappa
  \text{ is stationary}\}.$$

These are ordinal suprema, and the successor is ordinal
successor. A set with no reflection predecessors has order
zero. Every strict reflection step raises the order, while
equivalent representatives modulo nonstationarity have the
same order.

The rank is an actual internal function graph on the actual
set of stationary subsets. Its quotient counterpart is also
constructed by the earlier well-founded recursion theorem.
We verify that the two rank graphs assign the same value to a
set and its class, so the notation is independent of whether
one works with representatives or quotient classes.

For the remaining source conventions, set $o(\omega)=0$ and
define $o(\alpha)=o(\operatorname{cf}\alpha)$ for positive
limit ordinals. Cofinality is regular, so this reduces either
to the countable convention or to the rank height above.

<details class="proof" markdown="1">
<summary>Constructing ranks and checking the displayed suprema</summary>

Apply the already proved set-sized well-founded recursion to
the stationary-subset carrier and the relation from Definition
8.18. At each set, union the successors of the earlier ranks.
The general rank theorem supplies ordinal-valuedness, the
exact recursion equation, and uniqueness of the whole graph.

The set of attained ranks is itself an ordinal, since every
smaller ordinal below an attained rank is attained. Its union
of successor ranks is therefore precisely that same height.
This proves the source's second displayed equation, rather
than taking the equation as a new axiom or an assumed bound.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, definition of stationary-set order after Theorem 8.20, p.100.
**Definition:** The stationary rank map is the internal well-founded rank graph of the reflection relation on stationary subsets.
**Rationale:** Theorem 8.20 now justifies the recursion defining the source's order.
**Formalization:** Uses the exact internal carrier and proved well-foundedness, with Choice explicit. -/
noncomputable def stationaryRankMap (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) : V :=
  wellFoundedRank (StationaryBelow k) (theorem_8_20 hAC hk hu)

/-- **Source:** Jech, Chapter 8, stationary-set order o(A), p.100.
**Definition:** The order of a stationary set is its value in the stationary rank graph.
**Rationale:** This is the ordinal measuring its position in the reflection hierarchy.
**Formalization:** Source-facing theorems restrict evaluation to actual stationary subsets. -/
noncomputable def stationaryRank (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (S : V) : V :=
  value (stationaryRankMap hAC hk hu) S

/-- **Source:** Jech, Chapter 8, full rank-function specification for o(A), p.100.
**Statement:** The stationary rank graph is an ordinal-valued full-domain function satisfying the predecessor-successor-supremum equation.
**Proof:** Apply the existing general rank specification to the proved reflection well-foundedness.
**Formalization:** All four rank-function conditions concern the same actual internal graph. -/
theorem stationaryRankMap_spec (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsRankFunction (StationaryBelow k) (stationarySubsets k) (stationaryRankMap hAC hk hu) :=
  wellFoundedRank_isRankFunction (StationaryBelow k) (theorem_8_20 hAC hk hu)

/-- **Source:** Jech, Chapter 8, predecessor family in the displayed equation for o(A), p.100.
**Definition:** The predecessor family is the initial segment of the actual stationary-subset carrier under the reflection comparison.
**Rationale:** It is the set of all stationary X satisfying X less than the specified target.
**Formalization:** Bounded Separation makes the supremum's indexing class an actual set. -/
noncomputable def stationaryPredecessors (k S : V) : V :=
  initialSegment (StationaryBelow k) (stationarySubsets k) S

/-- **Source:** Jech, Chapter 8, predecessor-family membership, p.100.
**Statement:** Membership in the predecessor family is exactly the stationary reflection comparison.
**Proof:** The comparison already asserts stationarity of its lower argument.
**Formalization:** No separate external indexing family is introduced. -/
theorem mem_stationaryPredecessors {k S T : V} :
    T ∈ˢ stationaryPredecessors k S ↔ StationaryBelow k T S := by
  rw [stationaryPredecessors, mem_initialSegment]
  exact ⟨And.right, fun h => ⟨mem_stationarySubsets.mpr h.1, h⟩⟩

/-- **Source:** Jech, Chapter 8, the displayed recursion equation for o(A), p.100.
**Statement:** A stationary set's order is the supremum of successor orders of exactly its reflection predecessors.
**Proof:** Specialize the general rank equation to its stationary carrier membership.
**Formalization:** The source supremum is an actual image followed by union. -/
theorem stationaryRank_equation (hAC : AxiomOfChoice V) {k S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hS : IsStationary k S) :
    stationaryRank hAC hk hu S =
      sUnion (image (fun T => vsucc (stationaryRank hAC hk hu T)) (stationaryPredecessors k S)) :=
  wellFoundedRank_equation (StationaryBelow k) (theorem_8_20 hAC hk hu) (mem_stationarySubsets.mpr hS)

/-- **Source:** Jech, Chapter 8, ordinal-valuedness of stationary-set order, p.100.
**Statement:** Every stationary set has ordinal order.
**Proof:** Use ordinal-valuedness of the constructed well-founded rank graph.
**Formalization:** The value is proved ordinal after recursion, not assumed as a field of the construction. -/
theorem stationaryRank_ordinal (hAC : AxiomOfChoice V) {k S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hS : IsStationary k S) :
    IsOrdinal (stationaryRank hAC hk hu S) :=
  wellFoundedRank_ordinal (StationaryBelow k) (theorem_8_20 hAC hk hu) (mem_stationarySubsets.mpr hS)

/-- **Source:** Jech, Chapter 8, strict growth of stationary-set order, p.100.
**Statement:** A strict reflection comparison gives strict membership between the corresponding ordinal ranks.
**Proof:** Every predecessor rank contributes its successor to the upper rank's defining union.
**Formalization:** Both stationary-domain facts are obtained from the comparison predicate. -/
theorem stationaryRank_strict (hAC : AxiomOfChoice V) {k S T : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hST : StationaryBelow k S T) :
    stationaryRank hAC hk hu S ∈ˢ stationaryRank hAC hk hu T :=
  wellFoundedRank_lt (StationaryBelow k) (theorem_8_20 hAC hk hu)
    (mem_stationarySubsets.mpr hST.2.1) (mem_stationarySubsets.mpr hST.1) hST

/-- **Source:** Jech, Chapter 8, strict partial order conclusion following Theorem 8.20, p.100.
**Statement:** The reflection relation is a strict partial order on stationary subsets.
**Proof:** Transitivity is Lemma 8.19; a self-comparison would make an ordinal rank belong to itself.
**Formalization:** Completes both strict-order fields on the actual internal carrier. -/
theorem stationaryBelow_strictOrder (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsStrictOrderOn (StationaryBelow k) (stationarySubsets k) := by
  refine ⟨?_, ?_⟩
  · intro S hS hself
    exact (stationaryRank_ordinal hAC hk hu (mem_stationarySubsets.mp hS)).not_mem_self
      (stationaryRank_strict hAC hk hu hself)
  · intro S T U _ _ _ hST hTU
    exact hST.trans hk hu hTU

/-- **Source:** Jech, Chapter 8, quotient-class ranks in the stationary hierarchy, p.100.
**Definition:** The stationary class-rank map is the well-founded rank graph on actual stationary quotient classes.
**Rationale:** The source describes the order as a relation modulo the nonstationary ideal.
**Formalization:** Uses the proved quotient well-foundedness, with the same actual class carrier as the quotient relation. -/
noncomputable def stationaryClassRankMap (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) : V :=
  wellFoundedRank (StationaryClassBelow k) (stationaryClassBelow_wellFounded hAC hk hu)

/-- **Source:** Jech, Chapter 8, agreement of representative and quotient orders, p.100.
**Statement:** A stationary set and its actual quotient class have the same well-founded rank.
**Proof:** Induct on the set comparison; the representative bridge matches every predecessor class with a predecessor set and conversely, so the two successor-supremum equations agree.
**Formalization:** Relates the two independently constructed internal rank graphs without choosing a simultaneous section of the quotient. -/
theorem stationaryRank_eq_classRank (hAC : AxiomOfChoice V) {k S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hS : IsStationary k S) :
    stationaryRank hAC hk hu S =
      value (stationaryClassRankMap hAC hk hu) (setIdealClass k (nonstationaryIdeal k) S) := by
  apply (theorem_8_20 hAC hk hu).induction
    (fun A => stationaryRank hAC hk hu A =
      value (stationaryClassRankMap hAC hk hu) (setIdealClass k (nonstationaryIdeal k) A))
    ?_ (mem_stationarySubsets.mpr hS)
  intro A hA ih
  have ha := mem_stationarySubsets.mp hA
  have hqa := mem_stationaryQuotient.mpr ⟨A, ha, rfl⟩
  rw [stationaryRank_equation hAC hk hu ha,
    show value (stationaryClassRankMap hAC hk hu) (setIdealClass k (nonstationaryIdeal k) A) =
      sUnion (image (fun Q => vsucc (value (stationaryClassRankMap hAC hk hu) Q))
        (initialSegment (StationaryClassBelow k) (stationaryQuotient k)
          (setIdealClass k (nonstationaryIdeal k) A)))
      from wellFoundedRank_equation (StationaryClassBelow k)
        (stationaryClassBelow_wellFounded hAC hk hu) hqa]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hy
    have hBA := mem_stationaryPredecessors.mp hB
    have hb := mem_stationarySubsets.mpr hBA.1
    rw [ih B hb hBA] at hxy
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨setIdealClass k (nonstationaryIdeal k) B,
      mem_initialSegment.mpr ⟨mem_stationaryQuotient.mpr ⟨B, hBA.1, rfl⟩,
        (stationaryClassBelow_iff hk hu hBA.1.subset ha.subset).mpr hBA⟩, rfl⟩, hxy⟩
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hy
    have hqd := mem_initialSegment.mp hQ
    obtain ⟨B, hb, he⟩ := mem_stationaryQuotient.mp hqd.1
    have hBA : StationaryBelow k B A := by
      apply (stationaryClassBelow_iff hk hu hb.subset ha.subset).mp
      exact he ▸ hqd.2
    rw [he, ← ih B (mem_stationarySubsets.mpr hb) hBA] at hxy
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨B, mem_stationaryPredecessors.mpr hBA, rfl⟩, hxy⟩

/-- **Source:** Jech, Chapter 8, stationary order modulo the nonstationary ideal, p.100.
**Statement:** Equivalent stationary representatives have equal orders.
**Proof:** Their actual quotient classes are equal, and both ranks equal the rank of that class.
**Formalization:** Uses the exact class-equality criterion for symmetric difference in the ideal. -/
theorem stationaryRank_congr_mod_nonstationary (hAC : AxiomOfChoice V) {k S T : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hS : IsStationary k S)
    (hT : IsStationary k T)
    (he : binUnion (diff S T) (diff T S) ∈ˢ nonstationaryIdeal k) :
    stationaryRank hAC hk hu S = stationaryRank hAC hk hu T := by
  rw [stationaryRank_eq_classRank hAC hk hu hS, stationaryRank_eq_classRank hAC hk hu hT,
    (nonstationaryIdeal_isIdeal hk hu).class_eq_iff hS.subset hT.subset |>.mpr he]

/-- **Source:** Jech, Chapter 8, order of the cardinal k, p.100.
**Definition:** At a regular uncountable cardinal, its stationary order is the height of the reflection relation; other arguments are totalized to zero.
**Rationale:** Supplies the source height and the separate countable convention while keeping the operation an internal-set-valued assignment.
**Formalization:** The successful branch uses proved well-foundedness; no rank assertion is made for off-domain inputs. -/
noncomputable def stationaryCardinalOrder (hAC : AxiomOfChoice V) (k : V) : V := by
  classical
  exact if h : IsRegularCardinal k ∧ (omega : V) ∈ˢ k then
    wellFoundedHeight (StationaryBelow k) (theorem_8_20 hAC h.1 h.2) else empty

/-- **Source:** Jech, Chapter 8, cardinal order as relation height, p.100.
**Statement:** At a regular uncountable cardinal, stationaryCardinalOrder is exactly the height of its proved well-founded reflection relation.
**Proof:** Evaluate the successful branch of the definition.
**Formalization:** The totalization does not alter any source-domain value. -/
theorem stationaryCardinalOrder_regular (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    stationaryCardinalOrder hAC k = wellFoundedHeight (StationaryBelow k) (theorem_8_20 hAC hk hu) := by
  classical
  unfold stationaryCardinalOrder
  rw [dite_eq_left ⟨hk, hu⟩]

/-- **Source:** Jech, Chapter 8, ordinal-valued cardinal order, p.100.
**Statement:** Every totalized cardinal-order value is an ordinal.
**Proof:** A genuine height is ordinal by the rank-range theorem, and the off-domain value is zero.
**Formalization:** Validates the output before it is used in the ordinal cofinality convention. -/
theorem stationaryCardinalOrder_ordinal (hAC : AxiomOfChoice V) (k : V) :
    IsOrdinal (stationaryCardinalOrder hAC k) := by
  classical
  unfold stationaryCardinalOrder
  split
  · exact wellFoundedHeight_ordinal _ _
  · exact ordinal_empty

/-- **Source:** Jech, Chapter 8, the displayed supremum equation for o(k), p.100.
**Statement:** The order of a regular uncountable cardinal is the supremum of successor orders of all its stationary subsets.
**Proof:** Every rank is attained in the height, and transitivity of that ordinal contains each predecessor of an attained rank; conversely each attained rank belongs to its own successor contribution.
**Formalization:** Proves the exact internal union-of-image equation for the height. -/
theorem stationaryCardinalOrder_equation (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    stationaryCardinalOrder hAC k =
      sUnion (image (fun S => vsucc (stationaryRank hAC hk hu S)) (stationarySubsets k)) := by
  rw [stationaryCardinalOrder_regular hAC hk hu]
  have hf := wellFoundedRank_isFunctionOn (StationaryBelow k) (theorem_8_20 hAC hk hu)
  have hheight := wellFoundedHeight_ordinal (StationaryBelow k) (theorem_8_20 hAC hk hu)
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨S, hpair⟩ := mem_ran.mp hx
    have hS := hf.2 ▸ mem_dom.mpr ⟨x, hpair⟩
    have hv := value_eq_of_pair hf.1 hpair
    change stationaryRank hAC hk hu S = x at hv
    refine mem_sUnion.mpr ⟨vsucc (stationaryRank hAC hk hu S), mem_image.mpr ⟨S, hS, rfl⟩, ?_⟩
    rw [hv]
    exact self_mem_vsucc x
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hy
    have hr := wellFoundedRank_mem_height (StationaryBelow k) (theorem_8_20 hAC hk hu) hS
    rcases mem_vsucc.mp hxy with hm | he
    · exact hheight.transitive _ _ hr hm
    · exact he.symm ▸ hr

/-- **Source:** Jech, Chapter 8, ranks below cardinal order, p.100.
**Statement:** Every stationary set's order is strictly below the order of its ambient regular uncountable cardinal.
**Proof:** Its rank value belongs to the rank range defining the height.
**Formalization:** The strict inequality is ordinal membership. -/
theorem stationaryRank_lt_cardinalOrder (hAC : AxiomOfChoice V) {k S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hS : IsStationary k S) :
    stationaryRank hAC hk hu S ∈ˢ stationaryCardinalOrder hAC k := by
  rw [stationaryCardinalOrder_regular hAC hk hu]
  exact wellFoundedRank_mem_height (StationaryBelow k) (theorem_8_20 hAC hk hu)
    (mem_stationarySubsets.mpr hS)

/-- **Source:** Jech, Chapter 8, height of the quotient reflection relation, p.100.
**Statement:** The height on actual stationary quotient classes equals the cardinal order computed on representatives.
**Proof:** The rank correspondence and existence of one representative for each class give equality of the two attained-rank ranges.
**Formalization:** Verifies that the source's two carrier descriptions give exactly the same ordinal height. -/
theorem stationaryClassHeight_eq_cardinalOrder (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    wellFoundedHeight (StationaryClassBelow k) (stationaryClassBelow_wellFounded hAC hk hu) =
      stationaryCardinalOrder hAC k := by
  rw [stationaryCardinalOrder_regular hAC hk hu]
  have hf := wellFoundedRank_isFunctionOn (StationaryBelow k) (theorem_8_20 hAC hk hu)
  have hq := wellFoundedRank_isFunctionOn (StationaryClassBelow k) (stationaryClassBelow_wellFounded hAC hk hu)
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨Q, hpair⟩ := mem_ran.mp hx
    have hQ := hq.2 ▸ mem_dom.mpr ⟨x, hpair⟩
    obtain ⟨S, hS, he⟩ := mem_stationaryQuotient.mp hQ
    have hv := value_eq_of_pair hq.1 hpair
    change value (stationaryClassRankMap hAC hk hu) Q = x at hv
    rw [he, ← stationaryRank_eq_classRank hAC hk hu hS] at hv
    exact hv ▸ wellFoundedRank_mem_height (StationaryBelow k) (theorem_8_20 hAC hk hu)
      (mem_stationarySubsets.mpr hS)
  · intro hx
    obtain ⟨S, hpair⟩ := mem_ran.mp hx
    have hS := mem_stationarySubsets.mp (hf.2 ▸ mem_dom.mpr ⟨x, hpair⟩)
    have hv := value_eq_of_pair hf.1 hpair
    change stationaryRank hAC hk hu S = x at hv
    rw [stationaryRank_eq_classRank hAC hk hu hS] at hv
    exact hv ▸ wellFoundedRank_mem_height (StationaryClassBelow k)
      (stationaryClassBelow_wellFounded hAC hk hu) (mem_stationaryQuotient.mpr ⟨S, hS, rfl⟩)

/-- **Source:** Jech, Chapter 8, convention o(aleph zero)=0, p.100.
**Statement:** The stationary cardinal order of omega is zero.
**Proof:** Omega cannot strictly contain itself, so it is outside the uncountable branch of the definition.
**Formalization:** Gives the exact source boundary convention. -/
theorem stationaryCardinalOrder_omega (hAC : AxiomOfChoice V) :
    stationaryCardinalOrder hAC (omega : V) = empty := by
  classical
  unfold stationaryCardinalOrder
  rw [dite_eq_right (fun h => ordinal_omega.not_mem_self h.2)]

/-- **Source:** Jech, Chapter 8, extension o(a)=o(cf a) to limit ordinals, p.100.
**Definition:** The stationary order of an ordinal is the cardinal order of its cofinality.
**Rationale:** Normal cofinal maps transport the stationary structure to its regular cofinality.
**Formalization:** Source assertions use positive limit ordinals; totalization elsewhere does not add a new cofinality convention. -/
noncomputable def stationaryOrdinalOrder (hAC : AxiomOfChoice V) (a : V) : V :=
  stationaryCardinalOrder hAC (cofinality a)

/-- **Source:** Jech, Chapter 8, the displayed general-ordinal order convention, p.100.
**Statement:** The ordinal stationary order is exactly the cardinal stationary order at cofinality.
**Proof:** This is the definition.
**Formalization:** Records the source convention as a reusable exact equation. -/
theorem stationaryOrdinalOrder_cofinality (hAC : AxiomOfChoice V) (a : V) :
    stationaryOrdinalOrder hAC a = stationaryCardinalOrder hAC (cofinality a) := rfl

/-- **Source:** Jech, Chapter 8, compatibility of cardinal and ordinal orders, p.100.
**Statement:** At every regular infinite cardinal the general-ordinal order agrees with its cardinal order.
**Proof:** Regularity identifies its cofinality with itself.
**Formalization:** Includes the countable regular cardinal omega. -/
theorem stationaryOrdinalOrder_regular (hAC : AxiomOfChoice V) {k : V} (hk : IsRegularCardinal k) :
    stationaryOrdinalOrder hAC k = stationaryCardinalOrder hAC k := by
  unfold stationaryOrdinalOrder
  rw [hk.2.2]

/-- **Source:** Jech, Chapter 8, ordinal values of the extended stationary order, p.100.
**Statement:** The stationary order of every ordinal argument, with the stated totalization, is an ordinal.
**Proof:** It is a cardinal-order value at the canonical cofinality.
**Formalization:** In particular all positive-limit source values have the required ordinal type. -/
theorem stationaryOrdinalOrder_ordinal (hAC : AxiomOfChoice V) (a : V) :
    IsOrdinal (stationaryOrdinalOrder hAC a) := stationaryCardinalOrder_ordinal hAC (cofinality a)

/-- **Source:** Jech, Chapter 8, countable-cofinality order convention, p.100.
**Statement:** Every ordinal with cofinality omega has stationary order zero.
**Proof:** Substitute the given cofinality and use the omega convention.
**Formalization:** The theorem uses the canonical cofinality operation rather than a separate external cardinal notion. -/
theorem stationaryOrdinalOrder_eq_zero_of_countable_cofinality (hAC : AxiomOfChoice V) {a : V}
    (ha : cofinality a = omega) : stationaryOrdinalOrder hAC a = empty := by
  rw [stationaryOrdinalOrder, ha, stationaryCardinalOrder_omega]

/-- **Source:** Jech, Chapter 8, order zero and absence of reflection predecessors, p.100.
**Statement:** A stationary set has order zero exactly when it has no reflection predecessor.
**Proof:** A predecessor has rank strictly below its target rank; conversely an empty predecessor family contributes no element to the defining supremum.
**Formalization:** The predecessor condition ranges over actual sets and the full comparison predicate. -/
theorem stationaryRank_eq_zero_iff (hAC : AxiomOfChoice V) {k S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hS : IsStationary k S) :
    stationaryRank hAC hk hu S = empty ↔ ∀ T : V, ¬ StationaryBelow k T S := by
  constructor
  · intro he T hTS
    exact not_mem_empty _ (he ▸ stationaryRank_strict hAC hk hu hTS)
  · intro hnone
    rw [stationaryRank_equation hAC hk hu hS]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, _⟩ := mem_sUnion.mp hx
      obtain ⟨T, hT, _⟩ := mem_image.mp hy
      exact (hnone T (mem_stationaryPredecessors.mp hT)).elim
    · intro hx
      exact (not_mem_empty x hx).elim

/-- **Source:** Jech, Chapter 8, example o(E-omega)=0, p.100.
**Statement:** The stationary cofinality-omega class has order zero in every regular uncountable cardinal.
**Proof:** Any alleged predecessor comparison would put a point of cofinality omega in a trace, which requires uncountable cofinality.
**Formalization:** The cofinality class is proved stationary before its rank is evaluated. -/
theorem stationaryRank_cofinality_omega (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    stationaryRank hAC hk hu (cofinalityClass k omega) = empty := by
  have hωreg : IsRegularCardinal (omega : V) := ⟨omega_isCardinal, Subset.refl _, cofinality_omega⟩
  have hE := isStationary_cofinalityClass hk hωreg hu
  apply (stationaryRank_eq_zero_iff hAC hk hu hE).mpr
  intro T hTE
  obtain ⟨_, _, C, hC, hgood⟩ := stationaryBelow_iff_club.mp hTE
  obtain ⟨a, ha, haC⟩ := hE.meets C hC
  have he := (mem_cofinalityClass.mp ha).2
  have hbad := (mem_stationaryTrace.mp (hgood a ha haC)).2.1
  rw [he] at hbad
  exact ordinal_omega.not_mem_self hbad

/-- **Source:** Jech, Chapter 8, well-founded partial ordering of stationary classes, p.100.
**Statement:** The reflection comparison is a strict partial order on the actual stationary quotient carrier.
**Proof:** Pass to one representative of each displayed class, apply the representative strict-order laws, and use the exact class-comparison bridge.
**Formalization:** The representatives are used only locally in each proof of an order axiom. -/
theorem stationaryClassBelow_strictOrder (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsStrictOrderOn (StationaryClassBelow k) (stationaryQuotient k) := by
  refine ⟨?_, ?_⟩
  · intro U hU hself
    obtain ⟨S, hS, rfl⟩ := mem_stationaryQuotient.mp hU
    exact (stationaryBelow_strictOrder hAC hk hu).irrefl (mem_stationarySubsets.mpr hS)
      ((stationaryClassBelow_iff hk hu hS.subset hS.subset).mp hself)
  · intro U W Z hU hW hZ hUW hWZ
    obtain ⟨S, hS, rfl⟩ := mem_stationaryQuotient.mp hU
    obtain ⟨T, hT, rfl⟩ := mem_stationaryQuotient.mp hW
    obtain ⟨A, hA, rfl⟩ := mem_stationaryQuotient.mp hZ
    apply (stationaryClassBelow_iff hk hu hS.subset hA.subset).mpr
    exact ((stationaryClassBelow_iff hk hu hS.subset hT.subset).mp hUW).trans hk hu
      ((stationaryClassBelow_iff hk hu hT.subset hA.subset).mp hWZ)

/-- **Source:** Jech, Chapter 8, actual graph of the strict stationary quotient order, p.100.
**Statement:** The internal ordered-pair quotient graph is a strict partial order on its actual carrier.
**Proof:** Expand graph membership and apply the strict class-predicate order.
**Formalization:** Together with its proved well-foundedness, this gives the full set-coded well-founded partial order asserted by the source. -/
theorem stationaryQuotientOrder_strictOrder (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsStrictOrderOn (RelationHolds (stationaryQuotientOrder k)) (stationaryQuotient k) := by
  have hP := stationaryClassBelow_strictOrder hAC hk hu
  refine ⟨?_, ?_⟩
  · intro U hU hself
    exact hP.irrefl hU (relationHolds_graph.mp hself).2.2
  · intro U W Z hU hW hZ hUW hWZ
    exact relationHolds_graph.mpr ⟨hU, hZ,
      hP.trans hU hW hZ (relationHolds_graph.mp hUW).2.2 (relationHolds_graph.mp hWZ).2.2⟩

end Jech.Chapter08
