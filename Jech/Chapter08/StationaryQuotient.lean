import Jech.Chapter08.NormalFilters
import Jech.Chapter07.SetQuotientCompleteness
import Jech.Chapter05.UnionBounds

/-!
# Diagonal bounds modulo nonstationarity

## Why the quotient has one more degree of completeness

Two subsets of $\kappa$ represent the same element of
$\mathcal P(\kappa)/I_{\mathrm{NS}}$ when their symmetric
difference is nonstationary. The quotient order means inclusion
apart from a nonstationary error. Chapter 7 constructs this
Boolean algebra with actual equivalence classes and operations.

The $\kappa$-completeness of the ideal already shows that unions
and intersections of fewer than $\kappa$ representatives give
the corresponding quotient bounds. Diagonal operations do more:
for a sequence $\langle X_i:i<\kappa\rangle$, its diagonal union
represents the supremum of all $[X_i]$, and its diagonal
intersection represents their infimum. Thus the quotient is
**$\kappa^+$-complete**, even though the ideal itself need not
be $\kappa^+$-complete.

The actual diagonal set depends on the enumeration, but its
class does not: two enumerations with the same family of classes
have the same least upper bound and the same greatest lower
bound. This is the precise meaning of enumeration independence.

<details class="proof" markdown="1">
<summary>Proof of the diagonal formulas</summary>

Fix a coordinate $i$. Above $i$, every member of $X_i$ belongs
to the diagonal union. The omitted part is contained in $i+1$,
which is bounded and hence small. Therefore $[X_i]$ lies below
the class of the diagonal union. If $[B]$ is another upper bound,
each error $X_i\setminus B$ belongs to the ideal. Their diagonal
union is small by normality and contains the difference between
the original diagonal union and $B$. This proves leastness.

For the infimum, the diagonal intersection is contained in each
$X_i$ apart from the same bounded initial segment. If $[B]$ is
a lower bound, each $B\setminus X_i$ is small. Any member of
$B$ missing the diagonal intersection fails an earlier coordinate
test, so it lies in the diagonal union of these errors.

The argument works for any normal ideal containing bounded
initial segments. It uses no further selection once the normal
ideal and sequence are supplied. For an arbitrary family of at
most $\kappa$ classes, explicit Choice selects representatives;
an actual surjection from $\kappa$ enumerates the nonempty
representative family. The empty family has the usual zero sum
and unit product. This proves the full cardinal-bounded
completeness statement, including its boundary cases.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, quotient diagonal bounds, p.93.
**Definition:** The family of quotient classes of the values of a carrier-indexed sequence.
**Rationale:** Removes repeated coordinates while retaining exactly the family whose bounds are sought.
**Formalization:** An internal Replacement image over the ordinal carrier. -/
noncomputable def quotientSequence (k I F : V) : V :=
  image (fun i => setIdealClass k I (value F i)) k

private theorem initialSegment_error {k i x : V} (hk : IsOrdinal k)
    (hi : i ∈ˢ k) (hx : x ∈ˢ k) (hn : ¬ i ∈ˢ x) : x ∈ˢ vsucc i := by
  rcases (hk.mem hx).trichotomy (hk.mem hi) with h | h | h
  · exact mem_vsucc.mpr (Or.inl h)
  · exact mem_vsucc.mpr (Or.inr h)
  · exact (hn h).elim

/-- **Source:** Jech, Chapter 8, diagonal sum in the quotient, p.93.
**Statement:** For a normal ideal containing bounded initial segments, the diagonal union represents the supremum of the coordinate classes.
**Proof:** Each coordinate's omitted part is bounded; normality makes the diagonal union of competing-upper-bound errors small.
**Formalization:** Uses the actual quotient carrier and its full supremum universal property, with no added Choice premise. -/
theorem IsNormalIdealOn.quotient_diagonal_supremum {I k F : V}
    (hI : IsNormalIdealOn I k) (hk : IsOrdinal k)
    (hinit : ∀ i, i ∈ˢ k → vsucc i ∈ˢ I)
    (hF : IsFunctionFrom F k (power k)) :
    IsBooleanSupremum hI.toIsIdealOn.quotientAlgebra (quotientSequence k I F)
      (setIdealClass k I (diagonalUnion k F)) := by
  have hval : ∀ i, i ∈ˢ k → value F i ⊆ˢ k :=
    fun i hi => mem_power.mp (function_value_mem hF hi)
  refine ⟨?_, setIdealClass_mem sep_subset, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    exact setIdealClass_mem (hval i hi)
  · intro U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    apply (hI.toIsIdealOn.quotient_le_iff (hval i hi) sep_subset).mpr
    apply hI.downwards (hinit i hi)
    intro x hx
    have hh := mem_diff.mp hx
    apply initialSegment_error hk hi (hval i hi x hh.1)
    intro hix
    exact hh.2 (mem_diagonalUnion.mpr ⟨hval i hi x hh.1, i, hix, hh.1⟩)
  · intro U hU hub
    obtain ⟨B, hB, rfl⟩ := mem_setIdealQuotient.mp hU
    apply (hI.toIsIdealOn.quotient_le_iff sep_subset hB).mpr
    let t := graph k (fun i => diff (value F i) B)
    have ht : IsFunctionFrom t k I := by
      apply graph_isFunctionFrom
      intro i hi
      exact (hI.toIsIdealOn.quotient_le_iff (hval i hi) hB).mp
        (hub _ (mem_image.mpr ⟨i, hi, rfl⟩))
    apply hI.downwards (hI.diagonal_union_mem hk ht)
    intro x hx
    obtain ⟨hxD, hxB⟩ := mem_diff.mp hx
    obtain ⟨hxk, i, hix, hxi⟩ := mem_diagonalUnion.mp hxD
    refine mem_diagonalUnion.mpr ⟨hxk, i, hix, ?_⟩
    rw [show value t i = diff (value F i) B from
      value_graph_on k _ (hk.transitive x i hxk hix)]
    exact mem_diff.mpr ⟨hxi, hxB⟩

/-- **Source:** Jech, Chapter 8, diagonal product in the quotient, p.93.
**Statement:** The diagonal intersection represents the infimum of the coordinate classes modulo a normal ideal containing bounded initial segments.
**Proof:** Coordinate errors are bounded; a competing lower bound's errors are covered by a small diagonal union.
**Formalization:** Proves the greatest-lower-bound property directly, including the diagonal's zero point. -/
theorem IsNormalIdealOn.quotient_diagonal_infimum {I k F : V}
    (hI : IsNormalIdealOn I k) (hk : IsOrdinal k)
    (hinit : ∀ i, i ∈ˢ k → vsucc i ∈ˢ I)
    (hF : IsFunctionFrom F k (power k)) :
    IsBooleanInfimum hI.toIsIdealOn.quotientAlgebra (quotientSequence k I F)
      (setIdealClass k I (diagonalInter k F)) := by
  classical
  have hval : ∀ i, i ∈ˢ k → value F i ⊆ˢ k :=
    fun i hi => mem_power.mp (function_value_mem hF hi)
  refine ⟨?_, setIdealClass_mem sep_subset, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    exact setIdealClass_mem (hval i hi)
  · intro U hU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    apply (hI.toIsIdealOn.quotient_le_iff sep_subset (hval i hi)).mpr
    apply hI.downwards (hinit i hi)
    intro x hx
    have hh := mem_diff.mp hx
    have hd := mem_diagonalInter.mp hh.1
    apply initialSegment_error hk hi hd.1
    intro hix
    exact hh.2 (hd.2 i hix)
  · intro U hU hlb
    obtain ⟨B, hB, rfl⟩ := mem_setIdealQuotient.mp hU
    apply (hI.toIsIdealOn.quotient_le_iff hB sep_subset).mpr
    let t := graph k (fun i => diff B (value F i))
    have ht : IsFunctionFrom t k I := by
      apply graph_isFunctionFrom
      intro i hi
      exact (hI.toIsIdealOn.quotient_le_iff hB (hval i hi)).mp
        (hlb _ (mem_image.mpr ⟨i, hi, rfl⟩))
    apply hI.downwards (hI.diagonal_union_mem hk ht)
    intro x hx
    have hh := mem_diff.mp hx
    have hbad : ∃ i, i ∈ˢ x ∧ ¬ x ∈ˢ value F i := by
      apply Classical.byContradiction
      intro hn
      apply hh.2
      refine mem_diagonalInter.mpr ⟨hB x hh.1, ?_⟩
      intro i hi
      exact Classical.byContradiction (fun h => hn ⟨i, hi, h⟩)
    obtain ⟨i, hix, hxi⟩ := hbad
    refine mem_diagonalUnion.mpr ⟨hB x hh.1, i, hix, ?_⟩
    rw [show value t i = diff B (value F i) from
      value_graph_on k _ (hk.transitive x i (hB x hh.1) hix)]
    exact mem_diff.mpr ⟨hh.1, hxi⟩

/-- **Source:** Jech, Chapter 8, independence of quotient diagonals from enumeration, p.93.
**Statement:** Sequences with the same family of quotient classes have equivalent diagonal unions and equivalent diagonal intersections.
**Proof:** The corresponding classes are suprema, or infima, of the same family; use uniqueness of each bound.
**Formalization:** Equality of the families of classes is sufficient, even when the representative families differ. -/
theorem IsNormalIdealOn.quotient_diagonals_independent {I k F G : V}
    (hI : IsNormalIdealOn I k) (hk : IsOrdinal k)
    (hinit : ∀ i, i ∈ˢ k → vsucc i ∈ˢ I)
    (hF : IsFunctionFrom F k (power k)) (hG : IsFunctionFrom G k (power k))
    (he : quotientSequence k I F = quotientSequence k I G) :
    setIdealClass k I (diagonalUnion k F) = setIdealClass k I (diagonalUnion k G) ∧
    setIdealClass k I (diagonalInter k F) = setIdealClass k I (diagonalInter k G) := by
  constructor
  · have h := hI.quotient_diagonal_supremum hk hinit hF
    rw [he] at h
    exact h.unique (hI.quotient_diagonal_supremum hk hinit hG)
  · have h := hI.quotient_diagonal_infimum hk hinit hF
    rw [he] at h
    exact h.unique (hI.quotient_diagonal_infimum hk hinit hG)

/-- **Source:** Jech, Chapter 8, successor completeness of the quotient, p.93.
**Statement:** A normal ideal on an ordinal containing bounded initial segments has a cardinal-successor-complete power-set quotient under AC.
**Proof:** Select representatives of a small class family, enumerate them by the carrier with repetition, and use the diagonal supremum; complements supply infima.
**Formalization:** Includes empty families and actual surjection graphs; the conclusion quantifies over every internal quotient family.
**Axiom note:** Explicit Choice is used for representative selection and cardinal comparison with the Hartogs successor. -/
theorem IsNormalIdealOn.quotient_successor_complete {I k : V}
    (hI : IsNormalIdealOn I k) (hAC : AxiomOfChoice V) (hk : IsOrdinal k)
    (hinit : ∀ i, i ∈ˢ k → vsucc i ∈ˢ I) :
    IsKappaCompleteBooleanAlgebra hI.toIsIdealOn.quotientAlgebra (cardinalSuccessor k) := by
  apply kappaCompleteBooleanAlgebra_of_suprema
  intro H hH hsmall
  by_cases he : H = empty
  · subst H
    exact ⟨_, hI.toIsIdealOn.quotientAlgebra.empty_supremum⟩
  obtain ⟨F, hF, heq, hclasses⟩ := hI.toIsIdealOn.booleanIdeal.representative_family hAC hH
  change image (setIdealClass k I) F = H at hclasses
  have hFk : CardinalLE F k := heq.symm.cardinalLE.trans (cardinalLE_of_lt_successor hAC hsmall)
  have hne : ∃ X, X ∈ˢ F := by
    obtain ⟨U, hU⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨X, hX, _⟩ := mem_image.mp (hclasses.symm ▸ hU)
    exact ⟨X, hX⟩
  obtain ⟨g, hg⟩ := projectsOnto_of_cardinalLE hFk hne
  have hgP : IsFunctionFrom g k (power k) :=
    ⟨hg.1.1, hg.1.2.1, Subset.trans hg.1.2.2 hF⟩
  have hc : quotientSequence k I g = H := by
    rw [← hclasses]
    apply ext
    intro U
    constructor
    · intro hU
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
      exact mem_image.mpr ⟨value g i, function_value_mem hg.1 hi, rfl⟩
    · intro hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨i, hi, hiv⟩ := surjection_value_surjective hg hX
      exact mem_image.mpr ⟨i, hi, congrArg (setIdealClass k I) hiv.symm⟩
  refine ⟨setIdealClass k I (diagonalUnion k g), ?_⟩
  rw [← hc]
  exact hI.quotient_diagonal_supremum hk hinit hgP

/-- **Source:** Jech, Chapter 8, bounded members of the nonstationary ideal, p.93.
**Statement:** Every bounded subset of a positive limit ordinal is nonstationary.
**Proof:** Its complement contains the final-segment club above its supremum.
**Formalization:** Expresses the result as membership in the exact nonstationary carrier. -/
theorem bounded_mem_nonstationaryIdeal {k B : V} (hk : IsLimitOrdinal k)
    (hB : IsBoundedSubset B k) : B ∈ˢ nonstationaryIdeal k := by
  rw [nonstationaryIdeal_eq_dual]
  exact mem_dualFamily.mpr ⟨hB.1, bounded_complement_mem_clubFilter hk hB⟩

private theorem successor_mem_nonstationaryIdeal {k : V} (hk : IsRegularCardinal k)
    {i : V} (hi : i ∈ˢ k) : vsucc i ∈ˢ nonstationaryIdeal k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  apply bounded_mem_nonstationaryIdeal hlim
  refine ⟨hk.1.ordinal.succ_subset_iff.mpr hi, ?_⟩
  rw [(hk.1.ordinal.mem hi).union_succ]
  exact hi

/-- **Source:** Jech, Chapter 8, k-complete nonstationary quotient, p.93.
**Statement:** The actual Boolean algebra P(k)/INS is k-complete.
**Proof:** Apply the checked quotient-completeness theorem to the k-complete nonstationary ideal.
**Formalization:** Uses the shared quotient carrier and operations, with explicit Choice. -/
theorem nonstationaryQuotient_kappaComplete (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsKappaCompleteBooleanAlgebra (nonstationaryIdeal_isIdeal hk hu).quotientAlgebra k :=
  (nonstationaryIdeal_kappaComplete hAC hk hu).quotient_complete hk.1.ordinal hAC

/-- **Source:** Jech, Chapter 8, diagonal formulas modulo nonstationarity, p.93.
**Statement:** Diagonal union and intersection represent the supremum and infimum of a k-indexed family in P(k)/INS.
**Proof:** Specialize the normal-ideal formulas, since bounded initial segments are nonstationary.
**Formalization:** Both universal properties refer to the actual image family of quotient classes. -/
theorem nonstationaryQuotient_diagonal_bounds (hAC : AxiomOfChoice V) {k F : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hF : IsFunctionFrom F k (power k)) :
    IsBooleanSupremum (nonstationaryIdeal_isIdeal hk hu).quotientAlgebra
      (quotientSequence k (nonstationaryIdeal k) F)
      (setIdealClass k (nonstationaryIdeal k) (diagonalUnion k F)) ∧
    IsBooleanInfimum (nonstationaryIdeal_isIdeal hk hu).quotientAlgebra
      (quotientSequence k (nonstationaryIdeal k) F)
      (setIdealClass k (nonstationaryIdeal k) (diagonalInter k F)) :=
  ⟨(nonstationaryIdeal_normal hAC hk hu).quotient_diagonal_supremum hk.1.ordinal
    (fun _ hi => successor_mem_nonstationaryIdeal hk hi) hF,
   (nonstationaryIdeal_normal hAC hk hu).quotient_diagonal_infimum hk.1.ordinal
    (fun _ hi => successor_mem_nonstationaryIdeal hk hi) hF⟩

/-- **Source:** Jech, Chapter 8, stronger quotient completeness, p.93.
**Statement:** P(k)/INS is cardinal-successor-complete for every regular uncountable cardinal k under AC.
**Proof:** Its ideal is normal and contains all bounded initial segments, so apply the diagonal completeness theorem.
**Formalization:** This is the full k-plus completeness assertion for arbitrary internal class families, not just a sequence formula. -/
theorem nonstationaryQuotient_successorComplete (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsKappaCompleteBooleanAlgebra (nonstationaryIdeal_isIdeal hk hu).quotientAlgebra
      (cardinalSuccessor k) :=
  (nonstationaryIdeal_normal hAC hk hu).quotient_successor_complete hAC hk.1.ordinal
    (fun _ hi => successor_mem_nonstationaryIdeal hk hi)

end Jech.Chapter08
