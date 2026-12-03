import Jech.Chapter07.BooleanIdealQuotients

/-!
# Sets modulo an ideal

## From Boolean difference to inclusion modulo small sets

For an ideal $I$ on a set $S$, the Boolean algebra being quotiented
is the entire power set $\mathcal P(S)$. Its zero is the empty set,
its unit is $S$, and its operations are union, intersection, and
complement relative to $S$. The quotient therefore identifies two
subsets exactly when their symmetric difference belongs to $I$.

The elements of this quotient are actual sets of subsets of $S$.
The projection is an actual function graph. Its operations come
from the previously verified Boolean quotient construction; they
do not depend on a selected list of representatives.

The especially useful comparison is

$$[A]\le[B]\quad\Longleftrightarrow\quad A\setminus B\in I.$$

Thus quotient order means inclusion after an ideal-small error is
discarded. A class is zero exactly when its representative belongs
to the ideal. These statements explain why the positive quotient
classes in Chapter 8 correspond to sets that are positive for the
ideal, and why their order is inclusion modulo that ideal.

<details class="proof" markdown="1">
<summary>Proof of the set quotient criteria</summary>

If $A\subseteq S$, its Boolean difference from $B$ is
$A\cap(S\setminus B)=A\setminus B$. Apply this identity twice
to the generic symmetric-difference criterion and once to the
generic quotient-order criterion. The generic quotient theorem
already verifies all Boolean algebra laws, the onto projection,
and the zero-class criterion. Properness of the original ideal
supplies $S\ne\varnothing$, so the power-set algebra is nontrivial.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, equations (7.16)–(7.18), p.80;
Chapter 8, power-set quotients, p.93.
**Definition:** The actual Boolean quotient of the power set of S by I.
**Rationale:** This is the carrier denoted by P(S)/I in later arguments.
**Formalization:** Specializes the equivalence-class quotient, not a type quotient. -/
noncomputable def setIdealQuotient (S I : V) : V :=
  booleanIdealQuotient (power S) I binUnion inter (diff S)

/-- **Source:** Jech, Chapter 7, quotient classes in (7.17), p.80.
**Definition:** The class of A modulo I in the power-set algebra of S.
**Rationale:** Provides the actual set represented by the notation [A].
**Formalization:** Each class is a subset of the internal power set of S. -/
noncomputable def setIdealClass (S I A : V) : V :=
  booleanIdealClass (power S) I binUnion inter (diff S) A

/-- **Source:** Jech, Chapter 7, quotient join (7.17), p.80.
**Definition:** The quotient join induced by union of representatives.
**Rationale:** This is the binary sum of quotient classes.
**Formalization:** Uses the representative-independent internal operation. -/
noncomputable def setIdealJoin (S I : V) : V → V → V :=
  booleanIdealJoin (power S) I binUnion inter (diff S)

/-- **Source:** Jech, Chapter 7, quotient meet (7.17), p.80.
**Definition:** The quotient meet induced by intersection of representatives.
**Rationale:** This is the binary product of quotient classes.
**Formalization:** Uses the representative-independent internal operation. -/
noncomputable def setIdealMeet (S I : V) : V → V → V :=
  booleanIdealMeet (power S) I binUnion inter (diff S)

/-- **Source:** Jech, Chapter 7, quotient complement (7.17), p.80.
**Definition:** Complement of a quotient class relative to the unit class.
**Rationale:** It is induced by complement of representatives in S.
**Formalization:** The operation is the previously constructed unary class lift. -/
noncomputable def setIdealNeg (S I : V) : V → V :=
  booleanIdealNeg (power S) I binUnion inter (diff S)

/-- **Source:** Jech, Chapter 7, canonical quotient map (7.18), p.80.
**Definition:** The graph mapping every subset of S to its class modulo I.
**Rationale:** Realizes the quotient as the homomorphic image of the power set.
**Formalization:** Its domain is exactly power S. -/
noncomputable def setIdealProjection (S I : V) : V :=
  booleanIdealProjection (power S) I binUnion inter (diff S)

/-- **Source:** Jech, Chapter 7, set instance of Boolean difference (7.11), p.79.
**Statement:** Boolean difference in the power-set algebra is ordinary set difference.
**Proof:** Membership in A makes the extra carrier condition automatic.
**Formalization:** Only A being a subset of S is needed for the equality. -/
theorem booleanDifference_set {S A B : V} (hA : A ⊆ˢ S) :
    booleanDifference inter (diff S) A B = diff A B := by
  apply ext
  intro x
  change x ∈ˢ inter A (diff S B) ↔ x ∈ˢ diff A B
  rw [mem_inter, mem_diff, mem_diff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hA x h.1, h.2⟩⟩

/-- **Source:** Jech, Chapter 7, quotient algebra (7.17), p.80.
**Statement:** A proper ideal of subsets gives the specified nontrivial
Boolean algebra on the actual carrier P(S)/I.
**Proof:** Apply the generic ideal-quotient construction to the power-set algebra.
**Formalization:** Includes all laws and the distinct zero and unit classes. -/
theorem IsIdealOn.quotientAlgebra {I S : V} (hI : IsIdealOn I S) :
    IsBooleanAlgebraOn (setIdealQuotient S I)
      (setIdealClass S I empty) (setIdealClass S I S)
      (setIdealJoin S I) (setIdealMeet S I) (setIdealNeg S I) :=
  hI.booleanIdeal.quotientAlgebra

/-- **Source:** Jech, Chapter 7, class carrier in (7.17), p.80.
**Statement:** Every subset of S determines a member of P(S)/I.
**Proof:** Use that very subset as the representative in quotient membership.
**Formalization:** Holds for the actual quotient construction. -/
theorem setIdealClass_mem {S I A : V} (hA : A ⊆ˢ S) :
    setIdealClass S I A ∈ˢ setIdealQuotient S I :=
  mem_quotient.mpr ⟨A, mem_power.mpr hA, rfl⟩

/-- **Source:** Jech, Chapter 7, class representatives in (7.17), p.80.
**Statement:** Every quotient member is the class of a subset of S.
**Proof:** Unpack the actual quotient carrier.
**Formalization:** This is an existential representative for one class,
not a simultaneous selection of representatives. -/
theorem mem_setIdealQuotient {S I U : V} :
    U ∈ˢ setIdealQuotient S I ↔ ∃ A, A ⊆ˢ S ∧ U = setIdealClass S I A := by
  change U ∈ˢ quotient _ (power S) ↔ _
  rw [mem_quotient]
  simp only [mem_power]
  rfl

/-- **Source:** Jech, Chapter 7, equivalence modulo an ideal (7.16), p.80.
**Statement:** Two subsets have the same quotient class exactly when
their symmetric difference belongs to the ideal.
**Proof:** Rewrite both Boolean differences as ordinary differences.
**Formalization:** Uses binUnion of the two actual directed differences. -/
theorem IsIdealOn.class_eq_iff {I S A B : V} (hI : IsIdealOn I S)
    (hA : A ⊆ˢ S) (hB : B ⊆ˢ S) :
    setIdealClass S I A = setIdealClass S I B ↔
      binUnion (diff A B) (diff B A) ∈ˢ I := by
  have h := hI.booleanIdeal.class_eq_iff (mem_power.mpr hA) (mem_power.mpr hB)
  unfold booleanSymmetricDifference at h
  rw [booleanDifference_set hA, booleanDifference_set hB] at h
  exact h

/-- **Source:** Jech, Chapter 7, kernel of (7.18), p.80.
**Statement:** A subset has the zero class exactly when it belongs to I.
**Proof:** Specialize the generic zero-class criterion.
**Formalization:** States equality with the actual class of the empty set. -/
theorem IsIdealOn.class_zero_iff {I S A : V} (hI : IsIdealOn I S)
    (hA : A ⊆ˢ S) :
    setIdealClass S I A = setIdealClass S I empty ↔ A ∈ˢ I :=
  hI.booleanIdeal.class_zero_iff (mem_power.mpr hA)

/-- **Source:** Jech, Chapter 7, quotient order, p.80;
Chapter 8, inclusion modulo an ideal, p.93.
**Statement:** A quotient class is below another exactly when the
first representative minus the second belongs to the ideal.
**Proof:** Apply the generic order criterion and identify set difference.
**Formalization:** The order is derived from the actual quotient operations. -/
theorem IsIdealOn.quotient_le_iff {I S A B : V} (hI : IsIdealOn I S)
    (hA : A ⊆ˢ S) (hB : B ⊆ˢ S) :
    BooleanLE (setIdealClass S I empty) (setIdealMeet S I) (setIdealNeg S I)
      (setIdealClass S I A) (setIdealClass S I B) ↔ diff A B ∈ˢ I := by
  have h := hI.booleanIdeal.quotient_le_iff (mem_power.mpr hA) (mem_power.mpr hB)
  rw [booleanDifference_set hA] at h
  exact h

/-- **Source:** Jech, Chapter 7, quotient operations (7.17), p.80.
**Statement:** Join, meet and complement of classes are the classes
of union, intersection and relative complement.
**Proof:** Apply the verified operation equations for congruence classes.
**Formalization:** Each equality concerns the actual lifted operation. -/
theorem IsIdealOn.quotient_operations {I S A B : V} (hI : IsIdealOn I S)
    (hA : A ⊆ˢ S) (hB : B ⊆ˢ S) :
    setIdealJoin S I (setIdealClass S I A) (setIdealClass S I B) =
        setIdealClass S I (binUnion A B) ∧
    setIdealMeet S I (setIdealClass S I A) (setIdealClass S I B) =
        setIdealClass S I (inter A B) ∧
    setIdealNeg S I (setIdealClass S I A) = setIdealClass S I (diff S A) :=
  ⟨hI.booleanIdeal.congruence.join_class (mem_power.mpr hA) (mem_power.mpr hB),
    hI.booleanIdeal.congruence.meet_class (mem_power.mpr hA) (mem_power.mpr hB),
    hI.booleanIdeal.congruence.neg_class (mem_power.mpr hA)⟩

/-- **Source:** Jech, Chapter 7, canonical onto homomorphism (7.18), p.80.
**Statement:** The specified projection is a Boolean homomorphism
from the power-set algebra onto the actual quotient.
**Proof:** Specialize the generic canonical projection theorem.
**Formalization:** Includes its exact internal domain and range. -/
theorem IsIdealOn.projection_homomorphism {I S : V} (hI : IsIdealOn I S) :
    IsBooleanHomomorphism
      (setAlgebra_isBoolean (power_isSetAlgebra S) hI.carrier_ne_empty)
      hI.quotientAlgebra (setIdealProjection S I) ∧
    IsFunctionOnto (setIdealProjection S I) (power S) (setIdealQuotient S I) :=
  hI.booleanIdeal.projection_homomorphism

/-- **Source:** Jech, Chapter 7, projection evaluation (7.18), p.80.
**Statement:** The actual quotient projection maps a subset to its class.
**Proof:** Evaluate the defining internal graph.
**Formalization:** Requires exactly the subset condition for its domain. -/
theorem setIdealProjection_value {S I A : V} (hA : A ⊆ˢ S) :
    value (setIdealProjection S I) A = setIdealClass S I A :=
  booleanIdealProjection_value (mem_power.mpr hA)

end Jech.Chapter07
