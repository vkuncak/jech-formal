import Jech.Chapter07.BooleanCuts

/-!
# The complete Boolean algebra of regular cuts

## Operations on the constructed carrier

Let $\widehat B$ be the set of all regular cuts in $B^+$.
It is a set because it is separated from $\mathcal P(B^+)$.
Its operations are

$$U\wedge W=U\cap W,\qquad
  U\vee W=(U\cup W)^{\perp\perp},\qquad -U=U^\perp.$$

The bar over the union in the source denotes regularization;
ordinary union alone need not be regular. Zero is the empty cut
and one is the whole positive carrier. All operations above are
internal set assignments and will satisfy every axiom of
Definition 7.9.

The order of this algebra is exactly inclusion. Its arbitrary
product is relative intersection in $B^+$, and its arbitrary sum
is the regularization of the union. Consequently it is complete.
This verifies the algebra construction that the source leaves
to the reader in the proof of Theorem 7.13.

<details class="proof" markdown="1">
<summary>Proof of all algebra laws and completeness</summary>

Regularization is the least regular enlargement. It follows that
regularized union is the least regular upper bound of its operands.
This gives commutativity, associativity and the absorption laws
together with the corresponding intersection properties.

The proved finite-intersection law for regularization gives
$U\cap(W\vee T)=(U\cap W)\vee(U\cap T)$.
The dual distributive law follows by expanding
$(U\vee W)\cap(U\vee T)$ and using associativity and absorption.
The orthogonal of a union is the intersection of the orthogonals.
Thus $U\cap U^\perp$ is empty, and the orthogonal of
$U\cup U^\perp$ is empty, making its regularization the whole
positive carrier. Nontriviality follows because the original unit
is a positive point of that carrier.

After the Boolean laws are established, the meet comparison
criterion says $U\le W$ exactly when $U\cap W=U$, which is
equivalent to inclusion. Arbitrary relative intersections were
proved regular. Regularization of a family union contains every
member and lies in every regular upper bound. These are precisely
the required infimum and supremum properties, including the empty
family.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, completion carrier in Theorem 7.13, p.83.
**Definition:** The actual set of all regular cuts in the positive carrier.
**Rationale:** This is the underlying set of the constructed complete algebra.
**Formalization:** Separation bounds it by the internal power set of B positive. -/
noncomputable def regularCutAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  sep (power (booleanPositive B zero)) (fun U => IsRegularBooleanCut hB U)

/-- **Source:** Jech, Chapter 7, membership in the completion carrier, p.83.
**Statement:** A set belongs to the constructed carrier exactly when it is a regular cut.
**Proof:** The cut's own carrier condition supplies power-set membership.
**Formalization:** Identifies the actual separated carrier's predicate. -/
theorem mem_regularCutAlgebra {hB : IsBooleanAlgebraOn B zero one join meet neg} {U : V} :
    U ∈ˢ regularCutAlgebra hB ↔ IsRegularBooleanCut hB U :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1.1, h⟩⟩

/-- **Source:** Jech, Chapter 7, join of regular cuts, p.83.
**Definition:** The join is the regularization of the union.
**Rationale:** It is the least regular cut above both operands.
**Formalization:** Retains the regularization bar in the printed source formula. -/
noncomputable def regularCutJoin (hB : IsBooleanAlgebraOn B zero one join meet neg) (U W : V) : V :=
  booleanRegularization hB (binUnion U W)

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, completion endpoints, p.83.
**Statement:** The empty cut and the entire positive carrier belong to the regular-cut algebra.
**Proof:** They are the principal cuts of zero and one, which are regular.
**Formalization:** Proves both actual distinguished endpoint memberships. -/
theorem regularCutAlgebra_endpoints (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    (empty : V) ∈ˢ regularCutAlgebra hB ∧ booleanPositive B zero ∈ˢ regularCutAlgebra hB := by
  constructor
  · rw [← (booleanPrincipalCut_endpoints hB).1]
    exact mem_regularCutAlgebra.mpr (booleanPrincipalCut_isRegular hB.zero_mem)
  · rw [← (booleanPrincipalCut_endpoints hB).2]
    exact mem_regularCutAlgebra.mpr (booleanPrincipalCut_isRegular hB.one_mem)

/-- **Source:** Jech, Chapter 7, meet closure of regular cuts, p.83.
**Statement:** The intersection of two regular-cut algebra members is a member.
**Proof:** Its regularization is the intersection of their fixed regularizations.
**Formalization:** Verifies the actual meet operation stays in the carrier. -/
theorem regularCutAlgebra_inter {U W : V} (hU : U ∈ˢ regularCutAlgebra hB)
    (hW : W ∈ˢ regularCutAlgebra hB) : inter U W ∈ˢ regularCutAlgebra hB := by
  have hu := mem_regularCutAlgebra.mp hU
  have hw := mem_regularCutAlgebra.mp hW
  apply mem_regularCutAlgebra.mpr
  refine ⟨booleanCut_inter hu.1 hw.1, ?_⟩
  rw [booleanRegularization_inter hu.1 hw.1, hu.2, hw.2]

/-- **Source:** Jech, Chapter 7, join closure of regular cuts, p.83.
**Statement:** The regularized union of two regular-cut members is a member.
**Proof:** Their union is bounded by the positive carrier, and every such regularization is regular.
**Formalization:** Checks the actual proposed join operation. -/
theorem regularCutAlgebra_join {U W : V} (hU : U ∈ˢ regularCutAlgebra hB)
    (hW : W ∈ˢ regularCutAlgebra hB) : regularCutJoin hB U W ∈ˢ regularCutAlgebra hB := by
  apply mem_regularCutAlgebra.mpr
  apply booleanRegularization_isRegular
  intro p hp
  exact (mem_binUnion.mp hp).elim ((mem_regularCutAlgebra.mp hU).1.1 p)
    ((mem_regularCutAlgebra.mp hW).1.1 p)

/-- **Source:** Jech, Chapter 7, complement closure of regular cuts, p.83.
**Statement:** The orthogonal of a regular cut belongs to the regular-cut algebra.
**Proof:** An orthogonal of a bounded family is regular by the triple-orthogonal identity.
**Formalization:** Supplies actual closure of the complement operation. -/
theorem regularCutAlgebra_neg {U : V} (hU : U ∈ˢ regularCutAlgebra hB) :
    booleanOrthogonal hB U ∈ˢ regularCutAlgebra hB :=
  mem_regularCutAlgebra.mpr (booleanOrthogonal_isRegular (mem_regularCutAlgebra.mp hU).1.1)

/-- **Source:** Jech, Chapter 7, join upper bounds for cuts, p.83.
**Statement:** Each regular-cut operand is contained in its join with the other.
**Proof:** The union is contained in its regularization.
**Formalization:** Records both actual subset inclusions. -/
theorem subset_regularCutJoin {U W : V} (hU : U ∈ˢ regularCutAlgebra hB)
    (hW : W ∈ˢ regularCutAlgebra hB) :
    U ⊆ˢ regularCutJoin hB U W ∧ W ⊆ˢ regularCutJoin hB U W := by
  have hbound := (booleanCut_union (mem_regularCutAlgebra.mp hU).1
    (mem_regularCutAlgebra.mp hW).1).1
  have hreg := subset_booleanRegularization (hB := hB) hbound
  exact ⟨fun p hp => hreg p (mem_binUnion.mpr (Or.inl hp)),
    fun p hp => hreg p (mem_binUnion.mpr (Or.inr hp))⟩

/-- **Source:** Jech, Chapter 7, leastness of the regular-cut join, p.83.
**Statement:** A regular cut containing both operands contains their join.
**Proof:** Apply leastness of regularization to the union inclusion.
**Formalization:** This is the join universal property in subset form. -/
theorem regularCutJoin_le {U W T : V} (hT : T ∈ˢ regularCutAlgebra hB)
    (hUT : U ⊆ˢ T) (hWT : W ⊆ˢ T) : regularCutJoin hB U W ⊆ˢ T :=
  booleanRegularization_least (mem_regularCutAlgebra.mp hT)
    (fun p hp => (mem_binUnion.mp hp).elim (hUT p) (hWT p))

/-- **Source:** Jech, Chapter 7, join commutativity in the completion, p.83.
**Statement:** The constructed join is commutative.
**Proof:** Ordinary union is commutative before regularization.
**Formalization:** Proves the equality for the specified internal assignment. -/
theorem regularCutJoin_comm (U W : V) : regularCutJoin hB U W = regularCutJoin hB W U := by
  apply congrArg (booleanRegularization hB)
  apply ext
  intro p
  rw [mem_binUnion, mem_binUnion]
  exact Or.comm

/-- **Source:** Jech, Chapter 7, join associativity in the completion, p.83.
**Statement:** The constructed join is associative on regular cuts.
**Proof:** In each direction use the join universal property to bound all three operands.
**Formalization:** Closure of the intermediate joins is proved before the comparison. -/
theorem regularCutJoin_assoc {U W T : V} (hU : U ∈ˢ regularCutAlgebra hB)
    (hW : W ∈ˢ regularCutAlgebra hB) (hT : T ∈ˢ regularCutAlgebra hB) :
    regularCutJoin hB (regularCutJoin hB U W) T =
      regularCutJoin hB U (regularCutJoin hB W T) := by
  have hUW := regularCutAlgebra_join hU hW
  have hWT := regularCutAlgebra_join hW hT
  have hL := regularCutAlgebra_join hUW hT
  have hR := regularCutAlgebra_join hU hWT
  apply Subset.antisymm
  · apply regularCutJoin_le hR
    · apply regularCutJoin_le hR (subset_regularCutJoin hU hWT).1
      exact Subset.trans (subset_regularCutJoin hW hT).1 (subset_regularCutJoin hU hWT).2
    · exact Subset.trans (subset_regularCutJoin hW hT).2 (subset_regularCutJoin hU hWT).2
  · apply regularCutJoin_le hL
    · exact Subset.trans (subset_regularCutJoin hU hW).1 (subset_regularCutJoin hUW hT).1
    · apply regularCutJoin_le hL
      · exact Subset.trans (subset_regularCutJoin hU hW).2 (subset_regularCutJoin hUW hT).1
      · exact (subset_regularCutJoin hUW hT).2

/-- **Source:** Jech, Chapter 7, absorption laws in the completion, p.83.
**Statement:** Intersection with a join and join with an intersection
satisfy both absorption identities.
**Proof:** Use the actual subset inclusions and join leastness.
**Formalization:** Supplies both source absorption axioms without assuming a Boolean structure. -/
theorem regularCut_absorption {U W : V} (hU : U ∈ˢ regularCutAlgebra hB)
    (hW : W ∈ˢ regularCutAlgebra hB) :
    inter U (regularCutJoin hB U W) = U ∧ regularCutJoin hB U (inter U W) = U := by
  constructor
  · apply Subset.antisymm (inter_subset_left _ _)
    intro p hp
    exact mem_inter.mpr ⟨hp, (subset_regularCutJoin hU hW).1 p hp⟩
  · exact Subset.antisymm (regularCutJoin_le hU (Subset.refl U) (inter_subset_left U W))
      (subset_regularCutJoin hU (regularCutAlgebra_inter hU hW)).1

/-- **Source:** Jech, Chapter 7, distributivity of the regular-cut completion, p.83.
**Statement:** Intersection with a cut distributes over the constructed join.
**Proof:** Use preservation of finite intersections by regularization,
then ordinary distributivity of intersection over union.
**Formalization:** Proves the first distributive axiom from the actual cut operations. -/
theorem regularCut_meet_join_distrib {U W T : V}
    (hU : U ∈ˢ regularCutAlgebra hB) (hW : W ∈ˢ regularCutAlgebra hB)
    (hT : T ∈ˢ regularCutAlgebra hB) :
    inter U (regularCutJoin hB W T) =
      regularCutJoin hB (inter U W) (inter U T) := by
  have hu := mem_regularCutAlgebra.mp hU
  have hw := mem_regularCutAlgebra.mp hW
  have ht := mem_regularCutAlgebra.mp hT
  have hdist : inter U (binUnion W T) = binUnion (inter U W) (inter U T) := by
    apply ext
    intro p
    simp only [mem_inter, mem_binUnion]
    grind
  change inter U (booleanRegularization hB (binUnion W T)) = _
  rw [← hu.2, ← booleanRegularization_inter hu.1 (booleanCut_union hw.1 ht.1)]
  rw [hdist, hu.2]
  rfl

/-- **Source:** Jech, Chapter 7, dual distributivity in the completion, p.83.
**Statement:** Constructed join with a cut distributes over intersection.
**Proof:** Expand the intersection of the two joins with the first
distributive law, then apply associativity and absorption.
**Formalization:** Checks the second displayed Boolean distributive axiom. -/
theorem regularCut_join_meet_distrib {U W T : V}
    (hU : U ∈ˢ regularCutAlgebra hB) (hW : W ∈ˢ regularCutAlgebra hB)
    (hT : T ∈ˢ regularCutAlgebra hB) :
    regularCutJoin hB U (inter W T) =
      inter (regularCutJoin hB U W) (regularCutJoin hB U T) := by
  symm
  calc
    inter (regularCutJoin hB U W) (regularCutJoin hB U T) =
        regularCutJoin hB (inter (regularCutJoin hB U W) U)
          (inter (regularCutJoin hB U W) T) :=
      regularCut_meet_join_distrib (regularCutAlgebra_join hU hW) hU hT
    _ = regularCutJoin hB U (inter T (regularCutJoin hB U W)) := by
      rw [inter_comm (regularCutJoin hB U W) U, (regularCut_absorption hU hW).1,
        inter_comm (regularCutJoin hB U W) T]
    _ = regularCutJoin hB U (regularCutJoin hB (inter T U) (inter T W)) := by
      rw [regularCut_meet_join_distrib hT hU hW]
    _ = regularCutJoin hB (regularCutJoin hB U (inter T U)) (inter T W) :=
      (regularCutJoin_assoc hU (regularCutAlgebra_inter hT hU)
        (regularCutAlgebra_inter hT hW)).symm
    _ = regularCutJoin hB U (inter W T) := by
      rw [inter_comm T U, (regularCut_absorption hU hT).2, inter_comm T W]

/-- **Source:** Jech, Chapter 7, complement laws in the completion, p.83.
**Statement:** A regular cut meets its orthogonal in zero and joins it to the whole carrier.
**Proof:** Their intersection is empty; the orthogonal of their union
is empty, whose orthogonal is the entire positive carrier.
**Formalization:** Supplies both complement axioms for the constructed operations. -/
theorem regularCut_complement_laws {U : V} (hU : U ∈ˢ regularCutAlgebra hB) :
    regularCutJoin hB U (booleanOrthogonal hB U) = booleanPositive B zero ∧
      inter U (booleanOrthogonal hB U) = empty := by
  have hu := mem_regularCutAlgebra.mp hU
  have hi := booleanOrthogonal_intersection_empty (hB := hB) hu.1.1
  refine ⟨?_, hi⟩
  have ho : booleanOrthogonal hB (binUnion U (booleanOrthogonal hB U)) = empty := by
    rw [booleanOrthogonal_union]
    change inter (booleanOrthogonal hB U) (booleanRegularization hB U) = empty
    rw [hu.2, inter_comm]
    exact hi
  change booleanOrthogonal hB (booleanOrthogonal hB (binUnion U (booleanOrthogonal hB U))) = _
  rw [ho, (booleanOrthogonal_endpoints hB).1]

/-- **Source:** Jech, Chapter 7, Boolean algebra verification in Theorem 7.13, p.83.
**Statement:** The actual regular-cut carrier, endpoints and specified
operations satisfy every axiom of a nontrivial Boolean algebra.
**Proof:** Assemble the verified closure, lattice, distributivity and
complement laws; the original unit witnesses a positive point.
**Formalization:** No Boolean law is assumed for the completion construction. -/
theorem regularCut_isBooleanAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanAlgebraOn (regularCutAlgebra hB) empty (booleanPositive B zero)
      (regularCutJoin hB) inter (booleanOrthogonal hB) := by
  refine { zero_mem := (regularCutAlgebra_endpoints hB).1
           one_mem := (regularCutAlgebra_endpoints hB).2
           zero_ne_one := ?_
           join_closed := regularCutAlgebra_join
           meet_closed := regularCutAlgebra_inter
           neg_closed := regularCutAlgebra_neg
           join_comm := fun {_ _} _ _ => regularCutJoin_comm _ _
           meet_comm := fun {_ _} _ _ => inter_comm _ _
           join_assoc := regularCutJoin_assoc
           meet_assoc := ?_
           meet_join_distrib := regularCut_meet_join_distrib
           join_meet_distrib := regularCut_join_meet_distrib
           meet_join_absorb := fun {_ _} hU hW => (regularCut_absorption hU hW).1
           join_meet_absorb := fun {_ _} hU hW => (regularCut_absorption hU hW).2
           join_neg := fun {_} hU => (regularCut_complement_laws hU).1
           meet_neg := fun {_} hU => (regularCut_complement_laws hU).2 }
  · intro he
    exact not_mem_empty one (he.symm ▸ hB.one_positive)
  · intro U W T _ _ _
    apply ext
    intro p
    simp only [mem_inter]
    grind

/-- **Source:** Jech, Chapter 7, inclusion order of the completion, p.83.
**Statement:** Boolean order in the constructed algebra is exactly subset inclusion.
**Proof:** The meet comparison criterion says intersection with the
second operand equals the first, which is precisely inclusion.
**Formalization:** Identifies the order derived from the constructed Boolean operations. -/
theorem regularCut_le_iff_subset {U W : V} (hU : U ∈ˢ regularCutAlgebra hB)
    (hW : W ∈ˢ regularCutAlgebra hB) :
    BooleanLE empty inter (booleanOrthogonal hB) U W ↔ U ⊆ˢ W := by
  rw [(regularCut_isBooleanAlgebra hB).le_iff_meet_eq hU hW]
  constructor
  · intro he p hp
    exact (mem_inter.mp (he.symm ▸ hp)).2
  · intro hsub
    apply Subset.antisymm (inter_subset_left U W)
    exact fun p hp => mem_inter.mpr ⟨hp, hsub p hp⟩

/-- **Source:** Jech, Chapter 7, arbitrary sums in the completion, p.83.
**Statement:** The regularization of a family union is its supremum in the completed algebra.
**Proof:** Extensivity bounds all members; least regular enlargement
lies inside every regular upper bound.
**Formalization:** The family, union and regularization are actual internal sets. -/
theorem regularCut_supremum {F : V} (hF : F ⊆ˢ regularCutAlgebra hB) :
    IsBooleanSupremum (regularCut_isBooleanAlgebra hB) F
      (booleanRegularization hB (sUnion F)) := by
  have hbound : sUnion F ⊆ˢ booleanPositive B zero := by
    intro p hp
    obtain ⟨U, hU, hp⟩ := mem_sUnion.mp hp
    exact (mem_regularCutAlgebra.mp (hF U hU)).1.1 p hp
  have hsup := mem_regularCutAlgebra.mpr (booleanRegularization_isRegular (hB := hB) hbound)
  refine ⟨hF, hsup, ?_, ?_⟩
  · intro U hU
    apply (regularCut_le_iff_subset (hF U hU) hsup).mpr
    exact Subset.trans (subset_union_of_mem hU) (subset_booleanRegularization hbound)
  · intro W hW hu
    apply (regularCut_le_iff_subset hsup hW).mpr
    apply booleanRegularization_least (mem_regularCutAlgebra.mp hW)
    intro p hp
    obtain ⟨U, hU, hp⟩ := mem_sUnion.mp hp
    exact (regularCut_le_iff_subset (hF U hU) hW).mp (hu U hU) p hp

/-- **Source:** Jech, Chapter 7, arbitrary products in the completion, p.83.
**Statement:** The relative intersection of a regular-cut family is its infimum.
**Proof:** It is a regular cut, lies in every family member, and contains every common lower bound.
**Formalization:** Includes the empty product, the entire positive carrier. -/
theorem regularCut_infimum {F : V} (hF : F ⊆ˢ regularCutAlgebra hB) :
    IsBooleanInfimum (regularCut_isBooleanAlgebra hB) F
      (familyInter (booleanPositive B zero) F) := by
  have hinf := mem_regularCutAlgebra.mpr
    (regularBooleanCut_familyInter (fun U hU => mem_regularCutAlgebra.mp (hF U hU)))
  refine ⟨hF, hinf, ?_, ?_⟩
  · intro U hU
    apply (regularCut_le_iff_subset hinf (hF U hU)).mpr
    exact fun p hp => (mem_familyInter.mp hp).2 U hU
  · intro W hW hl
    apply (regularCut_le_iff_subset hW hinf).mpr
    intro p hp
    refine mem_familyInter.mpr ⟨(mem_regularCutAlgebra.mp hW).1.1 p hp, ?_⟩
    intro U hU
    exact (regularCut_le_iff_subset hW (hF U hU)).mp (hl U hU) p hp

/-- **Source:** Jech, Chapter 7, completeness in Theorem 7.13, p.83.
**Statement:** The actual Boolean algebra of regular cuts is complete.
**Proof:** Exhibit regularized union and relative intersection for every carrier family.
**Formalization:** Proves both arbitrary bounds rather than assuming them in the structure. -/
theorem regularCut_complete (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsCompleteBooleanAlgebra (regularCut_isBooleanAlgebra hB) := by
  intro F hF
  exact ⟨⟨booleanRegularization hB (sUnion F), regularCut_supremum hF⟩,
    ⟨familyInter (booleanPositive B zero) F, regularCut_infimum hF⟩⟩

end Jech.Chapter07
