import Jech.Chapter04.DyadicCylinderWeights
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.RationalOrdinalOrderedField

/-!
# Dyadic cylinder weights as real cuts

The ordinal rational weights embed into the established real carrier
as their principal lower cuts. Their rational multiplication law gives
the real product law. The same cuts recover the numerical cylinder
probability formula at every internal finite length.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, empty cylinder in equation (4.10), p.44.
**Statement:** The dyadic cut at zero length is the real unit.
**Proof:** Its rational code is one, and the ordinal principal cut agrees with the established embedding.
**Formalization:** Gives exact equality in the existing real carrier. -/
theorem dyadicCylinderCut_zero : dyadicCylinderCut (empty : V) = realOne := by
  rw [dyadicCylinderCut, dyadicCylinderWeight_zero]
  change realOrdinalNat (vsucc (empty : V)) = realOne
  rw [realOrdinalNat_eq (vsucc_mem_omega empty_mem_omega)]
  exact realNat_vnat 1

/-- **Source:** Jech, Chapter 4, cylinder probabilities used in equation (4.10), p.44.
**Statement:** The dyadic cut at a finite length belongs to the real carrier.
**Proof:** Its reduced ordinal rational corresponds to the same principal rational cut.
**Formalization:** Combines the ordinal membership proof and exact carrier comparison. -/
theorem dyadicCylinderCut_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicCylinderCut n ∈ˢ (realSet : V) := by
  rw [dyadicCylinderCut, ordinalRationalPrincipalCut_eq (dyadicCylinderWeight_mem hn)]
  exact rationalReal_mem ((rationalOrdinalSet_eq_rationalSet (V := V)) ▸ dyadicCylinderWeight_mem hn)

/-- **Source:** Jech, Chapter 4, finite product in equation (4.10), p.44.
**Statement:** The real product of dyadic weights is the dyadic weight at the sum of their lengths.
**Proof:** The principal-cut embedding preserves multiplication, and ordinal rational multiplication adds the exponents.
**Formalization:** Uses the ordinal rational product theorem before comparing to the existing real operations. -/
theorem dyadicCylinderCut_mul {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    realMul (dyadicCylinderCut m) (dyadicCylinderCut n) = dyadicCylinderCut (ordinalAdd m n) := by
  have hm' : dyadicCylinderWeight m ∈ˢ (rationalSet : V) :=
    (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ dyadicCylinderWeight_mem hm
  have hn' : dyadicCylinderWeight n ∈ˢ (rationalSet : V) :=
    (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ dyadicCylinderWeight_mem hn
  unfold dyadicCylinderCut
  rw [ordinalRationalPrincipalCut_eq (dyadicCylinderWeight_mem hm),
    ordinalRationalPrincipalCut_eq (dyadicCylinderWeight_mem hn),
    ordinalRationalPrincipalCut_eq (dyadicCylinderWeight_mem (ordinalAdd_mem_omega hm hn)),
    (rationalReal_mul_inv hm' hn').1, ← rationalOrdinalMul_eq hm' hn', dyadicCylinderWeight_mul hm hn]

/-- **Source:** Jech, Chapter 4, numerical cylinder probability in equation (4.10), p.44.
**Statement:** The ordinal dyadic cut equals the principal cut of the reciprocal numerical power of two.
**Proof:** Compare the unit at zero and use the dyadic radius comparison at successors.
**Formalization:** The decoded exponent appears only in the comparison with the numerical expression. -/
theorem dyadicCylinderCut_numeral {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicCylinderCut n = realOfRat (1 / (2 ^ naturalValue n)) := by
  by_cases he : n = empty
  · subst n
    rw [dyadicCylinderCut_zero]
    change (realOfRat 1 : V) = realOfRat (1 / (2 ^ naturalValue (vnat 0 : V)))
    rw [naturalValue_vnat, Rat.pow_zero]
    congr 1
    grind
  · obtain ⟨k, hk, rfl⟩ := natural_is_successor hn he
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hk
    rw [dyadicCylinderCut_succ, dyadicOrdinalRadius_eq (vnat_mem_omega k), dyadicRadius_vnat]
    change (realOfRat (1 / (2 ^ (k + 1))) : V) =
      realOfRat (1 / (2 ^ naturalValue (vnat (k + 1) : V)))
    rw [naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, positivity of binary cylinder weights, p.44.
**Statement:** The dyadic cut of every internal finite length is positive.
**Proof:** At zero it is the real unit, and at a successor it is a positive dyadic radius.
**Formalization:** Positivity compares actual real cuts. -/
theorem dyadicCylinderCut_pos {n : V} (hn : n ∈ˢ (omega : V)) :
    RealLT realZero (dyadicCylinderCut n) := by
  by_cases he : n = empty
  · rw [he, dyadicCylinderCut_zero]
    exact (real_orderedField (V := V)).zero_lt_one
  · obtain ⟨k, hk, rfl⟩ := natural_is_successor hn he
    rw [dyadicCylinderCut_succ]
    exact dyadicOrdinalRadius_pos hk

/-- **Source:** Jech, Chapter 4, monotonicity of binary cylinder weights, p.44.
**Statement:** A longer internal finite length gives a smaller or equal dyadic cut.
**Proof:** Positive lengths use decreasing ordinal dyadic radii, each bounded above by the unit weight at zero.
**Formalization:** The comparison of lengths and the comparison of cuts are both internal set inclusions. -/
theorem dyadicCylinderCut_antitone {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ omega)
    (h : m ⊆ˢ n) : dyadicCylinderCut n ⊆ˢ dyadicCylinderCut m := by
  by_cases hn0 : n = empty
  · subst n
    have hm0 : m = empty := eq_empty (fun i hi => not_mem_empty i (h i hi))
    rw [hm0]
    exact Subset.refl _
  · obtain ⟨k, hk, rfl⟩ := natural_is_successor hn hn0
    by_cases hm0 : m = empty
    · rw [hm0, dyadicCylinderCut_zero, dyadicCylinderCut_succ]
      exact dyadicOrdinalRadius_le_one hk
    · obtain ⟨j, hj, rfl⟩ := natural_is_successor hm hm0
      have hjk : j ⊆ˢ k := by
        rcases mem_vsucc.mp (h j (self_mem_vsucc j)) with hlt | rfl
        · exact (ordinal_natural hk).subset_of_mem hlt
        · exact Subset.refl _
      rw [dyadicCylinderCut_succ, dyadicCylinderCut_succ]
      exact dyadicOrdinalRadius_antitone hj hk hjk

/-- **Source:** Jech, Chapter 4, binary cylinder splitting, p.44.
**Statement:** The sum of two dyadic cuts at successor length equals the dyadic cut at the preceding length.
**Proof:** Principal cuts preserve addition, and ordinal rational weights satisfy the doubling identity.
**Formalization:** The addition is the actual operation on the existing real carrier. -/
theorem dyadicCylinderCut_double {n : V} (hn : n ∈ˢ (omega : V)) :
    realAdd (dyadicCylinderCut (vsucc n)) (dyadicCylinderCut (vsucc n)) = dyadicCylinderCut n := by
  have h := dyadicCylinderWeight_mem (vsucc_mem_omega hn)
  have h' : dyadicCylinderWeight (vsucc n) ∈ˢ (rationalSet : V) :=
    (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ h
  unfold dyadicCylinderCut
  rw [ordinalRationalPrincipalCut_eq h, ordinalRationalPrincipalCut_eq (dyadicCylinderWeight_mem hn),
    (rationalReal_add_neg h' h').1, ← rationalOrdinalAdd_eq h' h', dyadicCylinderWeight_double hn]

end Jech.Chapter04
