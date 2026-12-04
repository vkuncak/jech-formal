import Jech.Chapter05.GraphHahnBanachReal
import Jech.Chapter05.LinearFunctionals

/-!
# Comparing the real Hahn–Banach formulations

The ordinal real field code has the established real carrier, and its
arithmetic agrees with the earlier cut operations. The non-strict order
of the code is inclusion of real cuts. These comparisons identify the
two formulations of linearity, sublinearity, and domination on the
same functional graphs.
-/

namespace Jech.Chapter05.VectorSpaceGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {S : V}
local notation "R" => (realOrdinalOrderedFieldGraph : V)
local notation "F" => scalarField S

private theorem realScalar_coordinates (hcode : F = pairFirst R) :
    FieldGraph.carrier F = realSet ∧ FieldGraph.zero F = realZero ∧ FieldGraph.one F = realOne := by
  rw [hcode, realOrdinalOrderedFieldGraph_eq]
  exact realOrderedFieldGraph_coordinates

private theorem realScalar_operations (hcode : F = pairFirst R) {x y : V}
    (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    FieldGraph.add F x y = realAdd x y ∧ FieldGraph.mul F x y = realMul x y := by
  rw [hcode, realOrdinalOrderedFieldGraph_eq]
  exact ⟨(realOrderedFieldGraph_operations hx hy).1, (realOrderedFieldGraph_operations hx hy).2.1⟩

/-- **Source:** Jech, Chapters 4 and 5, real order and Hahn–Banach, pp. 38, 50.
**Statement:** Non-strict comparison in the ordinal real code is inclusion of the established real cuts.
**Proof:** The order-graph comparison gives the same strict order, and equality handles the non-strict case.
**Formalization:** Both arguments belong to the same real carrier. -/
theorem ordinalReal_le_iff_subset {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    OrderLE (OrderedFieldGraph.lt R) x y ↔ x ⊆ˢ y := by
  have hlt : OrderedFieldGraph.lt R x y ↔ CutLT x y := by
    rw [realOrdinalOrderedFieldGraph_eq]
    exact (realOrderedFieldGraph_operations hx hy).2.2.2.2
  exact ((or_congr hlt Iff.rfl).trans Or.comm).trans cut_le_iff

/-- **Source:** Jech, Chapter 5, scalar operations in the real Hahn–Banach theorem, p. 50.
**Statement:** A vector-space code over the ordinal real field satisfies the established real vector-space predicate.
**Proof:** Transfer scalar membership, the scalar unit, and the two binary scalar operations by their exact equations.
**Formalization:** Both predicates have the same vector carrier and the same evaluated vector operations. -/
theorem realVectorSpaceOfCode (hS : IsVectorSpaceGraph S) (hcode : F = pairFirst R) :
    IsRealVectorSpaceOn (carrier S) (zero S) (add S) (neg S) (smul S) := by
  obtain ⟨hK, _, h₁⟩ := realScalar_coordinates hcode
  have h := hS.toIsVectorSpaceOn
  refine ⟨h.zero_mem, h.add_closed, h.neg_closed, ?_, h.add_assoc, h.add_comm, h.add_zero, h.add_neg,
    ?_, ?_, ?_, ?_⟩
  · intro a x ha hx
    exact h.smul_closed (hK.symm ▸ ha) hx
  · intro x hx
    exact h₁ ▸ h.one_smul hx
  · intro a b x ha hb hx
    have hh := h.mul_smul (hK.symm ▸ ha) (hK.symm ▸ hb) hx
    rwa [(realScalar_operations hcode ha hb).2] at hh
  · intro a x y ha hx hy
    exact h.smul_add (hK.symm ▸ ha) hx hy
  · intro a b x ha hb hx
    have hh := h.add_smul (hK.symm ▸ ha) (hK.symm ▸ hb) hx
    rwa [(realScalar_operations hcode ha hb).1] at hh

private theorem realSubspace_iff {W : V} (hS : IsVectorSpaceGraph S) (hcode : F = pairFirst R) :
    IsVectorGraphSubspace S W ↔ IsVectorSubspace (realVectorSpaceOfCode hS hcode) W := by
  have hK := (realScalar_coordinates hcode).1
  exact ⟨fun h => ⟨h.subset, h.zero_mem, h.add_mem, fun ha hx => h.smul_mem (hK.symm ▸ ha) hx⟩,
    fun h => ⟨h.subset, h.zero_mem, h.add_mem, fun ha hx => h.smul_mem (hK ▸ ha) hx⟩⟩

/-- **Source:** Jech, Chapter 5, real linear functionals in Hahn–Banach, p. 50.
**Statement:** A graph is linear for the coded real vector space exactly when it is linear for its corresponding established real space.
**Proof:** Compare the subspace and scalar carrier, then compare the scalar arithmetic in the two map laws.
**Formalization:** The two predicates use the identical functional graph. -/
theorem realLinearFunctional_iff {W f : V} (hS : IsVectorSpaceGraph S) (hcode : F = pairFirst R) :
    IsGraphLinearFunctional S W f ↔ IsRealLinearFunctional (realVectorSpaceOfCode hS hcode) W f := by
  have hK := (realScalar_coordinates hcode).1
  constructor
  · intro h
    have hf : IsFunctionFrom f W realSet := hK ▸ h.function
    refine ⟨(realSubspace_iff hS hcode).mp h.subspace, hf, ?_, ?_⟩
    · intro x y hx hy
      rw [h.map_add hx hy, (realScalar_operations hcode (function_value_mem hf hx) (function_value_mem hf hy)).1]
    · intro a x ha hx
      rw [h.map_smul (hK.symm ▸ ha) hx, (realScalar_operations hcode ha (function_value_mem hf hx)).2]
  · intro h
    refine ⟨(realSubspace_iff hS hcode).mpr h.subspace, hK.symm ▸ h.function, ?_, ?_⟩
    · intro x y hx hy
      rw [h.map_add hx hy, (realScalar_operations hcode (function_value_mem h.function hx)
        (function_value_mem h.function hy)).1]
    · intro a x ha hx
      have ha' : a ∈ˢ realSet := hK ▸ ha
      rw [h.map_smul ha' hx, (realScalar_operations hcode ha' (function_value_mem h.function hx)).2]

/-- **Source:** Jech, Chapter 5, real sublinear bounds in Hahn–Banach, p. 50.
**Statement:** The graph and established real sublinearity predicates agree on the same bound function.
**Proof:** Subadditivity and nonnegativity compare by cut inclusion, and homogeneity uses the exact scalar product.
**Formalization:** Both sides retain the same internal graph and vector carrier. -/
theorem realSublinear_iff {p : V} (hS : IsVectorSpaceGraph S) (hcode : F = pairFirst R) :
    IsGraphSublinear S (OrderedFieldGraph.lt R) p ↔ IsSublinearOn (realVectorSpaceOfCode hS hcode) p := by
  obtain ⟨hK, h₀, _⟩ := realScalar_coordinates hcode
  have hE := hS.toIsVectorSpaceOn
  constructor
  · intro h
    have hp : IsFunctionFrom p (carrier S) realSet := hK ▸ h.function
    refine ⟨hp, ?_, ?_⟩
    · intro x y hx hy
      have hpx := function_value_mem hp hx
      have hpy := function_value_mem hp hy
      apply (ordinalReal_le_iff_subset (function_value_mem hp (hE.add_closed hx hy))
        (realAdd_mem_realSet hpx hpy)).mp
      simpa only [(realScalar_operations hcode hpx hpy).1] using h.subadd hx hy
    · intro a x ha hpos hx
      have hpos' := (ordinalReal_le_iff_subset real_zero_one_mem.1 ha).mpr hpos
      have hh := h.homogeneous (hK.symm ▸ ha) (h₀.symm ▸ hpos') hx
      rwa [(realScalar_operations hcode ha (function_value_mem hp hx)).2] at hh
  · intro h
    refine ⟨hK.symm ▸ h.function, ?_, ?_⟩
    · intro x y hx hy
      have hpx := function_value_mem h.function hx
      have hpy := function_value_mem h.function hy
      rw [(realScalar_operations hcode hpx hpy).1]
      exact (ordinalReal_le_iff_subset (function_value_mem h.function (hE.add_closed hx hy))
        (realAdd_mem_realSet hpx hpy)).mpr (h.subadd hx hy)
    · intro a x ha hpos hx
      have ha' : a ∈ˢ realSet := hK ▸ ha
      have hpos' := (ordinalReal_le_iff_subset real_zero_one_mem.1 ha').mp (h₀ ▸ hpos)
      rw [(realScalar_operations hcode ha' (function_value_mem h.function hx)).2]
      exact h.homogeneous ha' hpos' hx

/-- **Source:** Jech, Chapter 5, real domination in Hahn–Banach, p. 50.
**Statement:** Domination of real-valued graphs in the ordinal order agrees with pointwise cut inclusion.
**Proof:** Compare the scalar values at each point of the specified domain.
**Formalization:** The comparison uses the same two graphs. -/
theorem realDominated_iff {E W f p : V} (hWE : W ⊆ˢ E)
    (hf : IsFunctionFrom f W realSet) (hp : IsFunctionFrom p E realSet) :
    GraphFunctionalDominated (OrderedFieldGraph.lt R) f p W ↔ FunctionalDominatedOn f p W := by
  constructor
  · intro h x hx
    exact (ordinalReal_le_iff_subset (function_value_mem hf hx) (function_value_mem hp (hWE x hx))).mp (h x hx)
  · intro h x hx
    exact (ordinalReal_le_iff_subset (function_value_mem hf hx) (function_value_mem hp (hWE x hx))).mpr (h x hx)

end Jech.Chapter05.VectorSpaceGraph
