import Jech.Chapter05.GraphHahnBanach

/-!
# Seminorm bounds and least operator norms

A seminorm on a coded vector space is a scalar-valued graph with the
triangle inequality and absolute homogeneity. Multiplying it by a
nonnegative scalar gives the sublinear graph for the dominated
extension theorem. Applying domination to a vector and its negative
recovers the absolute-value estimate for the extension.

For a norm, the ratios of absolute functional values to positive input
norms form a set of scalars. Adjoining zero gives a nonempty set even
when the initial domain consists only of the zero vector. The least
upper bound of this set is the least possible norm bound. An extension
at that bound preserves it, since every bound for the extension also
bounds its restriction.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04
open VectorSpaceGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, seminorm form of Hahn–Banach, p. 50.
**Definition:** The absolute value of a coded scalar negates it when it is strictly negative.
**Rationale:** Absolute homogeneity uses a nonnegative multiplier.
**Formalization:** The sign test and negation use the scalar order and field code. -/
noncomputable def VectorSpaceGraph.scalarAbs (S : V) (r : V → V → Prop) (a : V) : V := by
  classical
  exact if r a (FieldGraph.zero (scalarField S)) then FieldGraph.neg (scalarField S) a else a

/-- **Source:** Jech, Chapter 5, seminorm form of Hahn–Banach, p. 50.
**Definition:** A graph seminorm is nonnegative, satisfies the triangle inequality, and is absolutely homogeneous.
**Rationale:** A nonnegative multiple provides the sublinear bound in Hahn–Banach.
**Formalization:** All the values and arithmetic belong to the coded scalar field. -/
structure IsGraphSeminorm (S : V) (r : V → V → Prop) (N : V) : Prop where
  function : IsFunctionFrom N (carrier S) (FieldGraph.carrier (scalarField S))
  nonnegative : ∀ {x}, x ∈ˢ carrier S → OrderLE r (FieldGraph.zero (scalarField S)) (value N x)
  triangle : ∀ {x y}, x ∈ˢ carrier S → y ∈ˢ carrier S →
    OrderLE r (value N (add S x y)) (FieldGraph.add (scalarField S) (value N x) (value N y))
  homogeneous : ∀ {a x}, a ∈ˢ FieldGraph.carrier (scalarField S) → x ∈ˢ carrier S →
    value N (smul S a x) = FieldGraph.mul (scalarField S) (scalarAbs S r a) (value N x)

/-- **Source:** Jech, Chapter 5, normed-space form of Hahn–Banach, p. 50.
**Definition:** A graph norm is a graph seminorm that vanishes precisely at the zero vector.
**Rationale:** Definiteness distinguishes the inputs omitted from the norm ratio set.
**Formalization:** The zero condition is an equality of actual graph values. -/
structure IsGraphNorm (S : V) (r : V → V → Prop) (N : V) : Prop extends IsGraphSeminorm S r N where
  zero_iff : ∀ {x}, x ∈ˢ carrier S → (value N x = FieldGraph.zero (scalarField S) ↔ x = zero S)

namespace VectorSpaceGraph

variable {S : V} {r : V → V → Prop}
local notation "F" => scalarField S
local notation "K" => FieldGraph.carrier F
local notation "k₀" => FieldGraph.zero F
local notation "k₁" => FieldGraph.one F
local notation:65 a:65 " +ₖ " b:66 => FieldGraph.add F a b
local notation:70 a:70 " *ₖ " b:71 => FieldGraph.mul F a b
local notation:75 "−ₖ" a:75 => FieldGraph.neg F a
local notation "OrderedScalars" =>
  IsOrderedFieldOn r K k₀ k₁ (FieldGraph.add F) (FieldGraph.mul F) (FieldGraph.neg F) (FieldGraph.inv F)

private theorem scalarAbs_mem (hS : IsVectorSpaceGraph S) {a : V} (ha : a ∈ˢ K) :
    scalarAbs S r a ∈ˢ K := by
  unfold scalarAbs
  split
  · exact hS.scalars.neg_closed ha
  · exact ha

private theorem scalarAbs_of_nonneg (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a : V}
    (ha : a ∈ˢ K) (h : OrderLE r k₀ a) : scalarAbs S r a = a := by
  classical
  unfold scalarAbs
  apply ite_eq_right
  intro hn
  rcases h with h | h
  · exact hO.asymm hS.scalars.zero_mem ha h hn
  · exact hO.irrefl ha (h ▸ hn)

private theorem scalar_le_abs (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a : V}
    (ha : a ∈ˢ K) : OrderLE r a (scalarAbs S r a) := by
  unfold scalarAbs
  split
  · next h =>
    exact Or.inl (hO.trans ha hS.scalars.zero_mem (hS.scalars.neg_closed ha) h (scalar_zero_lt_neg hS hO ha h))
  · exact Or.inr rfl

private theorem scalarAbs_le_of_le_and_neg_le {a b : V}
    (ha : OrderLE r a b) (hna : OrderLE r (−ₖ a) b) : OrderLE r (scalarAbs S r a) b := by
  unfold scalarAbs
  split
  · exact hna
  · exact ha

private theorem scalarAbs_neg_one (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) :
    scalarAbs S r (−ₖ k₁) = k₁ := by
  classical
  have hF := hS.scalars
  have hn := hF.neg_closed hF.one_mem
  have ht := hO.add_lt_add_left hF.zero_mem hF.one_mem hn hO.zero_lt_one
  rw [hF.add_zero hn, hF.add_comm hn hF.one_mem, hF.add_neg hF.one_mem] at ht
  rw [scalarAbs, ite_eq_left ht, scalar_neg_neg hS hF.one_mem]

private theorem functional_neg {W f x : V} (hS : IsVectorSpaceGraph S)
    (hf : IsGraphLinearFunctional S W f) (hx : x ∈ˢ W) :
    value f (neg S x) = −ₖ (value f x) := by
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  have hx' := hf.subspace.subset x hx
  have h := hf.map_smul (hF.neg_closed hF.one_mem) hx
  rw [hE.neg_smul hF.one_mem hx', hE.one_smul hx', scalar_neg_mul hS hF.one_mem
    (function_value_mem hf.function hx), hF.one_mul (function_value_mem hf.function hx)] at h
  exact h

private theorem functional_zero {W f : V} (hS : IsVectorSpaceGraph S)
    (hf : IsGraphLinearFunctional S W f) : value f (zero S) = k₀ := by
  have h := hf.map_smul hS.scalars.zero_mem hf.subspace.zero_mem
  rwa [hS.toIsVectorSpaceOn.zero_smul hS.toIsVectorSpaceOn.zero_mem,
    hS.scalars.zero_mul (function_value_mem hf.function hf.subspace.zero_mem)] at h

private theorem seminorm_neg {N x : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hN : IsGraphSeminorm S r N) (hx : x ∈ˢ carrier S) : value N (neg S x) = value N x := by
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  have h := hN.homogeneous (hF.neg_closed hF.one_mem) hx
  rwa [hE.neg_smul hF.one_mem hx, hE.one_smul hx, scalarAbs_neg_one hS hO,
    hF.one_mul (function_value_mem hN.function hx)] at h

private noncomputable def scaledBound (S C N : V) : V :=
  graph (carrier S) (fun x => FieldGraph.mul (scalarField S) C (value N x))

private theorem scaledBound_value {C N x : V} (hx : x ∈ˢ carrier S) :
    value (scaledBound S C N) x = C *ₖ value N x :=
  value_graph_on _ _ hx

private theorem scalar_mul_mono_nonneg (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a b c : V}
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K) (hc0 : OrderLE r k₀ c) (hab : OrderLE r a b) :
    OrderLE r (c *ₖ a) (c *ₖ b) := by
  rcases hc0 with h | rfl
  · exact scalar_mul_mono_pos hS hO ha hb hc h hab
  · rw [hS.scalars.zero_mul ha, hS.scalars.zero_mul hb]
    exact Or.inr rfl

private theorem scaledBound_sublinear {N C : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hN : IsGraphSeminorm S r N) (hC : C ∈ˢ K) (hC0 : OrderLE r k₀ C) :
    IsGraphSublinear S r (scaledBound S C N) := by
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  refine ⟨graph_isFunctionFrom (fun _ hx => hF.mul_closed hC (function_value_mem hN.function hx)), ?_, ?_⟩
  · intro x y hx hy
    have hNx := function_value_mem hN.function hx
    have hNy := function_value_mem hN.function hy
    have hxy := hE.add_closed hx hy
    rw [scaledBound_value hxy, scaledBound_value hx, scaledBound_value hy, ← hF.mul_add hC hNx hNy]
    exact scalar_mul_mono_nonneg hS hO (function_value_mem hN.function hxy) (hF.add_closed hNx hNy)
      hC hC0 (hN.triangle hx hy)
  · intro a x ha ha0 hx
    have hNx := function_value_mem hN.function hx
    rw [scaledBound_value (hE.smul_closed ha hx), scaledBound_value hx, hN.homogeneous ha hx,
      scalarAbs_of_nonneg hS hO ha ha0, ← hF.mul_assoc hC ha hNx, hF.mul_comm hC ha, hF.mul_assoc ha hC hNx]

/-- **Source:** Jech, Chapter 5, a uniform bound in norm-preserving Hahn–Banach, p. 50.
**Definition:** The scalar is a functional bound if each absolute functional value is at most that scalar times the seminorm.
**Rationale:** This is the pointwise estimate preserved by extension.
**Formalization:** Functional, seminorm, absolute value and multiplication all use the coded scalar carrier. -/
def GraphFunctionalNormBound (S : V) (r : V → V → Prop) (f N W C : V) : Prop :=
  ∀ x, x ∈ˢ W → OrderLE r (scalarAbs S r (value f x)) (FieldGraph.mul (scalarField S) C (value N x))

/-- **Source:** Jech, Chapter 5, seminorm-bound Hahn–Banach, p. 50.
**Statement:** A linear functional bounded by a nonnegative multiple of a seminorm extends with the same bound.
**Proof:** Extend under the scaled sublinear graph, then apply domination at each vector and its negative.
**Formalization:** The result is an extending function graph over a complete ordered scalar field. -/
theorem hahnBanach_seminormBound {W f N C : V} (hAC : AxiomOfChoice V)
    (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) (hComplete : IsCompleteOrderOn r K)
    (hf : IsGraphLinearFunctional S W f) (hN : IsGraphSeminorm S r N)
    (hC : C ∈ˢ K) (hC0 : OrderLE r k₀ C) (hbound : GraphFunctionalNormBound S r f N W C) :
    ∃ g, IsGraphLinearFunctional S (carrier S) g ∧ f ⊆ˢ g ∧ GraphFunctionalNormBound S r g N (carrier S) C := by
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  have hp := scaledBound_sublinear hS hO hN hC hC0
  have hd : GraphFunctionalDominated r f (scaledBound S C N) W := by
    intro x hx
    have hfx := function_value_mem hf.function hx
    have hx' := hf.subspace.subset x hx
    rw [scaledBound_value hx']
    exact hO.le_trans hfx (scalarAbs_mem hS hfx) (hF.mul_closed hC (function_value_mem hN.function hx'))
      (scalar_le_abs hS hO hfx) (hbound x hx)
  obtain ⟨g, hg, hfg, hgd⟩ := hahnBanach_graph hAC hS hO hComplete hf hp hd
  refine ⟨g, hg, hfg, ?_⟩
  intro x hx
  have hpos := hgd x hx
  rw [scaledBound_value hx] at hpos
  have hneg := hgd (neg S x) (hE.neg_closed hx)
  rw [scaledBound_value (hE.neg_closed hx), seminorm_neg hS hO hN hx, functional_neg hS hg hx] at hneg
  exact scalarAbs_le_of_le_and_neg_le hpos hneg

private theorem scalar_inv_pos {a : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (ha : a ∈ˢ K) (hpos : r k₀ a) : r k₀ (FieldGraph.inv F a) := by
  have hF := hS.scalars
  have hi := hF.inv_closed ha
  have hm := hF.mul_inv_cancel ha (hO.ne_of_lt hF.zero_mem hpos).symm
  rcases hO.trichotomy hF.zero_mem hi with h | he | h
  · exact h
  · rw [← he, hF.mul_zero ha] at hm
    exact (hF.zero_ne_one hm).elim
  · have hh := scalar_mul_mono_pos hS hO hi hF.zero_mem ha hpos (Or.inl h)
    rw [hm, hF.mul_zero ha] at hh
    exact hh.elim (fun hn => (hO.asymm hF.zero_mem hF.one_mem hO.zero_lt_one hn).elim)
      (fun hn => (hF.zero_ne_one hn.symm).elim)

private noncomputable def normRatio (S : V) (r : V → V → Prop) (f N x : V) : V :=
  FieldGraph.mul (scalarField S) (scalarAbs S r (value f x)) (FieldGraph.inv (scalarField S) (value N x))

/-- **Source:** Jech, Chapter 5, operator norms in the Hahn–Banach application, p. 50.
**Definition:** The norm ratios consist of zero together with the absolute functional value
divided by the input norm at each input of positive norm.
**Rationale:** An upper bound on these ratios controls the functional uniformly.
**Formalization:** The ratios form an internal image of the separated positive-norm domain. -/
noncomputable def normRatios (S : V) (r : V → V → Prop) (f N W : V) : V :=
  binUnion (sing (FieldGraph.zero (scalarField S)))
    (image (normRatio S r f N) (sep W (fun x => r (FieldGraph.zero (scalarField S)) (value N x))))

private theorem normRatios_subset {W f N : V} (hS : IsVectorSpaceGraph S)
    (hf : IsGraphLinearFunctional S W f) (hN : IsGraphNorm S r N) : normRatios S r f N W ⊆ˢ K := by
  intro a ha
  rcases mem_binUnion.mp ha with h | h
  · exact (mem_sing.mp h).symm ▸ hS.scalars.zero_mem
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    have hxW := (mem_sep.mp hx).1
    exact hS.scalars.mul_closed (scalarAbs_mem hS (function_value_mem hf.function hxW))
      (hS.scalars.inv_closed (function_value_mem hN.function (hf.subspace.subset x hxW)))

/-- **Source:** Jech, Chapter 5, operator norms in the Hahn–Banach application, p. 50.
**Statement:** Among carrier elements, the upper bounds of the norm ratios are exactly the nonnegative bounds of the functional.
**Proof:** At a nonzero input norm, multiply or divide the inequality by the positive norm.
At norm zero, definiteness and linearity force the functional value to vanish.
**Formalization:** The inequalities use scalar order and products of the actual code. -/
theorem normRatios_upper_iff {W f N C : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hf : IsGraphLinearFunctional S W f) (hN : IsGraphNorm S r N) (hC : C ∈ˢ K) :
    IsUpperBoundOf r K (normRatios S r f N W) C ↔
      OrderLE r k₀ C ∧ GraphFunctionalNormBound S r f N W C := by
  classical
  have hF := hS.scalars
  constructor
  · intro hub
    have hC0 : OrderLE r k₀ C := Or.comm.mp (hub.2 _ (mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))))
    refine ⟨hC0, ?_⟩
    intro x hx
    have hx' := hf.subspace.subset x hx
    have hNx := function_value_mem hN.function hx'
    have hAbs := scalarAbs_mem (r := r) hS (function_value_mem hf.function hx)
    by_cases hNz : value N x = k₀
    · have he := (hN.zero_iff hx').mp hNz
      have hfz : value f x = k₀ := he.symm ▸ functional_zero hS hf
      rw [hfz, scalarAbs_of_nonneg hS hO hF.zero_mem (Or.inr rfl), hNz, hF.mul_zero hC]
      exact Or.inr rfl
    · have hpos := (hN.nonnegative hx').resolve_right (Ne.symm hNz)
      have hratio : normRatio S r f N x ∈ˢ normRatios S r f N W :=
        mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨x, mem_sep.mpr ⟨hx, hpos⟩, rfl⟩))
      have hle : OrderLE r (normRatio S r f N x) C := Or.comm.mp (hub.2 _ hratio)
      have hInv := hF.inv_closed hNx
      have h := scalar_mul_mono_pos hS hO (hF.mul_closed hAbs hInv) hC hNx hpos hle
      change OrderLE r (value N x *ₖ (scalarAbs S r (value f x) *ₖ FieldGraph.inv F (value N x)))
        (value N x *ₖ C) at h
      rw [hF.mul_comm hNx (hF.mul_closed hAbs hInv), hF.mul_assoc hAbs hInv hNx,
        hF.toIsFieldOn.inv_mul_cancel hNx hNz, hF.mul_one hAbs, hF.mul_comm hNx hC] at h
      exact h
  · rintro ⟨hC0, hbound⟩
    refine ⟨hC, ?_⟩
    intro a ha
    rcases mem_binUnion.mp ha with h | h
    · exact (mem_sing.mp h).symm ▸ Or.comm.mp hC0
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      have hxW := (mem_sep.mp hx).1
      have hpos := (mem_sep.mp hx).2
      have hNx := function_value_mem hN.function (hf.subspace.subset x hxW)
      have hAbs := scalarAbs_mem (r := r) hS (function_value_mem hf.function hxW)
      have hInv := hF.inv_closed hNx
      have hIpos := scalar_inv_pos hS hO hNx hpos
      have hnz := (hO.ne_of_lt hF.zero_mem hpos).symm
      have hh := scalar_mul_mono_pos hS hO hAbs (hF.mul_closed hC hNx) hInv hIpos (hbound x hxW)
      rw [hF.mul_comm hInv hAbs, hF.mul_comm hInv (hF.mul_closed hC hNx), hF.mul_assoc hC hNx hInv,
        hF.mul_inv_cancel hNx hnz, hF.mul_one hC] at hh
      exact Or.comm.mp hh

/-- **Source:** Jech, Chapter 5, the operator norm in the Hahn–Banach application, p. 50.
**Definition:** An operator norm is a nonnegative scalar bound for the functional that is at most every other such bound.
**Rationale:** This leastness condition identifies the numerical quantity preserved by extension.
**Formalization:** Every alternative bound is quantified over the coded scalar carrier. -/
def IsGraphFunctionalNorm (S : V) (r : V → V → Prop) (f N W C : V) : Prop :=
  C ∈ˢ FieldGraph.carrier (scalarField S) ∧ OrderLE r (FieldGraph.zero (scalarField S)) C ∧
    GraphFunctionalNormBound S r f N W C ∧
      ∀ D, D ∈ˢ FieldGraph.carrier (scalarField S) → OrderLE r (FieldGraph.zero (scalarField S)) D →
        GraphFunctionalNormBound S r f N W D → OrderLE r C D

/-- **Source:** Jech, Chapter 5, existence of the operator norm in Hahn–Banach, p. 50.
**Statement:** A bounded linear functional over a complete ordered scalar field has an actual least norm bound.
**Proof:** Take the supremum of the nonempty bounded set of ratios and translate upper bounds into functional estimates.
**Formalization:** Both the ratio set and the supremum are internal sets. -/
theorem functionalNorm_exists {W f N D : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hComplete : IsCompleteOrderOn r K) (hf : IsGraphLinearFunctional S W f)
    (hN : IsGraphNorm S r N) (hD : D ∈ˢ K) (hD0 : OrderLE r k₀ D)
    (hd : GraphFunctionalNormBound S r f N W D) : ∃ C, IsGraphFunctionalNorm S r f N W C := by
  obtain ⟨C, hC⟩ := hComplete.supremum (normRatios S r f N W) (normRatios_subset hS hf hN)
    ⟨k₀, mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))⟩
    ⟨D, (normRatios_upper_iff hS hO hf hN hD).mpr ⟨hD0, hd⟩⟩
  obtain ⟨hC0, hb⟩ := (normRatios_upper_iff hS hO hf hN hC.1.1).mp hC.1
  exact ⟨C, hC.1.1, hC0, hb, fun A hA hA0 ha =>
    Or.comm.mp (hC.2 A ((normRatios_upper_iff hS hO hf hN hA).mpr ⟨hA0, ha⟩))⟩

/-- **Source:** Jech, Chapter 5, norm-preserving Hahn–Banach, p. 50.
**Statement:** A bounded linear functional extends to the whole vector space with the same operator norm.
**Proof:** Extend at the least original bound, and compare every bound for the extending
functional with the old least bound by restricting to the original domain.
**Formalization:** The witness consists of an actual extending graph and a single norm scalar.
**Axiom note:** The explicit Choice premise is used in the dominated extension. -/
theorem hahnBanach_normPreserving {W f N : V} (hAC : AxiomOfChoice V)
    (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) (hComplete : IsCompleteOrderOn r K)
    (hf : IsGraphLinearFunctional S W f) (hN : IsGraphNorm S r N)
    (hbounded : ∃ D, D ∈ˢ K ∧ OrderLE r k₀ D ∧ GraphFunctionalNormBound S r f N W D) :
    ∃ g C, IsGraphLinearFunctional S (carrier S) g ∧ f ⊆ˢ g ∧
      IsGraphFunctionalNorm S r f N W C ∧ IsGraphFunctionalNorm S r g N (carrier S) C := by
  obtain ⟨D, hD, hD0, hd⟩ := hbounded
  obtain ⟨C, hC⟩ := functionalNorm_exists hS hO hComplete hf hN hD hD0 hd
  obtain ⟨g, hg, hfg, hgb⟩ := hahnBanach_seminormBound hAC hS hO hComplete hf
    hN.toIsGraphSeminorm hC.1 hC.2.1 hC.2.2.1
  refine ⟨g, C, hg, hfg, hC, hC.1, hC.2.1, hgb, ?_⟩
  intro A hA hA0 hga
  apply hC.2.2.2 A hA hA0
  intro x hx
  rw [FieldGraph.value_eq_of_graphSubset hf.function hg.function.1 hfg hx]
  exact hga x (hf.subspace.subset x hx)

end VectorSpaceGraph
end Jech.Chapter05
