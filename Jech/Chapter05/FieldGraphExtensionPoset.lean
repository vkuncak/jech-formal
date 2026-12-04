import Jech.Chapter05.FieldGraphs
import Jech.Chapter05.FieldGraphChainFunctions

/-!
# Graph-coded field extensions

A larger field can keep the points of the old field and extend each
operation graph. With a fixed reservoir, the field code belongs to a
finite product of bounded sets. The upper bound of a chain is given by
the unions of the carriers and graphs. Each field law has only finitely
many inputs, so its verification takes place at a single stage.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** A field inclusion leaves the constants fixed and extends the
carrier and operation graphs.
**Rationale:** This identifies the old points with the very same sets in the
larger field.
**Formalization:** All coordinates are sets and every comparison is an equality
or a subset relation between those sets. -/
structure IsFieldGraphInclusion (F G : V) : Prop where
  carrier : FieldGraph.carrier F ⊆ˢ FieldGraph.carrier G
  zero_eq : FieldGraph.zero F = FieldGraph.zero G
  one_eq : FieldGraph.one F = FieldGraph.one G
  addGraph : FieldGraph.addGraph F ⊆ˢ FieldGraph.addGraph G
  mulGraph : FieldGraph.mulGraph F ⊆ˢ FieldGraph.mulGraph G
  negGraph : FieldGraph.negGraph F ⊆ˢ FieldGraph.negGraph G
  invGraph : FieldGraph.invGraph F ⊆ˢ FieldGraph.invGraph G

namespace IsFieldGraphInclusion

variable {F G H : V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Every code includes itself.
**Proof:** Use reflexivity on each coordinate.
**Formalization:** No condition on the code is needed. -/
theorem refl (F : V) : IsFieldGraphInclusion F F :=
  ⟨fun _ h => h, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Consecutive inclusions compose.
**Proof:** Compose equalities of constants and inclusions of the other coordinates.
**Formalization:** This relation is transitive on arbitrary codes. -/
theorem trans (h : IsFieldGraphInclusion F G) (h' : IsFieldGraphInclusion G H) :
    IsFieldGraphInclusion F H :=
  ⟨fun x hx => h'.carrier x (h.carrier x hx), h.zero_eq.trans h'.zero_eq, h.one_eq.trans h'.one_eq,
    fun x hx => h'.addGraph x (h.addGraph x hx), fun x hx => h'.mulGraph x (h.mulGraph x hx),
    fun x hx => h'.negGraph x (h.negGraph x hx), fun x hx => h'.invGraph x (h.invGraph x hx)⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Field codes that include each other are equal.
**Proof:** Equal coordinates yield equal ordered tuples.
**Formalization:** Validity supplies exact reconstruction of the original codes. -/
theorem antisymm (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (h : IsFieldGraphInclusion F G) (h' : IsFieldGraphInclusion G F) : F = G := by
  calc
    F = FieldGraph.encode (FieldGraph.carrier F) (FieldGraph.zero F) (FieldGraph.one F)
          (FieldGraph.addGraph F) (FieldGraph.mulGraph F) (FieldGraph.negGraph F) (FieldGraph.invGraph F) :=
      hF.exactCode.symm
    _ = FieldGraph.encode (FieldGraph.carrier G) (FieldGraph.zero G) (FieldGraph.one G)
          (FieldGraph.addGraph G) (FieldGraph.mulGraph G) (FieldGraph.negGraph G) (FieldGraph.invGraph G) := by
      rw [Subset.antisymm h.carrier h'.carrier, h.zero_eq, h.one_eq, Subset.antisymm h.addGraph h'.addGraph,
        Subset.antisymm h.mulGraph h'.mulGraph, Subset.antisymm h.negGraph h'.negGraph,
        Subset.antisymm h.invGraph h'.invGraph]
    _ = G := hG.exactCode

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Field inclusion preserves addition on carrier members.
**Proof:** The graph pair for the old value belongs to the larger graph.
**Formalization:** The domain witness is the pair of the two input members. -/
theorem add_eq (h : IsFieldGraphInclusion F G) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    {x y : V} (hx : x ∈ˢ FieldGraph.carrier F) (hy : y ∈ˢ FieldGraph.carrier F) :
    FieldGraph.add F x y = FieldGraph.add G x y :=
  FieldGraph.value_eq_of_graphSubset hF.add_isFunction hG.add_isFunction.1 h.addGraph
    (kpair_mem_prod.mpr ⟨hx, hy⟩)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Field inclusion preserves multiplication on carrier members.
**Proof:** The graph pair for the old value belongs to the larger graph.
**Formalization:** The domain witness is the pair of the two input members. -/
theorem mul_eq (h : IsFieldGraphInclusion F G) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    {x y : V} (hx : x ∈ˢ FieldGraph.carrier F) (hy : y ∈ˢ FieldGraph.carrier F) :
    FieldGraph.mul F x y = FieldGraph.mul G x y :=
  FieldGraph.value_eq_of_graphSubset hF.mul_isFunction hG.mul_isFunction.1 h.mulGraph
    (kpair_mem_prod.mpr ⟨hx, hy⟩)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Field inclusion preserves negation on carrier members.
**Proof:** Use the unchanged old graph pair.
**Formalization:** The unary graph has domain the old carrier. -/
theorem neg_eq (h : IsFieldGraphInclusion F G) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    {x : V} (hx : x ∈ˢ FieldGraph.carrier F) : FieldGraph.neg F x = FieldGraph.neg G x :=
  FieldGraph.value_eq_of_graphSubset hF.neg_isFunction hG.neg_isFunction.1 h.negGraph hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Field inclusion preserves reciprocals on carrier members.
**Proof:** Use the unchanged old graph pair.
**Formalization:** The unary graph has domain the old carrier, including zero. -/
theorem inv_eq (h : IsFieldGraphInclusion F G) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    {x : V} (hx : x ∈ˢ FieldGraph.carrier F) : FieldGraph.inv F x = FieldGraph.inv G x :=
  FieldGraph.value_eq_of_graphSubset hF.inv_isFunction hG.inv_isFunction.1 h.invGraph hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Agreement of operations on the smaller carrier implies
inclusion of the field codes when their constants agree.
**Proof:** A graph pair in the smaller field consists of an input
and the common output. It therefore belongs to the larger graph.
**Formalization:** The conclusion is a relation on the actual graph coordinates. -/
theorem of_values (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (hsub : FieldGraph.carrier F ⊆ˢ FieldGraph.carrier G)
    (hzero : FieldGraph.zero F = FieldGraph.zero G) (hone : FieldGraph.one F = FieldGraph.one G)
    (hadd : ∀ x y, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      FieldGraph.add F x y = FieldGraph.add G x y)
    (hmul : ∀ x y, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      FieldGraph.mul F x y = FieldGraph.mul G x y)
    (hneg : ∀ x, x ∈ˢ FieldGraph.carrier F → FieldGraph.neg F x = FieldGraph.neg G x)
    (hinv : ∀ x, x ∈ˢ FieldGraph.carrier F → FieldGraph.inv F x = FieldGraph.inv G x) :
    IsFieldGraphInclusion F G := by
  have hu {f g : V} (hf : IsFunctionFrom f (FieldGraph.carrier F) (FieldGraph.carrier F))
      (hg : IsFunctionFrom g (FieldGraph.carrier G) (FieldGraph.carrier G))
      (he : ∀ x, x ∈ˢ FieldGraph.carrier F → value f x = value g x) : f ⊆ˢ g := by
    apply (function_subset_iff hf.1 hg.1).mpr
    rw [hf.2.1, hg.2.1]
    exact ⟨hsub, he⟩
  have hb {f g : V}
      (hf : IsFunctionFrom f (prod (FieldGraph.carrier F) (FieldGraph.carrier F)) (FieldGraph.carrier F))
      (hg : IsFunctionFrom g (prod (FieldGraph.carrier G) (FieldGraph.carrier G)) (FieldGraph.carrier G))
      (he : ∀ x y, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
        value f (kpair x y) = value g (kpair x y)) : f ⊆ˢ g := by
    apply (function_subset_iff hf.1 hg.1).mpr
    rw [hf.2.1, hg.2.1]
    constructor
    · intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      exact kpair_mem_prod.mpr ⟨hsub _ hx, hsub _ hy⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      exact he x y hx hy
  exact ⟨hsub, hzero, hone, hb hF.add_isFunction hG.add_isFunction hadd,
    hb hF.mul_isFunction hG.mul_isFunction hmul, hu hF.neg_isFunction hG.neg_isFunction hneg,
    hu hF.inv_isFunction hG.inv_isFunction hinv⟩

end IsFieldGraphInclusion

namespace FieldGraph

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** Union the carriers and operation graphs of a set of field codes.
**Rationale:** On an inclusion chain, this code extends each stage.
**Formalization:** The constants are explicit and should agree with the
constants at every stage. -/
noncomputable def chainUnion (C z o : V) : V :=
  encode (familyUnion C carrier) z o (familyUnion C addGraph) (familyUnion C mulGraph)
    (familyUnion C negGraph) (familyUnion C invGraph)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A member of a chain-union carrier belongs to a stage.
**Proof:** Read the carrier of the union code.
**Formalization:** The witness stage belongs to the given internal chain. -/
theorem mem_chainUnion_carrier {C z o x : V} :
    x ∈ˢ carrier (chainUnion C z o) ↔ ∃ F, F ∈ˢ C ∧ x ∈ˢ carrier F := by
  simpa only [chainUnion, carrier_encode] using
    (mem_familyUnion (C := C) (x := x) (A := carrier))

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The union extends each of its stages whose constants match.
**Proof:** Include the carrier and operation graphs in their unions.
**Formalization:** This graph assertion makes sense before checking field laws. -/
theorem chainUnion_inclusion {C z o F : V} (hF : F ∈ˢ C)
    (hz : zero F = z) (ho : one F = o) : IsFieldGraphInclusion F (chainUnion C z o) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => mem_chainUnion_carrier.mpr ⟨F, hF, hx⟩
  · simpa only [chainUnion, zero_encode] using hz
  · simpa only [chainUnion, one_encode] using ho
  · simp only [chainUnion, addGraph_encode]
    exact fun x hx => mem_familyUnion.mpr ⟨F, hF, hx⟩
  · simp only [chainUnion, mulGraph_encode]
    exact fun x hx => mem_familyUnion.mpr ⟨F, hF, hx⟩
  · simp only [chainUnion, negGraph_encode]
    exact fun x hx => mem_familyUnion.mpr ⟨F, hF, hx⟩
  · simp only [chainUnion, invGraph_encode]
    exact fun x hx => mem_familyUnion.mpr ⟨F, hF, hx⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A nonempty chain of compatible internal fields has a union field.
**Proof:** The compatible operation graphs have functional unions. Every
field identity reduces to its validity at a stage containing its inputs.
**Formalization:** Both the carrier and all operation graphs are actual
unions in the set universe. -/
theorem chainUnion_isFieldGraph {C z o : V} (hne : ∃ F, F ∈ˢ C)
    (hfields : ∀ F, F ∈ˢ C → IsFieldGraph F)
    (hconst : ∀ F, F ∈ˢ C → zero F = z ∧ one F = o)
    (hcompare : ∀ F G, F ∈ˢ C → G ∈ˢ C →
      IsFieldGraphInclusion F G ∨ IsFieldGraphInclusion G F) :
    IsFieldGraph (chainUnion C z o) := by
  let U := chainUnion C z o
  have eCarrier : carrier U = familyUnion C carrier := by simp [U, chainUnion]
  have eZero : zero U = z := by simp [U, chainUnion]
  have eOne : one U = o := by simp [U, chainUnion]
  have incl (F : V) (hF : F ∈ˢ C) : IsFieldGraphInclusion F U :=
    chainUnion_inclusion hF (hconst F hF).1 (hconst F hF).2
  have cmp (p : V → V) (mono : ∀ F G, IsFieldGraphInclusion F G → p F ⊆ˢ p G)
      (F G : V) (hF : F ∈ˢ C) (hG : G ∈ˢ C) : p F ⊆ˢ p G ∨ p G ⊆ˢ p F :=
    (hcompare F G hF hG).imp (mono F G) (mono G F)
  have cmpC := cmp carrier (fun _ _ h => h.carrier)
  have hprod := familyUnion_prod_self cmpC
  have hAdd : IsFunctionFrom (addGraph U) (prod (carrier U) (carrier U)) (carrier U) := by
    have h := familyUnion_isFunctionFrom (fun F hF => (hfields F hF).add_isFunction)
      (cmp addGraph (fun _ _ e => e.addGraph))
    rw [hprod] at h
    simpa only [U, chainUnion, carrier_encode, addGraph_encode] using h
  have hMul : IsFunctionFrom (mulGraph U) (prod (carrier U) (carrier U)) (carrier U) := by
    have h := familyUnion_isFunctionFrom (fun F hF => (hfields F hF).mul_isFunction)
      (cmp mulGraph (fun _ _ e => e.mulGraph))
    rw [hprod] at h
    simpa only [U, chainUnion, carrier_encode, mulGraph_encode] using h
  have hNeg : IsFunctionFrom (negGraph U) (carrier U) (carrier U) := by
    have h := familyUnion_isFunctionFrom (fun F hF => (hfields F hF).neg_isFunction)
      (cmp negGraph (fun _ _ e => e.negGraph))
    simpa only [U, chainUnion, carrier_encode, negGraph_encode] using h
  have hInv : IsFunctionFrom (invGraph U) (carrier U) (carrier U) := by
    have h := familyUnion_isFunctionFrom (fun F hF => (hfields F hF).inv_isFunction)
      (cmp invGraph (fun _ _ e => e.invGraph))
    simpa only [U, chainUnion, carrier_encode, invGraph_encode] using h
  have locateOne (x : V) (hx : x ∈ˢ carrier U) : ∃ F, F ∈ˢ C ∧ x ∈ˢ carrier F :=
    mem_chainUnion_carrier.mp hx
  have locateTwo (x y : V) (hx : x ∈ˢ carrier U) (hy : y ∈ˢ carrier U) :
      ∃ F, F ∈ˢ C ∧ x ∈ˢ carrier F ∧ y ∈ˢ carrier F := by
    rw [eCarrier] at hx hy
    exact locateTwo_familyUnion cmpC hx hy
  have locateThree (x y t : V) (hx : x ∈ˢ carrier U) (hy : y ∈ˢ carrier U)
      (ht : t ∈ˢ carrier U) :
      ∃ F, F ∈ˢ C ∧ x ∈ˢ carrier F ∧ y ∈ˢ carrier F ∧ t ∈ˢ carrier F := by
    rw [eCarrier] at hx hy ht
    exact locateThree_familyUnion cmpC hx hy ht
  have add_e {F x y : V} (hF : F ∈ˢ C) (hx : x ∈ˢ carrier F) (hy : y ∈ˢ carrier F) :
      add U x y = add F x y :=
    (value_eq_of_graphSubset (hfields F hF).add_isFunction hAdd.1 (incl F hF).addGraph
      (kpair_mem_prod.mpr ⟨hx, hy⟩)).symm
  have mul_e {F x y : V} (hF : F ∈ˢ C) (hx : x ∈ˢ carrier F) (hy : y ∈ˢ carrier F) :
      mul U x y = mul F x y :=
    (value_eq_of_graphSubset (hfields F hF).mul_isFunction hMul.1 (incl F hF).mulGraph
      (kpair_mem_prod.mpr ⟨hx, hy⟩)).symm
  have neg_e {F x : V} (hF : F ∈ˢ C) (hx : x ∈ˢ carrier F) : neg U x = neg F x :=
    (value_eq_of_graphSubset (hfields F hF).neg_isFunction hNeg.1 (incl F hF).negGraph hx).symm
  have inv_e {F x : V} (hF : F ∈ˢ C) (hx : x ∈ˢ carrier F) : inv U x = inv F x :=
    (value_eq_of_graphSubset (hfields F hF).inv_isFunction hInv.1 (incl F hF).invGraph hx).symm
  have zero_e {F : V} (hF : F ∈ˢ C) : zero U = zero F := (incl F hF).zero_eq.symm
  have one_e {F : V} (hF : F ∈ˢ C) : one U = one F := (incl F hF).one_eq.symm
  obtain ⟨F₀, h₀⟩ := hne
  change IsFieldGraph U
  refine {
    exactCode := by simp [U, chainUnion]
    add_isFunction := hAdd
    mul_isFunction := hMul
    neg_isFunction := hNeg
    inv_isFunction := hInv
    zero_mem := (zero_e h₀).symm ▸ (incl F₀ h₀).carrier _ (hfields F₀ h₀).zero_mem
    one_mem := (one_e h₀).symm ▸ (incl F₀ h₀).carrier _ (hfields F₀ h₀).one_mem
    zero_ne_one := by rw [zero_e h₀, one_e h₀]; exact (hfields F₀ h₀).zero_ne_one
    add_closed := ?_
    mul_closed := ?_
    neg_closed := ?_
    add_comm := ?_
    add_assoc := ?_
    add_zero := ?_
    zero_add := ?_
    add_neg := ?_
    mul_comm := ?_
    mul_assoc := ?_
    mul_one := ?_
    one_mul := ?_
    mul_zero := ?_
    zero_mul := ?_
    mul_add := ?_
    add_mul := ?_
    inv_closed := ?_
    inv_zero := ?_
    mul_inv_cancel := ?_ }
  · intro x y hx hy
    exact hAdd.2.2 _ (value_mem_ran hAdd.1 (hAdd.2.1.symm ▸ kpair_mem_prod.mpr ⟨hx, hy⟩))
  · intro x y hx hy
    exact hMul.2.2 _ (value_mem_ran hMul.1 (hMul.2.1.symm ▸ kpair_mem_prod.mpr ⟨hx, hy⟩))
  · intro x hx
    exact hNeg.2.2 _ (value_mem_ran hNeg.1 (hNeg.2.1.symm ▸ hx))
  · intro x y hx hy
    obtain ⟨F, hF, hx, hy⟩ := locateTwo x y hx hy
    rw [add_e hF hx hy, add_e hF hy hx, (hfields F hF).add_comm hx hy]
  · intro x y t hx hy ht
    obtain ⟨F, hF, hx, hy, ht⟩ := locateThree x y t hx hy ht
    let f := hfields F hF
    rw [add_e hF hx hy, add_e hF hy ht, add_e hF (f.add_closed hx hy) ht, add_e hF hx (f.add_closed hy ht)]
    exact f.add_assoc hx hy ht
  · intro x hx
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    rw [zero_e hF, add_e hF hx (hfields F hF).zero_mem]
    exact (hfields F hF).add_zero hx
  · intro x hx
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    rw [zero_e hF, add_e hF (hfields F hF).zero_mem hx]
    exact (hfields F hF).zero_add hx
  · intro x hx
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    rw [neg_e hF hx, add_e hF hx ((hfields F hF).neg_closed hx), zero_e hF]
    exact (hfields F hF).add_neg hx
  · intro x y hx hy
    obtain ⟨F, hF, hx, hy⟩ := locateTwo x y hx hy
    rw [mul_e hF hx hy, mul_e hF hy hx, (hfields F hF).mul_comm hx hy]
  · intro x y t hx hy ht
    obtain ⟨F, hF, hx, hy, ht⟩ := locateThree x y t hx hy ht
    let f := hfields F hF
    rw [mul_e hF hx hy, mul_e hF hy ht, mul_e hF (f.mul_closed hx hy) ht, mul_e hF hx (f.mul_closed hy ht)]
    exact f.mul_assoc hx hy ht
  · intro x hx
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    rw [one_e hF, mul_e hF hx (hfields F hF).one_mem]
    exact (hfields F hF).mul_one hx
  · intro x hx
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    rw [one_e hF, mul_e hF (hfields F hF).one_mem hx]
    exact (hfields F hF).one_mul hx
  · intro x hx
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    rw [zero_e hF, mul_e hF hx (hfields F hF).zero_mem]
    exact (hfields F hF).mul_zero hx
  · intro x hx
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    rw [zero_e hF, mul_e hF (hfields F hF).zero_mem hx]
    exact (hfields F hF).zero_mul hx
  · intro x y t hx hy ht
    obtain ⟨F, hF, hx, hy, ht⟩ := locateThree x y t hx hy ht
    let f := hfields F hF
    rw [add_e hF hy ht, mul_e hF hx (f.add_closed hy ht), mul_e hF hx hy, mul_e hF hx ht,
      add_e hF (f.mul_closed hx hy) (f.mul_closed hx ht)]
    exact f.mul_add hx hy ht
  · intro x y t hx hy ht
    obtain ⟨F, hF, hx, hy, ht⟩ := locateThree x y t hx hy ht
    let f := hfields F hF
    rw [add_e hF hx hy, mul_e hF (f.add_closed hx hy) ht, mul_e hF hx ht, mul_e hF hy ht,
      add_e hF (f.mul_closed hx ht) (f.mul_closed hy ht)]
    exact f.add_mul hx hy ht
  · intro x hx
    exact hInv.2.2 _ (value_mem_ran hInv.1 (hInv.2.1.symm ▸ hx))
  · rw [zero_e h₀, inv_e h₀ (hfields F₀ h₀).zero_mem]
    exact (hfields F₀ h₀).inv_zero
  · intro x hx hn
    obtain ⟨F, hF, hx⟩ := locateOne x hx
    let f := hfields F hF
    rw [zero_e hF] at hn
    rw [inv_e hF hx, mul_e hF hx (f.inv_closed hx), one_e hF]
    exact f.mul_inv_cancel hx hn

end FieldGraph

private noncomputable def fieldGraphBounds (S : V) : V :=
  let bin := power (prod (prod S S) S)
  let una := power (prod S S)
  prod (power S) (prod S (prod S (prod bin (prod bin (prod una una)))))

private theorem product_mono {A B C D : V} (ha : A ⊆ˢ C) (hb : B ⊆ˢ D) :
    prod A B ⊆ˢ prod C D := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  exact kpair_mem_prod.mpr ⟨ha x hx, hb y hy⟩

private theorem fieldGraph_mem_bounds {F S : V} (hF : IsFieldGraph F)
    (hS : FieldGraph.carrier F ⊆ˢ S) : F ∈ˢ fieldGraphBounds S := by
  have hb {g : V} (h : IsFunctionFrom g (prod (FieldGraph.carrier F) (FieldGraph.carrier F))
      (FieldGraph.carrier F)) : g ∈ˢ power (prod (prod S S) S) :=
    mem_power.mpr (fun x hx => product_mono (product_mono hS hS) hS x (function_subset_prod h x hx))
  have hu {g : V} (h : IsFunctionFrom g (FieldGraph.carrier F) (FieldGraph.carrier F)) :
      g ∈ˢ power (prod S S) :=
    mem_power.mpr (fun x hx => product_mono hS hS x (function_subset_prod h x hx))
  have hh : FieldGraph.encode (FieldGraph.carrier F) (FieldGraph.zero F) (FieldGraph.one F)
      (FieldGraph.addGraph F) (FieldGraph.mulGraph F) (FieldGraph.negGraph F) (FieldGraph.invGraph F)
      ∈ˢ fieldGraphBounds S :=
    kpair_mem_prod.mpr ⟨mem_power.mpr hS, kpair_mem_prod.mpr ⟨hS _ hF.zero_mem,
      kpair_mem_prod.mpr ⟨hS _ hF.one_mem, kpair_mem_prod.mpr ⟨hb hF.add_isFunction,
      kpair_mem_prod.mpr ⟨hb hF.mul_isFunction,
      kpair_mem_prod.mpr ⟨hu hF.neg_isFunction, hu hF.inv_isFunction⟩⟩⟩⟩⟩⟩
  rwa [hF.exactCode] at hh

private noncomputable def graphFieldCandidates (K S : V) (good : V → V → Prop) : V :=
  sep (fieldGraphBounds S) (fun F => IsFieldGraph F ∧ IsFieldGraphInclusion K F ∧
    FieldGraph.carrier F ⊆ˢ S ∧ ∀ x, x ∈ˢ FieldGraph.carrier F → good F x)

private theorem mem_graphFieldCandidates {K S F : V} {good : V → V → Prop} :
    F ∈ˢ graphFieldCandidates K S good ↔
      IsFieldGraph F ∧ IsFieldGraphInclusion K F ∧ FieldGraph.carrier F ⊆ˢ S ∧
        ∀ x, x ∈ˢ FieldGraph.carrier F → good F x := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · intro h
    exact mem_sep.mpr ⟨fieldGraph_mem_bounds h.1 h.2.2.1, h⟩

private def strictGraphFieldInclusion (F G : V) : Prop :=
  IsFieldGraphInclusion F G ∧ F ≠ G

private theorem strictGraphFieldInclusion_order (K S : V) (good : V → V → Prop) :
    IsStrictOrderOn strictGraphFieldInclusion (graphFieldCandidates K S good) := by
  constructor
  · intro F _ hi
    exact hi.2 rfl
  · intro F G H hF hG _ hFG hGH
    refine ⟨hFG.1.trans hGH.1, ?_⟩
    intro he
    exact hFG.2 (hFG.1.antisymm (mem_graphFieldCandidates.mp hF).1
      (mem_graphFieldCandidates.mp hG).1 (he ▸ hGH.1))

private theorem graphFieldCandidates_hasUpperBounds {K S : V}
    (good : V → V → Prop)
    (hStep : ∀ F G, IsFieldGraph F → IsFieldGraph G → IsFieldGraphInclusion F G →
      ∀ x, x ∈ˢ FieldGraph.carrier F → good F x → good G x) :
    HasChainUpperBounds strictGraphFieldInclusion (graphFieldCandidates K S good) := by
  intro C hC
  let U := FieldGraph.chainUnion C (FieldGraph.zero K) (FieldGraph.one K)
  have stage (F : V) (hF : F ∈ˢ C) :
      IsFieldGraph F ∧ IsFieldGraphInclusion K F ∧ FieldGraph.carrier F ⊆ˢ S ∧
        ∀ x, x ∈ˢ FieldGraph.carrier F → good F x :=
    mem_graphFieldCandidates.mp (hC.1 F hF)
  have constants (F : V) (hF : F ∈ˢ C) :
      FieldGraph.zero F = FieldGraph.zero K ∧ FieldGraph.one F = FieldGraph.one K :=
    ⟨(stage F hF).2.1.zero_eq.symm, (stage F hF).2.1.one_eq.symm⟩
  have hincl (F : V) (hF : F ∈ˢ C) : IsFieldGraphInclusion F U :=
    FieldGraph.chainUnion_inclusion hF (constants F hF).1 (constants F hF).2
  have hU : IsFieldGraph U := by
    apply FieldGraph.chainUnion_isFieldGraph hC.2.1 (fun F hF => (stage F hF).1) constants
    intro F G hF hG
    rcases hC.2.2.trichotomy hF hG with h | h | h
    · exact Or.inl h.1
    · exact Or.inl (h ▸ IsFieldGraphInclusion.refl F)
    · exact Or.inr h.1
  have hKU : IsFieldGraphInclusion K U := by
    obtain ⟨F, hF⟩ := hC.2.1
    exact (stage F hF).2.1.trans (hincl F hF)
  have hUS : FieldGraph.carrier U ⊆ˢ S := by
    intro x hx
    obtain ⟨F, hF, hx⟩ := FieldGraph.mem_chainUnion_carrier.mp hx
    exact (stage F hF).2.2.1 x hx
  have goodU (x : V) (hx : x ∈ˢ FieldGraph.carrier U) : good U x := by
    obtain ⟨F, hF, hx⟩ := FieldGraph.mem_chainUnion_carrier.mp hx
    exact hStep F U (stage F hF).1 hU (hincl F hF) x hx ((stage F hF).2.2.2 x hx)
  refine ⟨U, mem_graphFieldCandidates.mpr ⟨hU, hKU, hUS, goodU⟩, ?_⟩
  intro F hF
  classical
  by_cases H : F = U
  · exact Or.inl H
  · exact Or.inr ⟨hincl F hF, H⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** On a fixed set, an internal base field has a maximal graph
extension among fields satisfying an inclusion-stable point property.
**Proof:** Form the bounded set of field codes. A nonempty chain has an upper
bound given by its union field, where every point inherits the property
from a stage. Apply Zorn's lemma to this set.
**Formalization:** The conclusion retains the exact internal field code and
compares the carriers of all larger fields satisfying the same bounds.
**Axiom note:** The explicit Choice premise is used for Zorn's lemma. -/
theorem exists_maximalFieldGraph_with_property (hAC : AxiomOfChoice V)
    (K : V) (hK : IsFieldGraph K) (S : V) (hKS : FieldGraph.carrier K ⊆ˢ S)
    (good : V → V → Prop) (hGoodK : ∀ x, x ∈ˢ FieldGraph.carrier K → good K x)
    (hStep : ∀ F G, IsFieldGraph F → IsFieldGraph G → IsFieldGraphInclusion F G →
      ∀ x, x ∈ˢ FieldGraph.carrier F → good F x → good G x) :
    ∃ F, IsFieldGraph F ∧ IsFieldGraphInclusion K F ∧ FieldGraph.carrier F ⊆ˢ S ∧
      (∀ x, x ∈ˢ FieldGraph.carrier F → good F x) ∧
      ∀ G, IsFieldGraph G → IsFieldGraphInclusion K G → FieldGraph.carrier G ⊆ˢ S →
        (∀ x, x ∈ˢ FieldGraph.carrier G → good G x) → IsFieldGraphInclusion F G →
          FieldGraph.carrier G ⊆ˢ FieldGraph.carrier F := by
  obtain ⟨F, hF, hmax⟩ := zorn hAC (strictGraphFieldInclusion_order K S good)
    ⟨K, mem_graphFieldCandidates.mpr ⟨hK, IsFieldGraphInclusion.refl K, hKS, hGoodK⟩⟩
    (graphFieldCandidates_hasUpperBounds good hStep)
  obtain ⟨hField, hKF, hFS, hg⟩ := mem_graphFieldCandidates.mp hF
  refine ⟨F, hField, hKF, hFS, hg, ?_⟩
  intro G hG hKG hGS hGoodG hFG
  classical
  by_cases he : F = G
  · intro x hx
    simpa only [he] using hx
  · exact (hmax G (mem_graphFieldCandidates.mpr ⟨hG, hKG, hGS, hGoodG⟩) ⟨hFG, he⟩).elim

end Jech.Chapter05
