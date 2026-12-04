import Jech.Chapter05.FieldGraphEmbeddings
import Jech.Chapter05.FieldGraphBridge

/-!
# Comparing graph embeddings with typed embeddings

A field code supplies a typed field on the members of its set carrier.
Evaluation of an embedding graph then gives an embedding of these typed
fields. Conversely, the graph of a typed embedding preserves the operations
of the codes of its source and target fields. These comparisons preserve
the actual values of the maps and the base-field commutation equation.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Lean.Grind

universe u
variable {V : Type u} [SetTheory V]

namespace IsFieldGraphEmbedding

variable {F G g : V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The typed view of an internal field graph embedding is evaluation on members of the source carrier.
**Rationale:** The graph is a total injection on that carrier and preserves all the field operations.
**Formalization:** The result lies in the typed view of the original target carrier. -/
noncomputable def toFieldEmbedding (h : IsFieldGraphEmbedding F G g)
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) :
    FieldEmbedding hF.toInternalField.Point hG.toInternalField.Point where
  toFun x := ⟨value g x.val, h.value_mem x.property⟩
  injective x y e := Subtype.ext (h.isInjectionFrom.value_injective x.property y.property
    (congrArg Subtype.val e))
  map_zero := Subtype.ext (by simpa only [hF.toInternalField_zero, hG.toInternalField_zero] using h.map_zero)
  map_one := Subtype.ext (by simpa only [hF.toInternalField_one, hG.toInternalField_one] using h.map_one)
  map_add x y := Subtype.ext (by exact h.map_add x.property y.property)
  map_mul x y := Subtype.ext (by exact h.map_mul x.property y.property)
  map_neg x := Subtype.ext (by exact h.map_neg x.property)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The underlying value of the typed embedding agrees with the original graph.
**Proof:** The construction is graph evaluation.
**Formalization:** The equality is on the underlying sets. -/
@[simp] theorem toFieldEmbedding_val (h : IsFieldGraphEmbedding F G g)
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (x : hF.toInternalField.Point) :
    (h.toFieldEmbedding hF hG x).val = value g x.val := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A typed embedding between the member fields of two codes gives an embedding graph between those codes.
**Proof:** The graph of the typed map is injective and agrees on the underlying operations of the codes.
**Formalization:** The graph is constructed on the actual source carrier. -/
theorem ofFieldEmbedding (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (e : FieldEmbedding hF.toInternalField.Point hG.toInternalField.Point) :
    IsFieldGraphEmbedding F G e.internalGraph := by
  apply of_preserves hF e.internalGraph_isInjectionFrom
  · rw [← hF.toInternalField_zero, e.value_internalGraph, e.map_zero, hG.toInternalField_zero]
  · rw [← hF.toInternalField_one, e.value_internalGraph, e.map_one, hG.toInternalField_one]
  · intro x y hx hy
    have h := congrArg Subtype.val (e.map_add ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hG.toInternalField_add] at h
    rw [← e.value_internalGraph (⟨x, hx⟩ + ⟨y, hy⟩),
      ← e.value_internalGraph ⟨x, hx⟩, ← e.value_internalGraph ⟨y, hy⟩] at h
    exact h
  · intro x y hx hy
    have h := congrArg Subtype.val (e.map_mul ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hG.toInternalField_mul] at h
    rw [← e.value_internalGraph (⟨x, hx⟩ * ⟨y, hy⟩),
      ← e.value_internalGraph ⟨x, hx⟩, ← e.value_internalGraph ⟨y, hy⟩] at h
    exact h
  · intro x hx
    have h := congrArg Subtype.val (e.map_neg ⟨x, hx⟩)
    rw [hG.toInternalField_neg] at h
    rw [← e.value_internalGraph (-⟨x, hx⟩), ← e.value_internalGraph ⟨x, hx⟩] at h
    exact h
  · intro x hx
    have h := congrArg Subtype.val (e.map_inv ⟨x, hx⟩)
    rw [hG.toInternalField_inv] at h
    rw [← e.value_internalGraph ⟨x, hx⟩⁻¹, ← e.value_internalGraph ⟨x, hx⟩] at h
    exact h

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Taking the graph of the typed view recovers the original internal embedding graph.
**Proof:** The two graphs have the same domain and evaluations.
**Formalization:** Recovery is equality of sets. -/
theorem toFieldEmbedding_internalGraph (h : IsFieldGraphEmbedding F G g)
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) :
    (h.toFieldEmbedding hF hG).internalGraph = g := by
  apply (ofFieldEmbedding hF hG (h.toFieldEmbedding hF hG)).ext h
  intro x hx
  exact (h.toFieldEmbedding hF hG).value_internalGraph ⟨x, hx⟩

end IsFieldGraphEmbedding

namespace IsFieldGraphIsomorphism

variable {F G g : V}

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The typed embedding corresponding to a field graph isomorphism is surjective.
**Proof:** Every target point is in the graph range and thus has a source preimage.
**Formalization:** The preimage is a member of the original source carrier. -/
theorem toFieldEmbedding_surjective (h : IsFieldGraphIsomorphism F G g)
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) :
    Function.Surjective (h.toFieldEmbedding hF hG) := by
  intro y
  have hy : y.val ∈ˢ FieldGraph.carrier G := y.property
  obtain ⟨x, hx⟩ := mem_ran.mp (h.ran_eq.symm ▸ hy)
  refine ⟨⟨x, (kpair_mem_prod.mp (h.bound _ hx)).1⟩, Subtype.ext ?_⟩
  exact value_eq_of_pair h.function hx

end IsFieldGraphIsomorphism

namespace IsFieldGraphIsomorphismOver

variable {K F G i j g : V}

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The typed map of an isomorphism over the base field commutes with the typed base maps.
**Proof:** Evaluate the graph equation on a base point and use the composite evaluation law.
**Formalization:** The equality of maps gives equality of their values in the target subtype. -/
theorem commutes_toFieldEmbedding (h : IsFieldGraphIsomorphismOver K F G i j g)
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (x : hK.toInternalField.Point) :
    h.iso.toFieldEmbedding hF hG (h.left_base.toFieldEmbedding hK hF x) =
      h.right_base.toFieldEmbedding hK hG x := by
  apply Subtype.ext
  change value g (value i x.val) = value j x.val
  rw [← h.iso.value_comp h.left_base x.property, h.commutes]

end IsFieldGraphIsomorphismOver

namespace FieldEmbedding

variable {F G : InternalField V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A typed field embedding's internal graph embeds the corresponding field codes.
**Proof:** Evaluate the coded operations at carrier members and apply the typed preservation laws.
**Formalization:** Graph values are those of the original embedding on its original carrier. -/
theorem isFieldGraphEmbedding (e : FieldEmbedding F.Point G.Point) :
    IsFieldGraphEmbedding F.toFieldGraph G.toFieldGraph e.internalGraph := by
  apply IsFieldGraphEmbedding.of_preserves F.toFieldGraph_isFieldGraph
    (by simpa only [F.toFieldGraph_carrier, G.toFieldGraph_carrier] using e.internalGraph_isInjectionFrom)
  · rw [F.toFieldGraph_zero, e.value_internalGraph, e.map_zero, G.toFieldGraph_zero]
  · rw [F.toFieldGraph_one, e.value_internalGraph, e.map_one, G.toFieldGraph_one]
  · intro x y hx hy
    have hx' : x ∈ˢ F.carrier := F.toFieldGraph_carrier ▸ hx
    have hy' : y ∈ˢ F.carrier := F.toFieldGraph_carrier ▸ hy
    let a : F.Point := ⟨x, hx'⟩
    let b : F.Point := ⟨y, hy'⟩
    have hf : F.add x y = (a + b).val := by
      simp [InternalField.add, a, b, F.point_of_mem hx', F.point_of_mem hy']
    rw [F.toFieldGraph_add hx' hy', hf, e.value_internalGraph (a + b),
      e.value_internalGraph a, e.value_internalGraph b, G.toFieldGraph_add (e a).property (e b).property]
    simpa only [InternalField.add, G.point_val] using congrArg Subtype.val (e.map_add a b)
  · intro x y hx hy
    have hx' : x ∈ˢ F.carrier := F.toFieldGraph_carrier ▸ hx
    have hy' : y ∈ˢ F.carrier := F.toFieldGraph_carrier ▸ hy
    let a : F.Point := ⟨x, hx'⟩
    let b : F.Point := ⟨y, hy'⟩
    have hf : F.mul x y = (a * b).val := by
      simp [InternalField.mul, a, b, F.point_of_mem hx', F.point_of_mem hy']
    rw [F.toFieldGraph_mul hx' hy', hf, e.value_internalGraph (a * b),
      e.value_internalGraph a, e.value_internalGraph b, G.toFieldGraph_mul (e a).property (e b).property]
    simpa only [InternalField.mul, G.point_val] using congrArg Subtype.val (e.map_mul a b)
  · intro x hx
    have hx' : x ∈ˢ F.carrier := F.toFieldGraph_carrier ▸ hx
    let a : F.Point := ⟨x, hx'⟩
    have hf : F.neg x = (-a).val := by
      simp [InternalField.neg, a, F.point_of_mem hx']
    rw [F.toFieldGraph_neg hx', hf, e.value_internalGraph (-a),
      e.value_internalGraph a, G.toFieldGraph_neg (e a).property]
    simpa only [InternalField.neg, G.point_val] using congrArg Subtype.val (e.map_neg a)
  · intro x hx
    have hx' : x ∈ˢ F.carrier := F.toFieldGraph_carrier ▸ hx
    let a : F.Point := ⟨x, hx'⟩
    have hf : F.inv x = a⁻¹.val := by
      simp [InternalField.inv, a, F.point_of_mem hx']
    rw [F.toFieldGraph_inv hx', hf, e.value_internalGraph a⁻¹,
      e.value_internalGraph a, G.toFieldGraph_inv (e a).property]
    simpa only [InternalField.inv, G.point_val] using congrArg Subtype.val (e.map_inv a)

end FieldEmbedding
end Jech.Chapter05
