import Jech.Chapter05.FieldGraphAdjoinEvaluation
import Jech.Chapter05.FieldGraphEmbeddingBridge
import Jech.Chapter05.InternalAdjoinRoot
import Jech.Chapter05.PolynomialGraphAdjoinIrreducible
import Jech.Chapter05.PolynomialGraphArithmeticBridge
import Jech.Chapter05.PolynomialGraphEvaluationBridge

/-!
# Comparing the two internal root extensions

The typed universal property sends an old residue to its evaluation at
the distinguished root of the graph quotient. Evaluation of a normalized
representative returns its actual set residue there. This identifies the
two presentations while preserving both the base field and the root.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter05.FieldPolynomial Lean.Grind

universe u
variable {V : Type u} [SetTheory V] {F : V}

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** A normalized graph is irreducible exactly when its typed polynomial is irreducible.
**Proof:** The comparison preserves products, is bijective on codes, and measures the
same length. Thus both factorizations and the criterion for being constant agree.
**Formalization:** The graph criterion uses the first successor in the domain and
the typed criterion uses the support bound. -/
theorem irreducible_toTypedPolynomial_iff (hF : IsFieldGraph F) {p : V}
    (hp : IsPolynomialCode (carrier F) (zero F) p) :
    Irreducible (toTypedPolynomial hF p) ↔ IsIrreduciblePolynomialCode F p := by
  have hlen {q : V} (hq : IsPolynomialCode (carrier F) (zero F) q) :
      vsucc (empty : V) ∈ˢ dom q ↔ 1 < (toTypedPolynomial hF q).size := by
    rw [dom_toTypedPolynomial hF hq]
    exact finiteOrdinal_mem_iff (m := 1)
  constructor
  · intro h
    refine ⟨hp, (hlen hp).mpr h.1, ?_⟩
    intro a b ha hb hab
    have hprod := congrArg (toTypedPolynomial hF) hab
    rw [toTypedPolynomial_mul hF ha hb] at hprod
    have hconst := h.2 _ _ hprod
    exact hconst.imp (fun hc hd => (Nat.not_lt.mpr hc) ((hlen ha).mp hd))
      (fun hc hd => (Nat.not_lt.mpr hc) ((hlen hb).mp hd))
  · intro h
    refine ⟨(hlen hp).mp h.2.1, ?_⟩
    intro a b he
    obtain ⟨a', ha', ha⟩ := toTypedPolynomial_surjective hF a
    obtain ⟨b', hb', hb⟩ := toTypedPolynomial_surjective hF b
    have hab : p = polynomialMul F a' b' := by
      apply toTypedPolynomial_inj hF hp (polynomialMul_isPolynomialCode hF ha' hb')
      rw [toTypedPolynomial_mul hF ha' hb', ha, hb, he]
    have hconst := h.2.2 a' b' ha' hb' hab
    exact hconst.imp (fun hc => Nat.not_lt.mp (fun hl => hc ((hlen ha').mpr (ha.symm ▸ hl))))
      (fun hc => Nat.not_lt.mp (fun hl => hc ((hlen hb').mpr (hb.symm ▸ hl))))

private noncomputable def nativeBase (hF : IsFieldGraph F) {p : V} (h : PolynomialAdjoinData F p) :
    FieldEmbedding hF.toInternalField.Point (adjoinRoot_isFieldGraph h).toInternalField.Point :=
  (adjoinRootBase_isEmbedding hF h).toFieldEmbedding hF (adjoinRoot_isFieldGraph h)

private noncomputable def nativeRoot (hF : IsFieldGraph F) {p : V} (h : PolynomialAdjoinData F p) :
    (adjoinRoot_isFieldGraph h).toInternalField.Point :=
  ⟨adjoinedRoot F p, adjoinedRoot_mem hF⟩

private theorem nativeEvaluate (hF : IsFieldGraph F) {p : V} (h : PolynomialAdjoinData F p)
    (q : PolynomialGraph hF.toInternalField) :
    (evalMap (nativeBase hF h).toFun (nativeRoot hF h) q.toFieldPolynomial).val =
      adjoinResidue F p q.val := by
  have he := polynomialGraphEvaluate_toFieldPolynomial hF (adjoinRoot_isFieldGraph h)
    (nativeBase hF h) (nativeRoot hF h) q
  rw [show (nativeBase hF h).internalGraph = adjoinRootBase F p from
    (adjoinRootBase_isEmbedding hF h).toFieldEmbedding_internalGraph hF (adjoinRoot_isFieldGraph h)] at he
  exact he.symm.trans (adjoinRoot_evaluate hF h q.property)

private theorem nativeRootEquation (hF : IsFieldGraph F) (p : PolynomialGraph hF.toInternalField)
    (h : PolynomialAdjoinData F p.val) :
    evalMap (nativeBase hF h).toFun (nativeRoot hF h) p.toFieldPolynomial = 0 := by
  apply Subtype.ext
  rw [nativeEvaluate hF h p, (adjoinRoot_isFieldGraph h).toInternalField_zero]
  exact adjoinRoot_modulus_zero h

variable (hF : IsFieldGraph F) (p : PolynomialGraph hF.toInternalField)
variable (h : PolynomialAdjoinData F p.val) (hp : Irreducible p.toFieldPolynomial)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The comparison embedding from the earlier internal quotient to the graph quotient.
**Rationale:** Evaluate at the graph quotient's distinguished root using its canonical base map.
**Formalization:** The typed universal property is used at the comparison boundary. -/
noncomputable def adjoinRootComparison :
    FieldEmbedding (hF.toInternalField.adjoinRoot hp).Point (adjoinRoot_isFieldGraph h).toInternalField.Point :=
  hF.toInternalField.adjoinRootLift hp (nativeBase hF h) (nativeRootEquation hF p h)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The comparison sends the earlier image of a coefficient to its graph residue.
**Proof:** Apply the base equation of the earlier universal property.
**Formalization:** This equation reads the graph embedding on the original coefficient set. -/
theorem adjoinRootComparison_base (a : hF.toInternalField.Point) :
    (adjoinRootComparison hF p h hp (hF.toInternalField.adjoinRootEmbedding hp a)).val =
      value (adjoinRootBase F p.val) a.val := by
  unfold adjoinRootComparison
  rw [hF.toInternalField.adjoinRootLift_base]
  rfl

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The comparison sends the earlier root to the graph quotient's distinguished root.
**Proof:** Apply the root equation of the earlier universal property.
**Formalization:** The equality compares the actual root sets in the two presentations. -/
theorem adjoinRootComparison_root :
    (adjoinRootComparison hF p h hp (hF.toInternalField.adjoinedRoot hp)).val = adjoinedRoot F p.val := by
  unfold adjoinRootComparison
  rw [hF.toInternalField.adjoinRootLift_root]
  rfl

private theorem adjoinRootComparison_value (q : PolynomialGraph hF.toInternalField) :
    (adjoinRootComparison hF p h hp
      (hF.toInternalField.adjoinRootClass hp (AdjoinRoot.mk hp q.toFieldPolynomial))).val =
      adjoinResidue F p.val q.val := by
  let C := adjoinRootComparison hF p h hp
  let e := hF.toInternalField.adjoinRootEmbedding hp
  let x := hF.toInternalField.adjoinedRoot hp
  have he : C.toFun ∘ e.toFun = (nativeBase hF h).toFun := by
    funext a
    exact Subtype.ext (adjoinRootComparison_base hF p h hp a)
  have hx : C x = nativeRoot hF h := Subtype.ext (adjoinRootComparison_root hF p h hp)
  change (C (hF.toInternalField.adjoinRootClass hp (AdjoinRoot.mk hp q.toFieldPolynomial))).val = _
  rw [← hF.toInternalField.eval_adjoinedRoot hp q.toFieldPolynomial]
  change (C (evalMap e.toFun x q.toFieldPolynomial)).val = _
  rw [map_evalMap x C.toFieldMap e.toFieldMap, he, hx]
  exact nativeEvaluate hF h q

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The comparison maps onto every member of the graph quotient.
**Proof:** Represent a graph residue by a normalized polynomial and use the earlier class of
the corresponding typed polynomial as a preimage.
**Formalization:** Surjectivity is on the original carrier of the graph quotient. -/
theorem adjoinRootComparison_surjective : Function.Surjective (adjoinRootComparison hF p h hp) := by
  intro y
  have hy : y.val ∈ˢ PrincipalGraph.carrier (polynomialCarrier F) (polynomialAddGraph F)
      (polynomialMulGraph F) p.val := by
    simpa only [IsFieldGraph.toInternalField_carrier, adjoinRoot, PrincipalGraph.fieldCode,
      carrier_encode] using y.property
  obtain ⟨q, hq, hEq⟩ := mem_quotient.mp hy
  let q' : PolynomialGraph hF.toInternalField := ⟨q, hq⟩
  refine ⟨hF.toInternalField.adjoinRootClass hp (AdjoinRoot.mk hp q'.toFieldPolynomial), Subtype.ext ?_⟩
  exact (adjoinRootComparison_value hF p h hp q').trans hEq.symm

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The comparison graph is a field isomorphism over the original base field.
**Proof:** The comparison is a surjective field embedding and its coefficient equations
identify the composite base graph with the native base embedding.
**Formalization:** The result uses the graph of the comparison on the actual two quotients. -/
theorem adjoinRootComparison_isomorphismOver :
    IsFieldGraphIsomorphismOver F (hF.toInternalField.adjoinRoot hp).toFieldGraph (adjoinRoot F p.val)
      (hF.toInternalField.adjoinRootEmbedding hp).internalGraph (adjoinRootBase F p.val)
      (adjoinRootComparison hF p h hp).internalGraph := by
  let C := adjoinRootComparison hF p h hp
  let e := hF.toInternalField.adjoinRootEmbedding hp
  have he : IsFieldGraphEmbedding F (hF.toInternalField.adjoinRoot hp).toFieldGraph e.internalGraph := by
    simpa only [hF.toInternalField_toFieldGraph] using e.isFieldGraphEmbedding
  have hC : IsFieldGraphEmbedding (hF.toInternalField.adjoinRoot hp).toFieldGraph
      (adjoinRoot F p.val) C.internalGraph := by
    simpa only [(adjoinRoot_isFieldGraph h).toInternalField_toFieldGraph] using C.isFieldGraphEmbedding
  have hR := adjoinRootBase_isEmbedding hF h
  refine ⟨he, hR, ⟨hC, (C.internalGraph_isBijectionFrom
    (adjoinRootComparison_surjective hF p h hp)).2.2⟩, ?_⟩
  apply (hC.comp he).ext hR
  intro a ha
  let x : hF.toInternalField.Point := ⟨a, ha⟩
  rw [hC.value_comp he ha, show a = x.val from rfl, e.value_internalGraph, C.value_internalGraph]
  exact adjoinRootComparison_base hF p h hp x

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** For an irreducible graph polynomial, the old and new internal
quotient fields admit an isomorphism graph preserving the base and the root.
**Proof:** Irreducibility transfers to the typed polynomial. Use the comparison
isomorphism and its distinguished-root equation.
**Formalization:** The only irreducibility hypothesis is on the internal graph. -/
theorem exists_adjoinRootComparison_of_irreducible
    (hirr : IsIrreduciblePolynomialCode F p.val) :
    ∃ (ht : Irreducible p.toFieldPolynomial) (g : V),
      IsFieldGraphIsomorphismOver F (hF.toInternalField.adjoinRoot ht).toFieldGraph (adjoinRoot F p.val)
        (hF.toInternalField.adjoinRootEmbedding ht).internalGraph (adjoinRootBase F p.val) g ∧
      value g (hF.toInternalField.adjoinedRoot ht).val = adjoinedRoot F p.val := by
  have ht : Irreducible p.toFieldPolynomial := by
    have htyped := (irreducible_toTypedPolynomial_iff hF hirr.1).mpr hirr
    rw [toTypedPolynomial_eq hF hirr.1] at htyped
    exact htyped
  let hd := PolynomialAdjoinData.of_irreducible hF hirr
  refine ⟨ht, (adjoinRootComparison hF p hd ht).internalGraph,
    adjoinRootComparison_isomorphismOver hF p hd ht, ?_⟩
  rw [FieldEmbedding.value_internalGraph]
  exact adjoinRootComparison_root hF p hd ht

end Jech.Chapter05.FieldGraph
