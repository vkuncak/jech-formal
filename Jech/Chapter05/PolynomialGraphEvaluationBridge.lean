import Jech.Chapter05.FieldGraphBridge
import Jech.Chapter05.PolynomialGraphBridge
import Jech.Chapter05.PolynomialGraphEvaluation
import Jech.Chapter04.AlgebraicReals

/-!
# Comparing polynomial evaluations

Giving the same coefficients to the set-coded Horner recurrence and
the typed Horner recurrence gives the same value. The comparison uses
the coefficient list only to relate the two evaluation APIs.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04
open Lean.Grind

universe u
variable {V : Type u} [SetTheory V]

private theorem listCode_function {F : InternalField V} (l : List F.Point) :
    IsFunctionFrom (finiteSequenceOfList (l.map Subtype.val))
      (dom (finiteSequenceOfList (l.map Subtype.val))) F.carrier := by
  have hm : finiteSequenceOfList (l.map Subtype.val) ∈ˢ finiteSequences F.carrier := by
    apply finiteSequenceOfList_mem_iff.mpr
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact y.property
  obtain ⟨n, _, hf⟩ := mem_finiteSequences.mp hm
  rw [hf.2.1]
  exact hf

private theorem listCode_domain {F : InternalField V} (l : List F.Point) :
    dom (finiteSequenceOfList (l.map Subtype.val)) = vnat l.length := by
  rw [finiteSequenceOfList, dom_graph, List.length_map]

private theorem listCode_value {F : InternalField V} (l : List F.Point) {i : Nat}
    (hi : i < l.length) : value (finiteSequenceOfList (l.map Subtype.val)) (vnat i) = l[i].val := by
  have hm : (vnat i : V) ∈ˢ vnat (l.map Subtype.val).length :=
    finiteOrdinal_mem_iff.mpr (by simpa using hi)
  rw [finiteSequenceOfList, value_graph_on _ _ hm, naturalValue_vnat,
    List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.getElem_map]

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** On a coefficient list and its graph, the two Horner
evaluations agree. **Proof:** Apply the zero-length and head-tail laws
and use the field-code comparisons at each operation.
**Formalization:** The list occurs at the boundary between the APIs. -/
theorem polynomialGraphEvaluate_list {F G : V} (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (e : FieldEmbedding hF.toInternalField.Point hG.toInternalField.Point)
    (x : hG.toInternalField.Point) (l : List hF.toInternalField.Point) :
    polynomialGraphEvaluate G e.internalGraph x.val (finiteSequenceOfList (l.map Subtype.val)) =
      (FieldPolynomial.listEvalMap e x l).val := by
  have he := e.internalGraph_isInjectionFrom.1
  have hx := x.property
  induction l with
  | nil =>
    rw [polynomialGraphEvaluate_zero_length hG hx he (listCode_function []) (listCode_domain [])]
    exact hG.toInternalField_zero.symm
  | cons a l ih =>
    let p := finiteSequenceOfList ((a :: l).map Subtype.val)
    let q := finiteSequenceOfList (l.map Subtype.val)
    have hpn : dom p = vnat (l.length + 1) := listCode_domain (a :: l)
    have hqn : dom q = vnat l.length := listCode_domain l
    have hdom : dom p = vsucc (dom q) := hpn.trans (congrArg vsucc hqn.symm)
    have htail : ∀ i, i ∈ˢ dom q → value p (vsucc i) = value q i := by
      intro i hi
      obtain ⟨j, rfl⟩ := mem_omega_iff.mp (omega_transitive _ _ (hqn.symm ▸ vnat_mem_omega _) hi)
      have hj := finiteOrdinal_mem_iff.mp (hqn ▸ hi)
      exact (listCode_value (a :: l) (i := j + 1) (by simpa using hj)).trans
        (listCode_value l hj).symm
    change polynomialGraphEvaluate G e.internalGraph x.val p = _
    rw [polynomialGraphEvaluate_cons hG hx he (hqn.symm ▸ vnat_mem_omega _)
      (listCode_function (a :: l)) (listCode_function l) hdom htail]
    have hz : value p empty = a.val := listCode_value (a :: l) (i := 0) (Nat.zero_lt_succ _)
    rw [hz, e.value_internalGraph, ih]
    change FieldGraph.add G (e a).val (FieldGraph.mul G x.val (FieldPolynomial.listEvalMap e x l).val)
      = (e a + x * FieldPolynomial.listEvalMap e x l).val
    rw [hG.toInternalField_add, hG.toInternalField_mul]

private theorem coeff_ofList {K : Type u} [CommRing K] (l : List K) (i : Nat) :
    (FieldPolynomial.ofList l).coeff i = (l[i]?).getD 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp [FieldPolynomial.ofList_cons, Semiring.add_zero]
    | succ i => simp [FieldPolynomial.ofList_cons, AddCommMonoid.zero_add, ih]

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** Evaluating a normalized graph agrees with evaluating
the polynomial it represents. **Proof:** Read the finite list of its
coefficients on the graph's domain, and apply the Horner comparison to
that list. **Formalization:** Outside the finite domain the typed
polynomial and the normalized graph both have zero coefficients. -/
theorem polynomialGraphEvaluate_toFieldPolynomial {F G : V} (hF : IsFieldGraph F)
    (hG : IsFieldGraph G) (e : FieldEmbedding hF.toInternalField.Point hG.toInternalField.Point)
    (x : hG.toInternalField.Point) (p : PolynomialGraph hF.toInternalField) :
    polynomialGraphEvaluate G e.internalGraph x.val p.val =
      (FieldPolynomial.evalMap e x p.toFieldPolynomial).val := by
  classical
  have hp := mem_polynomialGraphSet.mp p.property
  obtain ⟨n, hn⟩ := mem_omega_iff.mp hp.domain.1
  let l := List.ofFn (fun i : Fin n => p.toFieldPolynomial.coeff i.val)
  have hlen : l.length = n := List.length_ofFn
  have hcoeff (i : Nat) (hi : i < l.length) : l[i] = p.toFieldPolynomial.coeff i := by
    simp [l]
  have hcode : finiteSequenceOfList (l.map Subtype.val) = p.val := by
    have hd : dom (finiteSequenceOfList (l.map Subtype.val)) = dom p.val := by
      rw [listCode_domain l, hlen, hn]
    apply function_ext (listCode_function l).1 hp.domain.2.1 hd
    intro j hj
    have hj' := hd ▸ hj
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp (omega_transitive _ _ hp.domain.1 hj')
    have hi : i < l.length := by
      rw [hlen]
      exact finiteOrdinal_mem_iff.mp (hn ▸ hj')
    rw [listCode_value l hi, hcoeff i hi]
    change polynomialGraphCoefficient (0 : hF.toInternalField.Point).val p.val (vnat i) = _
    simp only [polynomialGraphCoefficient, ite_eq_left hj']
  have hpoly : FieldPolynomial.ofList l = p.toFieldPolynomial := by
    apply FieldPolynomial.ext
    intro i
    rw [coeff_ofList]
    by_cases hi : i < l.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some, hcoeff i hi]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      apply Subtype.ext
      have hout : ¬ (vnat i : V) ∈ˢ dom p.val := by
        rw [hn, finiteOrdinal_mem_iff]
        simpa [hlen] using hi
      change (0 : hF.toInternalField.Point).val =
        polynomialGraphCoefficient (0 : hF.toInternalField.Point).val p.val (vnat i)
      simp only [polynomialGraphCoefficient, ite_eq_right hout]
  rw [← hcode, polynomialGraphEvaluate_list hF hG, ← hpoly,
    FieldPolynomial.evalMap_ofList x e.toFieldMap]

end Jech.Chapter05
