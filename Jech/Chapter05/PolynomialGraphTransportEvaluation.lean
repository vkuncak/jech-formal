import Jech.Chapter05.PolynomialGraphTransport
import Jech.Chapter05.FieldGraphAlgebraicity

/-!
# Evaluation after transporting coefficients

Each step of Horner evaluation reads one mapped coefficient. It is
therefore equivalent to transporting all coefficients first and using the
next embedding, or leaving them in the base and using the composite
embedding. In an algebraic extension tower this allows the coefficients
of an annihilating polynomial to be moved into the middle field.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Evaluation of a coefficient-transported polynomial agrees with evaluation of the original polynomial along the composite embedding.
**Proof:** The domains agree and the mapped values agree coefficient by coefficient.
**Formalization:** Both forms use the same internal Horner history construction. -/
theorem polynomialGraphEvaluate_mapCoefficients {F G H e f p x : V}
    (hH : IsFieldGraph H) (he : IsFieldGraphEmbedding F G e) (hf : IsFieldGraphEmbedding G H f)
    (hx : x ∈ˢ FieldGraph.carrier H)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) :
    polynomialGraphEvaluate H f x (polynomialGraphMap e p) =
      polynomialGraphEvaluate H (compose f e) x p := by
  have hq := polynomialGraphMap_function he hp
  exact (polynomialGraphEvaluate_congr hH hx (hf.comp he).isInjectionFrom.1 hf.isInjectionFrom.1
    hp.domain.1 hp.domain.2 ⟨hq.1, rfl, hq.2.2⟩ hq.2.1 (fun i hi => by
      rw [polynomialGraphMap_value he hp hi,
        hf.value_comp he (function_value_mem hp.domain.2 hi)])).symm

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Evaluation of transported coefficients in the target field agrees with evaluation in that field along the original embedding.
**Proof:** The identity graph of the target field fixes each transported coefficient.
**Formalization:** The compared polynomials retain the same actual ordinal coefficient domain. -/
theorem polynomialGraphEvaluate_mapCoefficients_identity {F G e p x : V}
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ FieldGraph.carrier G)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) :
    polynomialGraphEvaluate G (fieldGraphIdentity G) x (polynomialGraphMap e p) =
      polynomialGraphEvaluate G e x p := by
  have hq := polynomialGraphMap_function he hp
  exact (polynomialGraphEvaluate_congr hG hx he.isInjectionFrom.1
    (fieldGraphIdentity_embedding hG).isInjectionFrom.1 hp.domain.1 hp.domain.2
    ⟨hq.1, rfl, hq.2.2⟩ hq.2.1 (fun i hi => by
      rw [polynomialGraphMap_value he hp hi,
        fieldGraphIdentity_value (he.value_mem (function_value_mem hp.domain.2 hi))])).symm

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An element algebraic over the base of a tower is algebraic over its middle field.
**Proof:** Transport an annihilating polynomial into the middle field. It still vanishes by the evaluation comparison, and its leading coefficient remains nonzero.
**Formalization:** The new witness is a normalized internal polynomial graph. -/
theorem IsFieldGraphAlgebraicElement.enlarge_base {F G H e f x : V}
    (hF : IsFieldGraph F) (hH : IsFieldGraph H)
    (he : IsFieldGraphEmbedding F G e) (hf : IsFieldGraphEmbedding G H f)
    (hx : x ∈ˢ FieldGraph.carrier H) (h : IsFieldGraphAlgebraicElement F H (compose f e) x) :
    IsFieldGraphAlgebraicElement G H f x := by
  obtain ⟨p, hp, hp_ne, hp_eq⟩ := h
  have hc := mem_polynomialGraphSet.mp hp
  exact ⟨polynomialGraphMap e p, mem_polynomialGraphSet.mpr (polynomialGraphMap_code hF he hc),
    polynomialGraphMap_ne_empty he hc hp_ne, (polynomialGraphEvaluate_mapCoefficients hH he hf hx hc).trans hp_eq⟩

end Jech.Chapter05
