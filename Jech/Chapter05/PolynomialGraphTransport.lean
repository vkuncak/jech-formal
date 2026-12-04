import Jech.Chapter05.PolynomialGraphs
import Jech.Chapter05.FieldGraphEmbeddings

/-!
# Transporting polynomial coefficients

A field embedding transports a coefficient graph by ordinary composition.
The domain stays the same because every coefficient lies in the source
field. The highest coefficient stays nonzero, so the result is already a
normalized polynomial without any further restriction of the domain.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Apply an embedding graph to every entry of a polynomial's coefficient graph.
**Rationale:** The coefficients of a polynomial over a subfield may be read in any field containing it.
**Formalization:** The map is the actual internal relation composition with the coefficient graph. -/
noncomputable def polynomialGraphMap (e p : V) : V := compose e p

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Transport preserves the domain of a coefficient graph and gives a function into the target field.
**Proof:** Compose the exact-domain coefficient function with the embedding between the two carriers.
**Formalization:** Both the coefficient domain and the target carrier are internal sets. -/
theorem polynomialGraphMap_function {F G e p : V} (he : IsFieldGraphEmbedding F G e)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) :
    IsFunctionFrom (polynomialGraphMap e p) (dom p) (FieldGraph.carrier G) :=
  compose_isFunctionFrom he.isInjectionFrom.1 hp.domain.2

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every coefficient of the transported polynomial is the image of the corresponding original coefficient.
**Proof:** Evaluate the graph composite at an index in the coefficient domain.
**Formalization:** The original and transported domains are equal. -/
theorem polynomialGraphMap_value {F G e p i : V} (he : IsFieldGraphEmbedding F G e)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) (hi : i ∈ˢ dom p) :
    value (polynomialGraphMap e p) i = value e (value p i) :=
  value_compose he.function hp.domain.2.1 (fun x hx => he.dom_eq.symm ▸ hp.domain.2.2.2 x hx) hi

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Transport along a field embedding gives a normalized polynomial in the target field.
**Proof:** The finite sequence domain is unchanged and injectivity preserves nonzero leading coefficients.
**Formalization:** The same empty graph serves as zero in both polynomial code sets. -/
theorem polynomialGraphMap_code {F G e p : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding F G e)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) :
    IsPolynomialCode (FieldGraph.carrier G) (FieldGraph.zero G) (polynomialGraphMap e p) := by
  have hfn := polynomialGraphMap_function he hp
  refine ⟨mem_finiteSequences.mpr ⟨dom p, hp.domain.1, hfn⟩, ?_⟩
  intro m hm hd hz
  have hpm : dom p = vsucc m := hfn.2.1.symm.trans hd
  have hmi : m ∈ˢ dom p := hpm.symm ▸ self_mem_vsucc m
  rw [polynomialGraphMap_value he hp hmi, ← he.map_zero] at hz
  exact hp.2 m hm hpm (he.isInjectionFrom.value_injective
    (hp.domain.2.2.2 _ (value_mem_ran hp.domain.2.1 hmi)) hF.zero_mem hz)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Transport of a nonzero normalized polynomial is nonzero.
**Proof:** A member of the original graph has an input, and the same input lies in the transported domain.
**Formalization:** The zero polynomial is the empty function graph. -/
theorem polynomialGraphMap_ne_empty {F G e p : V} (he : IsFieldGraphEmbedding F G e)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) (hn : p ≠ empty) :
    polynomialGraphMap e p ≠ empty := by
  intro heq
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨x, y, rfl⟩ := hp.domain.2.1.1 q hq
  have hx : x ∈ˢ dom p := mem_dom.mpr ⟨y, hq⟩
  have hxp := (polynomialGraphMap_function he hp).2.1.symm ▸ hx
  obtain ⟨b, hb⟩ := mem_dom.mp hxp
  exact not_mem_empty (kpair x b) (heq ▸ hb)

end Jech.Chapter05
