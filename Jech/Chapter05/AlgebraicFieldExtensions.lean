import Jech.Chapter05.InternalFields
import Jech.Chapter05.FieldPolynomials

/-!
# Algebraic extensions and algebraically closed fields

An element of an extension is algebraic over its base when it satisfies a
nonzero polynomial with coefficients from that base. The base embedding
is part of this assertion. An algebraically closed field has a root for
every polynomial of positive degree over the field itself. An algebraic
closure combines those two properties.
-/

namespace Jech.Chapter05

universe u v w
open Lean.Grind

variable {K : Type u} {L : Type v} [Field K] [Field L]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** An element of an extension is algebraic when a nonzero polynomial over the base vanishes at the element.
**Rationale:** Coefficients must be evaluated through the specified field embedding.
**Formalization:** A finite-support polynomial is the witness, and the zero polynomial is excluded. -/
def IsAlgebraicElement (f : FieldEmbedding K L) (x : L) : Prop :=
  ∃ p : FieldPolynomial K, p ≠ 0 ∧ p.evalMap f.toFun x = 0

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** A field extension is algebraic when every one of its elements is algebraic over the base.
**Rationale:** Algebraicity is tested on every element of the extension field.
**Formalization:** The embedding specifies the base within the extension. -/
def IsAlgebraic (f : FieldEmbedding K L) : Prop :=
  ∀ x, IsAlgebraicElement f x

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** A field is algebraically closed if every polynomial of positive degree has a root in it.
**Rationale:** The restriction excludes nonzero constants, which cannot have roots.
**Formalization:** A positive-degree polynomial has at least two coefficient positions through its leading coefficient. -/
def IsAlgebraicallyClosed (K : Type u) [Lean.Grind.Field K] : Prop :=
  ∀ p : FieldPolynomial K, 1 < p.size → ∃ x : K, p.evalMap id x = 0

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** An algebraic closure is an algebraic extension whose field is algebraically closed.
**Rationale:** An algebraically closed extension qualifies only if its elements are algebraic over the base.
**Formalization:** The definition applies to an embedding with a specified domain, so a base-field comparison is meaningful. -/
def IsAlgebraicClosure (f : FieldEmbedding K L) : Prop :=
  IsAlgebraic f ∧ IsAlgebraicallyClosed L

namespace FieldPolynomial

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** Transport all coefficients of a polynomial along a field embedding.
**Rationale:** An embedding preserves the vanishing and nonvanishing of coefficients.
**Formalization:** Use the coefficientwise map for field homomorphisms. -/
def mapCoeffs (f : FieldEmbedding K L) (p : FieldPolynomial K) : FieldPolynomial L :=
  map f.toFieldMap p

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Coefficient transport preserves the size of a polynomial.
**Proof:** The same bounds work before and after applying an injective map that preserves zero.
**Formalization:** Size is the least index beyond the support. -/
theorem size_mapCoeffs (f : FieldEmbedding K L) (p : FieldPolynomial K) :
    (mapCoeffs f p).size = p.size := by
  apply Nat.le_antisymm
  · apply size_le_iff.mpr
    intro i hi
    exact (congrArg f.toFun (coeff_eq_zero_of_size_le hi)).trans f.map_zero
  · apply size_le_iff.mpr
    intro i hi
    apply f.injective
    exact (coeff_eq_zero_of_size_le (p := mapCoeffs f p) hi).trans f.map_zero.symm

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Transport sends a nonzero polynomial to a nonzero polynomial.
**Proof:** If the transported polynomial is zero, each image coefficient is zero, so injectivity makes every original coefficient zero.
**Formalization:** Apply the general zero-transport lemma with the injectivity of the embedding. -/
theorem mapCoeffs_ne_zero (f : FieldEmbedding K L) {p : FieldPolynomial K} (hp : p ≠ 0) :
    mapCoeffs f p ≠ 0 :=
  fun h => hp ((map_eq_zero_iff f.toFieldMap f.injective p).mp h)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Evaluating after transporting coefficients agrees with evaluating along the composite map.
**Proof:** Use a finite coefficient list and evaluate it by Horner recursion.
**Formalization:** The forward coefficient map and the subsequent evaluation map occur in that order in the composite. -/
theorem evalMap_mapCoeffs {M : Type w} [Field M] (f : FieldEmbedding K L)
    {g : L → M} (hg : FieldMap g) (x : M) (p : FieldPolynomial K) :
    evalMap g x (mapCoeffs f p) = evalMap (g ∘ f.toFun) x p := by
  exact evalMap_map x hg f.toFieldMap p

end FieldPolynomial

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** An element algebraic over the bottom field of a tower is algebraic over its middle field.
**Proof:** Transport the coefficients of its witnessing polynomial to the middle field.
**Formalization:** The new witness has nonzero coefficients wherever the original witness does and vanishes at the same element. -/
theorem IsAlgebraicElement.enlarge_base {M : Type w} [Field M]
    (f : FieldEmbedding K L) (g : FieldEmbedding L M) {x : M}
    (hx : IsAlgebraicElement (g.comp f) x) : IsAlgebraicElement g x := by
  obtain ⟨p, hp, hx⟩ := hx
  exact ⟨p.mapCoeffs f, p.mapCoeffs_ne_zero f hp, (p.evalMap_mapCoeffs f g.toFieldMap x).trans hx⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Algebraicity depends on the values of the base embedding.
**Proof:** Pointwise-equal embeddings give the same coefficient function in polynomial evaluation.
**Formalization:** Function extensionality identifies the underlying functions without identifying their proof fields. -/
theorem IsAlgebraicElement.congr_base {f g : FieldEmbedding K L} {x : L}
    (h : ∀ a, f a = g a) (hx : IsAlgebraicElement f x) : IsAlgebraicElement g x := by
  obtain ⟨p, hp, hx⟩ := hx
  have hfg : f.toFun = g.toFun := funext h
  exact ⟨p, hp, hfg ▸ hx⟩

end Jech.Chapter05
