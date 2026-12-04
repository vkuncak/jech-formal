import Jech.Chapter05.AlgebraicSpanDependence
import Jech.Chapter05.PolynomialFieldSpans

/-!
# Algebraic towers

Finitely many algebraic coefficients belong to a subfield spanned by a
finite list over the bottom field. For a single coefficient the list is
a bounded list of powers. For several coefficients take products of the
lists. Multiplication stays in the span and nonzero elements have inverses
there, using an annihilating polynomial with nonzero constant term.
An element algebraic over that subfield consequently has its powers
in a finite span over the bottom field as well.
-/

namespace Jech.Chapter05

open Lean.Grind

universe u v w
variable {K : Type u} {L : Type v} {M : Type w} [Field K] [Field L] [Field M]

private def spanProduct (s t : List L) : List L :=
  s.flatMap (fun a => t.map (a * ·))

private theorem mem_spanProduct_iff {s t : List L} {x : L} :
    x ∈ spanProduct s t ↔ ∃ a ∈ s, ∃ b ∈ t, a * b = x := by
  simp only [spanProduct, List.mem_flatMap, List.mem_map]

private def IsUnitalFieldSpan (f : K → L) (s : List L) : Prop :=
  inFieldSpan f s 1 ∧ ∀ x y, inFieldSpan f s x → inFieldSpan f s y → inFieldSpan f s (x * y)

private theorem unitalSpan_mul_generators {f : K → L} (hf : FieldMap f) {s : List L}
    (h : ∀ a ∈ s, ∀ b ∈ s, inFieldSpan f s (a * b)) :
    ∀ x y, inFieldSpan f s x → inFieldSpan f s y → inFieldSpan f s (x * y) := by
  intro x y hx hy
  apply inFieldSpan.absorb hf _ (inFieldSpan.mul hf hx hy)
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_spanProduct_iff.mp hz
  exact h a ha b hb

private theorem unitalSpan_product {f : K → L} (hf : FieldMap f) {s t : List L}
    (hs : IsUnitalFieldSpan f s) (ht : IsUnitalFieldSpan f t) :
    IsUnitalFieldSpan f (spanProduct s t) := by
  constructor
  · simpa only [spanProduct, Semiring.mul_one] using inFieldSpan.mul hf hs.1 ht.1
  · apply unitalSpan_mul_generators hf
    intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_spanProduct_iff.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_spanProduct_iff.mp hy
    have h : (a * b) * (c * d) = (a * c) * (b * d) := by grind
    rw [h]
    exact inFieldSpan.mul hf
      (hs.2 _ _ (inFieldSpan.of_mem hf ha) (inFieldSpan.of_mem hf hc))
      (ht.2 _ _ (inFieldSpan.of_mem hf hb) (inFieldSpan.of_mem hf hd))

private theorem exists_unitalSpan_for_element (f : FieldEmbedding K L) {a : L}
    (ha : IsAlgebraicElement f a) :
    ∃ s, IsUnitalFieldSpan f.toFun s ∧ inFieldSpan f.toFun s a := by
  obtain ⟨p, hp, hz⟩ := ha
  let s := List.ofFn (fun i : Fin (p.size - 1) => a ^ (i : Nat))
  have hs (k : Nat) : inFieldSpan f.toFun s (a ^ k) :=
    FieldPolynomial.powers_inFieldSpan f.toFieldMap a hp hz k
  have hOne : inFieldSpan f.toFun s 1 := by
    simpa only [Semiring.pow_zero] using hs 0
  have hA : inFieldSpan f.toFun s a := by
    simpa only [Semiring.pow_one] using hs 1
  refine ⟨s, ⟨hOne, unitalSpan_mul_generators f.toFieldMap ?_⟩, hA⟩
  intro x hx y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  simpa only [Semiring.pow_add] using hs ((i : Nat) + (j : Nat))

private theorem exists_unitalSpan_for_coefficients (f : FieldEmbedding K L) (hf : IsAlgebraic f) :
    ∀ l : List L, ∃ s, IsUnitalFieldSpan f.toFun s ∧ ∀ a ∈ l, inFieldSpan f.toFun s a := by
  intro l
  induction l with
  | nil =>
      refine ⟨[1], ⟨inFieldSpan.of_mem f.toFieldMap (by simp),
        unitalSpan_mul_generators f.toFieldMap ?_⟩, by simp⟩
      intro a ha b hb
      simp only [List.mem_singleton] at ha hb
      subst a b
      simpa only [Semiring.mul_one] using
        inFieldSpan.of_mem f.toFieldMap (show (1 : L) ∈ [1] by simp)
  | cons a l ih =>
      obtain ⟨s, hs, hcoeff⟩ := ih
      obtain ⟨t, ht, ha⟩ := exists_unitalSpan_for_element f (hf a)
      refine ⟨spanProduct s t, unitalSpan_product f.toFieldMap hs ht, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simpa only [spanProduct, Semiring.one_mul] using inFieldSpan.mul f.toFieldMap hs.1 ha
      · simpa only [spanProduct, Semiring.mul_one] using inFieldSpan.mul f.toFieldMap (hcoeff _ hb) ht.1

private theorem listEval_in_unitalSpan {f : K → L} (hf : FieldMap f) {s : List L}
    (hs : IsUnitalFieldSpan f s) {x : L} (hx : inFieldSpan f s x) (l : List K) :
    inFieldSpan f s (FieldPolynomial.listEvalMap f x l) := by
  induction l with
  | nil => exact inFieldSpan.zero hf s
  | cons a l ih =>
      have ha := inFieldSpan.scale hf a hs.1
      rw [Semiring.mul_one] at ha
      exact inFieldSpan.add hf ha (hs.2 _ _ hx ih)

private theorem inverse_in_unitalSpan (f : FieldEmbedding K L) {s : List L}
    (hs : IsUnitalFieldSpan f.toFun s) {x : L} (hx : inFieldSpan f.toFun s x) :
    inFieldSpan f.toFun s (x⁻¹) := by
  by_cases hx0 : x = 0
  · rw [hx0, Field.inv_zero]
    exact inFieldSpan.zero f.toFieldMap _
  have hpowers (i : Nat) : inFieldSpan f.toFun s (x ^ i) := by
    induction i with
    | zero => simpa only [Semiring.pow_zero] using hs.1
    | succ i ih =>
        rw [Semiring.pow_succ]
        exact hs.2 _ _ ih hx
  obtain ⟨p, hp, hz⟩ := IsAlgebraicElement.of_powers_inFieldSpan f x s hpowers
  obtain ⟨l, rfl⟩ := FieldPolynomial.ofList_surjective p
  rw [FieldPolynomial.evalMap_ofList x f.toFieldMap] at hz
  induction l with
  | nil => exact False.elim (hp rfl)
  | cons a l ih =>
      change f a + x * FieldPolynomial.listEvalMap f.toFun x l = 0 at hz
      by_cases ha : a = 0
      · apply ih
        · intro hel
          exact hp (by rw [FieldPolynomial.ofList_cons, hel, ha, FieldPolynomial.C_zero,
            Semiring.mul_zero, Semiring.add_zero])
        · have hm : x * FieldPolynomial.listEvalMap f.toFun x l = 0 := by
            simpa only [ha, f.map_zero, AddCommMonoid.zero_add] using hz
          exact (Field.of_mul_eq_zero hm).resolve_left hx0
      · have ht := listEval_in_unitalSpan f.toFieldMap hs hx l
        have hne : f a ≠ 0 := f.map_ne_zero ha
        have hm : x * (f (-a⁻¹) * FieldPolynomial.listEvalMap f.toFun x l) = 1 := by
          have he : x * FieldPolynomial.listEvalMap f.toFun x l = -(f a) := by grind
          have hr : f (-a⁻¹) * (-(f a)) = 1 := by
            rw [f.map_neg, f.map_inv]
            simp only [Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg, Field.inv_mul_cancel hne]
          calc
            _ = f (-a⁻¹) * (x * FieldPolynomial.listEvalMap f.toFun x l) := by grind
            _ = 1 := by rw [he, hr]
        have hinv : x⁻¹ = f (-a⁻¹) * FieldPolynomial.listEvalMap f.toFun x l := by
          have he := congrArg (x⁻¹ * ·) hm
          rw [← Semiring.mul_assoc, Field.inv_mul_cancel hx0, Semiring.one_mul, Semiring.mul_one] at he
          exact he.symm
        rw [hinv]
        exact inFieldSpan.scale f.toFieldMap _ ht

private abbrev SpanPoint (f : K → L) (s : List L) := {x : L // inFieldSpan f s x}

private noncomputable def spanFieldLaws (f : FieldEmbedding K L) {s : List L}
    (hs : IsUnitalFieldSpan f.toFun s) : FieldLaws (SpanPoint f.toFun s) where
  zero := ⟨0, inFieldSpan.zero f.toFieldMap _⟩
  one := ⟨1, hs.1⟩
  add x y := ⟨x.val + y.val, inFieldSpan.add f.toFieldMap x.property y.property⟩
  mul x y := ⟨x.val * y.val, hs.2 _ _ x.property y.property⟩
  neg x := ⟨-x.val, by
    have h := inFieldSpan.scale f.toFieldMap (-1) x.property
    rwa [f.map_neg, f.map_one, Ring.neg_mul, Semiring.one_mul] at h⟩
  inv x := ⟨x.val⁻¹, inverse_in_unitalSpan f hs x.property⟩
  add_zero x := Subtype.ext (Semiring.add_zero _)
  add_comm x y := Subtype.ext (Semiring.add_comm _ _)
  add_assoc x y z := Subtype.ext (Semiring.add_assoc _ _ _)
  mul_assoc x y z := Subtype.ext (Semiring.mul_assoc _ _ _)
  mul_one x := Subtype.ext (Semiring.mul_one _)
  mul_comm x y := Subtype.ext (CommSemiring.mul_comm _ _)
  mul_add x y z := Subtype.ext (Semiring.left_distrib _ _ _)
  zero_mul x := Subtype.ext (Semiring.zero_mul _)
  add_neg x := Subtype.ext (AddCommGroup.add_neg_cancel _)
  zero_ne_one h := Field.zero_ne_one (congrArg Subtype.val h)
  inv_zero := Subtype.ext Field.inv_zero
  mul_inv_cancel := by
    intro a ha
    apply Subtype.ext
    exact Field.mul_inv_cancel (fun he => ha (Subtype.ext he))

private noncomputable def spanToField (f : FieldEmbedding K L) {s : List L}
    (hs : IsUnitalFieldSpan f.toFun s) :
    @FieldEmbedding (SpanPoint f.toFun s) L (spanFieldLaws f hs).toField _ := by
  letI : Field (SpanPoint f.toFun s) := (spanFieldLaws f hs).toField
  let inc : FieldEmbedding (SpanPoint f.toFun s) L := {
    toFun := Subtype.val
    injective := fun _ _ h => Subtype.ext h
    map_zero := rfl
    map_one := by
      exact congrArg (fun a : SpanPoint f.toFun s => a.val) (spanFieldLaws f hs).toField_one
    map_add _ _ := rfl
    map_mul _ _ := rfl
    map_neg _ := rfl }
  exact inc

private theorem map_inFieldSpan (f : FieldEmbedding K L) (g : FieldEmbedding L M)
    {s : List L} {c : L} (hc : inFieldSpan f.toFun s c) :
    inFieldSpan (g.comp f).toFun (s.map g) (g c) := by
  induction s generalizing c with
  | nil =>
    have he : c = 0 := hc
    rw [he, g.map_zero]
    exact inFieldSpan.zero (g.comp f).toFieldMap _
  | cons a s ih =>
    obtain ⟨d, y, hy, rfl⟩ := hc
    refine ⟨d, g y, ih hy, ?_⟩
    rw [g.map_add, g.map_mul]
    rfl

private theorem map_polynomialList (f : FieldEmbedding K L) (l : List K) :
    FieldPolynomial.mapCoeffs f (FieldPolynomial.ofList l) =
      FieldPolynomial.ofList (l.map f) := by
  apply FieldPolynomial.ext
  induction l with
  | nil =>
    intro i
    simp only [List.map_nil, FieldPolynomial.mapCoeffs, FieldPolynomial.ofList_nil,
      FieldPolynomial.coeff_map, FieldPolynomial.coeff_zero, f.map_zero]
  | cons a l ih =>
    intro i
    simp only [List.map_cons, FieldPolynomial.mapCoeffs, FieldPolynomial.ofList_cons,
      FieldPolynomial.coeff_map, FieldPolynomial.coeff_add]
    cases i with
    | zero =>
      simp only [FieldPolynomial.coeff_C_zero, FieldPolynomial.coeff_X_mul_zero,
        Semiring.add_zero]
    | succ i =>
      simp only [FieldPolynomial.coeff_C_succ, FieldPolynomial.coeff_X_mul_succ,
        AddCommMonoid.zero_add]
      exact ih i

private theorem expand_span {S : Type v} [Field S]
    (f : FieldEmbedding K M) (g : FieldEmbedding S M) (s t : List M)
    (hg : ∀ a : S, inFieldSpan f.toFun s (g a)) {x : M}
    (hx : inFieldSpan g.toFun t x) : inFieldSpan f.toFun (spanProduct s t) x := by
  suffices ∀ l : List M, (∀ a, a ∈ l → a ∈ t) →
      ∀ {y}, inFieldSpan g.toFun l y → inFieldSpan f.toFun (spanProduct s t) y from
    this t (fun _ h => h) hx
  intro l
  induction l with
  | nil =>
    intro _ y hy
    have h : y = 0 := hy
    rw [h]
    exact inFieldSpan.zero f.toFieldMap _
  | cons a l ih =>
    intro hsub y hy
    obtain ⟨c, r, hr, rfl⟩ := hy
    exact inFieldSpan.add f.toFieldMap
      (inFieldSpan.mul f.toFieldMap (hg c) (inFieldSpan.of_mem f.toFieldMap (hsub a (by simp))))
      (ih (fun b hb => hsub b (by simp [hb])) hr)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A tower of two algebraic field extensions is algebraic over its
bottom field.
**Proof:** The finitely many coefficients in an annihilating polynomial span
a finite-dimensional subfield over the base after adjoining their bounded
powers. Over that subfield the powers of the given element occupy a finite
span. Expanding both spans gives a finite span over the base, hence an
annihilating polynomial there as well.
**Formalization:** The generated subfield is the subtype of the finite
span, with the restricted field operations. -/
theorem IsAlgebraic.comp (f : FieldEmbedding K L) (g : FieldEmbedding L M)
    (hf : IsAlgebraic f) (hg : IsAlgebraic g) : IsAlgebraic (g.comp f) := by
  intro x
  obtain ⟨p, hp, hx⟩ := hg x
  obtain ⟨l, rfl⟩ := FieldPolynomial.ofList_surjective p
  obtain ⟨s, hs, hl⟩ := exists_unitalSpan_for_coefficients f hf l
  let S := SpanPoint f.toFun s
  letI : Field S := (spanFieldLaws f hs).toField
  let inc : FieldEmbedding S L := spanToField f hs
  let j := g.comp inc
  let lS : List S := l.pmap (fun a ha => ⟨a, ha⟩) hl
  let pS := FieldPolynomial.ofList lS
  have hlist : lS.map inc = l := by
    change (l.pmap (fun a ha => (⟨a, ha⟩ : S)) hl).map Subtype.val = l
    simp only [List.map_pmap, List.pmap_eq_map, List.map_id']
  have hpoly : pS.mapCoeffs inc = FieldPolynomial.ofList l := by
    rw [map_polynomialList inc lS, hlist]
  have hS : pS ≠ 0 := by
    intro h
    have hm := congrArg (FieldPolynomial.mapCoeffs inc) h
    rw [hpoly] at hm
    exact hp (hm.trans (by
      apply FieldPolynomial.ext
      intro i
      simp only [FieldPolynomial.mapCoeffs, FieldPolynomial.coeff_map,
        FieldPolynomial.coeff_zero, inc.map_zero]))
  have hxS : pS.evalMap j.toFun x = 0 := by
    change pS.evalMap (g.toFun ∘ inc.toFun) x = 0
    rw [← FieldPolynomial.evalMap_mapCoeffs inc g.toFieldMap, hpoly]
    exact hx
  let t := List.ofFn (fun i : Fin (pS.size - 1) => x ^ (i : Nat))
  apply IsAlgebraicElement.of_powers_inFieldSpan (g.comp f) x (spanProduct (s.map g) t)
  intro i
  apply expand_span (g.comp f) j (s.map g) t
  · intro a
    exact map_inFieldSpan f g a.property
  · exact FieldPolynomial.powers_inFieldSpan j.toFieldMap x hS hxS i

end Jech.Chapter05
