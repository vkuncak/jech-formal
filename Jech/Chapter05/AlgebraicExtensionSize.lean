import Jech.Chapter05.AlgebraicFieldExtensions
import Jech.Chapter05.FieldPolynomialRoots
import Jech.Chapter04.AlgebraicReals

/-!
# A fixed set of codes for an algebraic extension

Each element of an algebraic extension is identified by a finite list of
base-field coefficients and a natural number. For each nonzero polynomial,
list its roots in the extension. An element then has a code consisting of
an annihilating polynomial and its position in that polynomial's root list.
The carrier of all these codes is an internal set depending only on the
base field.
-/

namespace Jech.Chapter05

open Lean.Grind ConLeche ConLeche.SetTheory
open Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u w

private theorem exists_list_all_roots {L : Type w} [Field L] {p : FieldPolynomial L}
    (hp : p ≠ 0) : ∃ l : List L, ∀ x, FieldPolynomial.evalMap id x p = 0 → x ∈ l := by
  classical
  apply Classical.byContradiction
  intro h
  have extend (l : List L) : ∃ x, FieldPolynomial.evalMap id x p = 0 ∧ x ∉ l := by
    apply Classical.byContradiction
    intro hno
    apply h
    exact ⟨l, fun x hx => Classical.byContradiction (fun hm => hno ⟨x, hx, hm⟩)⟩
  have arbitrarilyLong (n : Nat) :
      ∃ l : List L, l.Nodup ∧ l.length = n ∧ ∀ x ∈ l, FieldPolynomial.evalMap id x p = 0 := by
    induction n with
    | zero => exact ⟨[], List.nodup_nil, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | succ n ih =>
        obtain ⟨l, hd, hl, hr⟩ := ih
        obtain ⟨x, hx, hxl⟩ := extend l
        refine ⟨x :: l, List.nodup_cons.mpr ⟨hxl, hd⟩, congrArg Nat.succ hl, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hm
        · exact hx
        · exact hr y hm
  obtain ⟨l, hn, hl, he⟩ := arbitrarilyLong p.size
  exact (Nat.lt_irrefl _) (hl ▸ FieldPolynomial.roots_length_lt_size hp hn he)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An algebraic extension injects into the internal set of pairs
of a finite base-field coefficient sequence and a natural number.
**Proof idea:** Assign each element an annihilating polynomial and its index
in a list of the polynomial's roots. Equal codes determine the same polynomial
and the same element.
**Formalization:** Finite sequence codes and root indices are internal sets.
The finite root lists come from the root count for nonzero polynomials.
**Axiom note:** Lean's classical choice selects witnesses at the interface
with the typed field. The separate Zorn argument takes an explicit internal
Choice premise. -/
theorem exists_algebraicPointInjection {V : Type u} [SetTheory V]
    {K : InternalField V} {L : Type w} [Field L] (f : FieldEmbedding K.Point L)
    (hf : IsAlgebraic f) :
    ∃ g : L → {x : V // x ∈ˢ prod (finiteSequences K.carrier) omega},
      Function.Injective g := by
  classical
  letI : DecidableEq L := Classical.typeDecidableEq L
  let polynomial (x : L) : FieldPolynomial K.Point := Classical.choose (hf x)
  have poly_ne (x : L) : polynomial x ≠ 0 := (Classical.choose_spec (hf x)).1
  have poly_root (x : L) : FieldPolynomial.evalMap f.toFun x (polynomial x) = 0 :=
    (Classical.choose_spec (hf x)).2
  let coeffs (p : FieldPolynomial K.Point) : List K.Point :=
    Classical.choose (FieldPolynomial.ofList_surjective p)
  have coeffs_spec (p : FieldPolynomial K.Point) : FieldPolynomial.ofList (coeffs p) = p :=
    Classical.choose_spec (FieldPolynomial.ofList_surjective p)
  let rootList (p : FieldPolynomial K.Point) : List L :=
    if h : p ≠ 0 then Classical.choose (exists_list_all_roots (p.mapCoeffs_ne_zero f h)) else []
  have root_mem (x : L) : x ∈ rootList (polynomial x) := by
    simp only [rootList, dite_eq_left (poly_ne x)]
    apply (Classical.choose_spec (exists_list_all_roots (FieldPolynomial.mapCoeffs_ne_zero f (poly_ne x)))) x
    rw [FieldPolynomial.evalMap_mapCoeffs f FieldMap.id]
    exact poly_root x
  let seq (p : FieldPolynomial K.Point) : V := finiteSequenceOfList ((coeffs p).map Subtype.val)
  have seq_mem (p : FieldPolynomial K.Point) : seq p ∈ˢ finiteSequences K.carrier := by
    apply finiteSequenceOfList_mem_iff.mpr
    intro y hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
    exact t.property
  let key (x : L) : V :=
    kpair (seq (polynomial x)) (vnat ((rootList (polynomial x)).idxOf x))
  have key_mem (x : L) : key x ∈ˢ prod (finiteSequences K.carrier) omega :=
    kpair_mem_prod.mpr ⟨seq_mem _, vnat_mem_omega _⟩
  refine ⟨fun x => ⟨key x, key_mem x⟩, ?_⟩
  intro x y he
  have keys : key x = key y := congrArg Subtype.val he
  obtain ⟨hs, hi⟩ := kpair_inj keys
  have hs' := congrArg finiteSequenceList hs
  change finiteSequenceList (finiteSequenceOfList ((coeffs (polynomial x)).map Subtype.val)) =
    finiteSequenceList (finiteSequenceOfList ((coeffs (polynomial y)).map Subtype.val)) at hs'
  simp only [finiteSequenceList_ofList] at hs'
  have hl : coeffs (polynomial x) = coeffs (polynomial y) :=
    (List.map_inj_right (fun a b => @Subtype.ext _ _ a b)).mp hs'
  have hp : polynomial x = polynomial y := by
    rw [← coeffs_spec (polynomial x), ← coeffs_spec (polynomial y), hl]
  have hidx := vnat_inj hi
  change (rootList (polynomial x)).idxOf x = (rootList (polynomial y)).idxOf y at hidx
  rw [hp] at hidx
  let roots := rootList (polynomial y)
  have hx : x ∈ roots := by
    change x ∈ rootList (polynomial y)
    rw [← hp]
    exact root_mem x
  have hy : y ∈ roots := root_mem y
  have hix := List.idxOf_lt_length_of_mem hx
  have hiy := List.idxOf_lt_length_of_mem hy
  let i : Fin roots.length := ⟨roots.idxOf x, hix⟩
  let j : Fin roots.length := ⟨roots.idxOf y, hiy⟩
  have hij : i = j := Fin.ext hidx
  exact (List.getElem_idxOf hix).symm.trans
    ((congrArg (fun k : Fin roots.length => roots[k.val]) hij).trans (List.getElem_idxOf hiy))

end Jech.Chapter05
