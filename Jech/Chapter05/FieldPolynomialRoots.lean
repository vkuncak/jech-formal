import Jech.Chapter05.FieldPolynomials

/-!
# Roots and minimal polynomials

A polynomial that vanishes at a field element has the corresponding
linear factor. This bounds the number of distinct roots by the degree.
For an element in an extension field, choosing an annihilator of least
degree gives an irreducible polynomial. Division by it shows that it
divides every other annihilator.
-/

namespace Jech.Chapter05.FieldPolynomial

open Lean.Grind

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L]

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** If a polynomial vanishes at a field element, the associated
linear polynomial divides it.
**Proof idea:** The remainder upon linear division is constant, and
evaluation at the root forces that constant to be zero.
**Formalization:** Evaluation fixes the coefficients in the base field. -/
theorem linear_factor_of_root {p : FieldPolynomial K} {x : K}
    (hp : evalMap id x p = 0) : ∃ q, p = (X - C x) * q := by
  have hlin := size_X_sub_C x
  have hlin0 : X - C x ≠ 0 := by
    intro he
    rw [size_eq_zero_iff.mpr he] at hlin
    omega
  have hmap := evalMap_isFieldMap x (FieldMap.id (K := K))
  have hz : evalMap id x (X - C x) = 0 := by
    rw [hmap.map_sub, evalMap_X x FieldMap.id, evalMap_C x FieldMap.id]
    change x - x = 0
    grind
  obtain ⟨q, r, he, hlt⟩ := divRem p (X - C x) hlin0
  have hrconst : r = C (r.coeff 0) := eq_C_of_size_le_one (by omega)
  have hr := congrArg (evalMap id x) he
  rw [hp, hmap.map_add, hmap.map_mul, hz, Semiring.zero_mul, AddCommMonoid.zero_add,
    hrconst, evalMap_C x FieldMap.id] at hr
  have hr0 : r = 0 := by
    rw [hrconst, ← show (0 : K) = r.coeff 0 from hr, C_zero]
  exact ⟨q, by simpa only [hr0, Semiring.add_zero] using he⟩

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** A list of distinct roots of a nonzero polynomial has length
at most its degree.
**Proof idea:** Remove one root and its linear factor. Every other root
must be a root of the smaller quotient.
**Formalization:** Distinctness is the no-duplicates property of a finite list. -/
theorem roots_length_lt_size {p : FieldPolynomial K} (hp : p ≠ 0) {roots : List K}
    (hn : roots.Nodup) (he : ∀ x ∈ roots, evalMap id x p = 0) :
    roots.length < p.size := by
  induction roots generalizing p with
  | nil => exact Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hp)
  | cons x xs ih =>
    obtain ⟨q, hq⟩ := linear_factor_of_root (he x List.mem_cons_self)
    have hq0 : q ≠ 0 := by
      intro hz
      exact hp (by simpa only [hz, Semiring.mul_zero] using hq)
    have hlin := size_X_sub_C x
    have hlin0 : X - C x ≠ 0 := by
      intro he
      rw [size_eq_zero_iff.mpr he] at hlin
      omega
    have hm : p.size = q.size + 1 := by
      have hdeg := size_mul hlin0 hq0
      rw [← hq, hlin] at hdeg
      omega
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have hpq : ∀ y ∈ xs, evalMap id y q = 0 := by
      intro y hy
      have hmap := evalMap_isFieldMap y (FieldMap.id (K := K))
      have hyz := he y (List.mem_cons_of_mem x hy)
      rw [hq, hmap.map_mul, hmap.map_sub, evalMap_X y FieldMap.id,
        evalMap_C y FieldMap.id] at hyz
      rcases Field.of_mul_eq_zero hyz with hd | hqz
      · change y - x = 0 at hd
        have hxy : y = x := by grind
        exact False.elim (hx (hxy ▸ hy))
      · exact hqz
    have hlen := ih hq0 hxs hpq
    simp only [List.length_cons]
    omega

/-- **Source:** Jech, Chapter 5, algebraic closure application, p. 50.
**Statement:** An algebraic element admits a nonconstant irreducible
annihilator which divides every annihilator.
**Proof idea:** Choose a nonzero annihilator of least degree. A remainder
of smaller degree cannot vanish unless it is zero, and a factorization
would force one of the factors to vanish.
**Formalization:** The base embedding is given by its operation-preserving map. -/
theorem minimal_annihilator {f : K → L} (x : L) (hf : FieldMap f)
    (hex : ∃ p : FieldPolynomial K, p ≠ 0 ∧ evalMap f x p = 0) :
    ∃ p : FieldPolynomial K, Irreducible p ∧ evalMap f x p = 0 ∧
      ∀ a, evalMap f x a = 0 → ∃ q, a = p * q := by
  let P := fun n => ∃ p : FieldPolynomial K, p ≠ 0 ∧ p.size = n ∧ evalMap f x p = 0
  have hP : ∃ n, P n := by
    obtain ⟨p, hp, he⟩ := hex
    exact ⟨p.size, p, hp, rfl, he⟩
  obtain ⟨n, ⟨p, hp, hpn, hpz⟩, hmin⟩ := exists_leastNat hP
  have hmap := evalMap_isFieldMap x hf
  have hp1 : 1 < p.size := by
    apply Classical.byContradiction
    intro hn
    have hconst := eq_C_of_size_le_one (show p.size ≤ 1 by omega)
    have hev := congrArg (evalMap f x) hconst
    rw [hpz, evalMap_C x hf] at hev
    have hz : f (p.coeff 0) = 0 := hev.symm
    have hzero : p.coeff 0 = 0 := hf.injective (by rw [hf.map_zero, hz])
    exact hp (hconst.trans (by rw [hzero, C_zero]))
  refine ⟨p, ⟨hp1, ?_⟩, hpz, ?_⟩
  · intro a b hab
    apply Classical.byContradiction
    intro hn
    have ha : 1 < a.size := by omega
    have hb : 1 < b.size := by omega
    have ha0 : a ≠ 0 := fun he => by have := size_eq_zero_iff.mpr he; omega
    have hb0 : b ≠ 0 := fun he => by have := size_eq_zero_iff.mpr he; omega
    have hd := size_mul ha0 hb0
    rw [← hab] at hd
    rw [hab, hmap.map_mul] at hpz
    rcases Field.of_mul_eq_zero hpz with haz | hbz
    · have hle := hmin a.size ⟨a, ha0, rfl, haz⟩
      omega
    · have hle := hmin b.size ⟨b, hb0, rfl, hbz⟩
      omega
  · intro a haz
    obtain ⟨q, r, he, hlt⟩ := divRem a p hp
    have hr : evalMap f x r = 0 := by
      have hav := congrArg (evalMap f x) he
      rw [haz, hmap.map_add, hmap.map_mul, hpz, Semiring.zero_mul, AddCommMonoid.zero_add] at hav
      exact hav.symm
    have hr0 : r = 0 := by
      apply Classical.byContradiction
      intro hn
      have hle := hmin r.size ⟨r, hn, rfl, hr⟩
      omega
    exact ⟨q, by simpa only [hr0, Semiring.add_zero] using he⟩

end Jech.Chapter05.FieldPolynomial
