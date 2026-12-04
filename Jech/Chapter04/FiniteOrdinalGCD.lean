import Jech.Chapter04.RationalOrdinalArithmetic
import Jech.Chapter02.FiniteOrdinalMultiplication

/-!
# Common divisors of finite ordinals

Replacing a pair of finite ordinals by the divisor and the remainder
preserves its common divisors. Induction on the second ordinal gives a
greatest common divisor. Scaling the pair by a nonzero ordinal scales
each remainder and hence scales the greatest common divisor.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private theorem divides_self {d : V} (hd : d ∈ˢ (omega : V)) : FiniteOrdinalDivides d d :=
  ⟨vsucc empty, vsucc_mem_omega empty_mem_omega, ordinalMul_one (ordinal_natural hd)⟩

private theorem divides_zero (d : V) : FiniteOrdinalDivides d empty :=
  ⟨empty, empty_mem_omega, ordinalMul_zero d⟩

private theorem divides_mul {d a b : V} (hd : d ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) (ha : FiniteOrdinalDivides d a) :
    FiniteOrdinalDivides d (ordinalMul a b) := by
  obtain ⟨q, hq, rfl⟩ := ha
  exact ⟨ordinalMul q b, ordinalMul_mem_omega hq hb,
    ordinalMul_assoc (ordinal_natural hd) (ordinal_natural hq) (ordinal_natural hb)⟩

private theorem divides_add {d a b : V} (hd : d ∈ˢ (omega : V))
    (ha : FiniteOrdinalDivides d a) (hb : FiniteOrdinalDivides d b) :
    FiniteOrdinalDivides d (ordinalAdd a b) := by
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨r, hr, rfl⟩ := hb
  exact ⟨ordinalAdd q r, ordinalAdd_mem_omega hq hr,
    ordinalMul_add (ordinal_natural hd) (ordinal_natural hq) (ordinal_natural hr)⟩

private theorem divides_of_add {d a b : V} (hd : d ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (ha : FiniteOrdinalDivides d a) (hab : FiniteOrdinalDivides d (ordinalAdd a b)) :
    FiniteOrdinalDivides d b := by
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨r, hr, he⟩ := hab
  have hdO := ordinal_natural hd
  have hqO := ordinal_natural hq
  have hrO := ordinal_natural hr
  have hbO := ordinal_natural hb
  by_cases hd0 : d = empty
  · subst d
    rw [ordinalMul_zero_left hrO, ordinalMul_zero_left hqO, ordinalAdd_zero_left hbO] at he
    exact he ▸ divides_zero empty
  have hsub : q ⊆ˢ r := by
    rcases hqO.trichotomy hrO with h | h | h
    · exact hrO.subset_of_mem h
    · exact h.symm ▸ Subset.refl _
    · have hlt := ordinalMul_strictMono hdO hd0 hqO h
      rw [he] at hlt
      have hbound := ordinalAdd_left_subset (ordinal_mul hdO hqO) hbO
      exact ((ordinal_add (ordinal_mul hdO hqO) hbO).not_mem_self (hbound _ hlt)).elim
  obtain ⟨s, hsO, hs, _⟩ := ordinalAdd_remainder hqO hrO hsub
  have hss := ordinalAdd_right_subset hqO hsO
  rw [hs] at hss
  have hsw : s ∈ˢ (omega : V) := by
    rcases (hsO.subset_iff hrO).mp hss with h | h
    · exact h.symm ▸ hr
    · exact omega_transitive _ _ hr h
  refine ⟨s, hsw, ?_⟩
  apply ordinalAdd_left_cancel (ordinal_mul hdO hqO) (ordinal_mul hdO hsO) hbO
  rwa [← ordinalMul_add hdO hqO hsO, hs]

private theorem divides_subset {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ≠ empty)
    (hd : FiniteOrdinalDivides a b) : a ⊆ˢ b := by
  obtain ⟨q, hq, h⟩ := hd
  have hq0 : q ≠ empty := by
    intro h0
    rw [h0, ordinalMul_zero] at h
    exact hb h.symm
  rw [← h, ordinalMul_comm_finite ha hq]
  exact ordinalMul_right_subset (ordinal_natural hq) hq0 (ordinal_natural ha)

private theorem divides_antisymm {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V))
    (hab : FiniteOrdinalDivides a b) (hba : FiniteOrdinalDivides b a) : a = b := by
  by_cases ha0 : a = empty
  · subst a
    obtain ⟨q, hq, he⟩ := hab
    rw [ordinalMul_zero_left (ordinal_natural hq)] at he
    exact he
  by_cases hb0 : b = empty
  · subst b
    obtain ⟨q, hq, he⟩ := hba
    rw [ordinalMul_zero_left (ordinal_natural hq)] at he
    exact he.symm
  exact Subset.antisymm (divides_subset ha hb0 hab) (divides_subset hb ha0 hba)

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Definition:** A greatest common divisor divides both inputs
and is divisible by every common divisor. **Rationale:** The divisibility
characterization persists through Euclidean division.
**Formalization:** The divisor, factors and quantification are internal. -/
def IsFiniteOrdinalGCD (g a b : V) : Prop :=
  g ∈ˢ (omega : V) ∧ FiniteOrdinalDivides g a ∧ FiniteOrdinalDivides g b ∧
    ∀ d, d ∈ˢ (omega : V) → FiniteOrdinalDivides d a → FiniteOrdinalDivides d b → FiniteOrdinalDivides d g

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** The greatest common divisor is unique.
**Proof:** Any two such divisors divide one another.
**Formalization:** Mutual divisibility yields equality of finite ordinals. -/
theorem IsFiniteOrdinalGCD.unique {g h a b : V} (hg : IsFiniteOrdinalGCD g a b)
    (hh : IsFiniteOrdinalGCD h a b) : g = h :=
  divides_antisymm hg.1 hh.1 (hh.2.2.2 g hg.1 hg.2.1 hg.2.2.1) (hg.2.2.2 h hh.1 hh.2.1 hh.2.2.1)

private theorem gcd_zero {a : V} (ha : a ∈ˢ (omega : V)) : IsFiniteOrdinalGCD a a empty :=
  ⟨ha, divides_self ha, divides_zero a, fun _ _ h _ => h⟩

private theorem gcd_iff_remainder {g a b q r : V} (hq : q ∈ˢ (omega : V)) (hr : r ∈ˢ (omega : V))
    (he : a = ordinalAdd (ordinalMul b q) r) : IsFiniteOrdinalGCD g a b ↔ IsFiniteOrdinalGCD g b r := by
  constructor
  · intro h
    refine ⟨h.1, h.2.2.1, divides_of_add h.1 hr (divides_mul h.1 hq h.2.2.1) (he ▸ h.2.1), ?_⟩
    intro d hd hdb hdr
    exact h.2.2.2 d hd (he.symm ▸ divides_add hd (divides_mul hd hq hdb) hdr) hdb
  · intro h
    refine ⟨h.1, he.symm ▸ divides_add h.1 (divides_mul h.1 hq h.2.1) h.2.2.1, h.2.1, ?_⟩
    intro d hd hda hdb
    exact h.2.2.2 d hd hdb (divides_of_add hd hr (divides_mul hd hq hdb) (he ▸ hda))

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** Every pair of finite ordinals has a greatest
common divisor. **Proof:** Divide by the second ordinal if it is
nonzero and use induction on the smaller remainder.
**Formalization:** This is induction along membership in omega. -/
theorem finiteOrdinal_gcd_exists {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    ∃ g, IsFiniteOrdinalGCD g a b := by
  let P (b : V) := ∀ a, a ∈ˢ (omega : V) → ∃ g, IsFiniteOrdinalGCD g a b
  suffices h : P b from h a ha
  apply (ordinal_omega (V := V)).wellOrder.induction P _ hb
  intro n hn ih m hm
  by_cases hn0 : n = empty
  · exact ⟨m, hn0.symm ▸ gcd_zero hm⟩
  · obtain ⟨q, r, hq, hr, he, _⟩ := finiteOrdinal_division hn hn0 hm
    have hrw := omega_transitive _ _ hn hr
    obtain ⟨g, hg⟩ := ih r hrw hr n hn
    exact ⟨g, (gcd_iff_remainder hq hrw he).mpr hg⟩

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** Multiplying two natural ordinals by the
same natural multiplies their greatest common divisor by that factor.
**Proof:** Dividing two scaled inputs gives the same quotient and a
scaled remainder. Induct through this common sequence of remainders.
**Formalization:** The zero factor case uses the gcd of zero and zero. -/
theorem IsFiniteOrdinalGCD.scale {g a b k : V} (ha : a ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) (h : IsFiniteOrdinalGCD g a b) :
    IsFiniteOrdinalGCD (ordinalMul k g) (ordinalMul k a) (ordinalMul k b) := by
  let P (b : V) := ∀ a g k, a ∈ˢ (omega : V) → k ∈ˢ (omega : V) → IsFiniteOrdinalGCD g a b →
    IsFiniteOrdinalGCD (ordinalMul k g) (ordinalMul k a) (ordinalMul k b)
  suffices hP : P b from hP a g k ha hk h
  apply (ordinal_omega (V := V)).wellOrder.induction P _ hb
  intro b hb ih a g k ha hk h
  have hkO := ordinal_natural hk
  have haO := ordinal_natural ha
  have hbO := ordinal_natural hb
  by_cases hb0 : b = empty
  · subst b
    rw [h.unique (gcd_zero ha), ordinalMul_zero]
    exact gcd_zero (ordinalMul_mem_omega hk ha)
  · obtain ⟨q, r, hq, hr, he, _⟩ := finiteOrdinal_division hb hb0 ha
    have hrw := omega_transitive _ _ hb hr
    have hrO := ordinal_natural hrw
    have hqO := ordinal_natural hq
    have hscaled : ordinalMul k a = ordinalAdd (ordinalMul (ordinalMul k b) q) (ordinalMul k r) := by
      rw [← ordinalMul_assoc hkO hbO hqO, ← ordinalMul_add hkO (ordinal_mul hbO hqO) hrO, ← he]
    have hnext := ih r hrw hr b g k hb hk ((gcd_iff_remainder hq hrw he).mp h)
    exact (gcd_iff_remainder hq (ordinalMul_mem_omega hk hrw) hscaled).mpr hnext

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** A finite ordinal dividing one equals one.
**Proof:** Any such divisor is nonzero and at most one.
**Formalization:** Comparison and divisibility are internal. -/
theorem finiteOrdinalDivides_one {d : V} (hd : d ∈ˢ (omega : V))
    (h : FiniteOrdinalDivides d (vsucc empty)) : d = vsucc empty := by
  have hnz : d ≠ empty := by
    rintro rfl
    obtain ⟨q, hq, he⟩ := h
    rw [ordinalMul_zero_left (ordinal_natural hq)] at he
    exact vsucc_ne_empty _ he.symm
  have hone := (ordinal_empty (V := V)).succ
  rcases ((ordinal_natural hd).subset_iff hone).mp (divides_subset hd (vsucc_ne_empty _) h) with he | hlt
  · exact he
  · rcases mem_vsucc.mp hlt with h | he
    · exact (not_mem_empty _ h).elim
    · exact (hnz he).elim

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** A pair is reduced exactly when its greatest
common divisor is one. **Proof:** One divides both coordinates, and a
finite ordinal dividing one must be one. **Formalization:** The same
reduced predicate is used by the ordinal rational carrier. -/
theorem finiteOrdinal_reduced_iff_gcd_one {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    (∀ d, d ∈ˢ (omega : V) → FiniteOrdinalDivides d a → FiniteOrdinalDivides d b → d = vsucc empty) ↔
      IsFiniteOrdinalGCD (vsucc empty) a b := by
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  constructor
  · intro h
    refine ⟨h1, ⟨a, ha, ordinalMul_one_left (ordinal_natural ha)⟩,
      ⟨b, hb, ordinalMul_one_left (ordinal_natural hb)⟩, ?_⟩
    intro d hd hda hdb
    rw [h d hd hda hdb]
    exact divides_self h1
  · intro h d hd hda hdb
    exact finiteOrdinalDivides_one hd (h.2.2.2 d hd hda hdb)

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** A pair with positive denominator factors
into a nonzero common divisor and a reduced pair, whose denominator is
also positive. **Proof:** Divide by a greatest common divisor. Any
greatest common divisor of the factors scales back to the original
one, so it equals one by cancellation. **Formalization:** The factors
and all quotients belong to omega. -/
theorem exists_finiteOrdinal_reduction {a b : V} (ha : a ∈ˢ (omega : V))
    (hb : b ∈ˢ (omega : V)) (hb0 : b ≠ empty) :
    ∃ g u v, g ∈ˢ (omega : V) ∧ g ≠ empty ∧ u ∈ˢ (omega : V) ∧
      v ∈ˢ (omega : V) ∧ v ≠ empty ∧ ordinalMul g u = a ∧ ordinalMul g v = b ∧
      IsFiniteOrdinalGCD (vsucc empty) u v := by
  obtain ⟨g, hg⟩ := finiteOrdinal_gcd_exists ha hb
  obtain ⟨u, hu, hua⟩ := hg.2.1
  obtain ⟨v, hv, hvb⟩ := hg.2.2.1
  have hg0 : g ≠ empty := by
    intro he
    rw [he, ordinalMul_zero_left (ordinal_natural hv)] at hvb
    exact hb0 hvb.symm
  have hv0 : v ≠ empty := by
    intro he
    rw [he, ordinalMul_zero] at hvb
    exact hb0 hvb.symm
  obtain ⟨d, hd⟩ := finiteOrdinal_gcd_exists hu hv
  have hscaled := hd.scale hu hv hg.1
  rw [hua, hvb] at hscaled
  have he := hscaled.unique hg
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  have hdu : d = vsucc empty := ordinalMul_left_cancel_finite hg.1 hg0 hd.1 h1
    (he.trans (ordinalMul_one (ordinal_natural hg.1)).symm)
  exact ⟨g, u, v, hg.1, hg0, hu, hv, hv0, hua, hvb, hdu ▸ hd⟩

/-- **Source:** Jech, Chapter 4, normalization of rational numbers,
pp. 37–39. **Statement:** Two reduced pairs with positive denominators
and equal cross products have the same coordinates.
**Proof:** Scale each pair by the opposite denominator. The scaled
pairs coincide and their greatest common divisors recover the two
denominators. Cancel the common positive denominator to recover the
numerators. **Formalization:** All four coordinates are finite ordinals. -/
theorem finiteOrdinal_reduced_eq_of_cross {a b c d : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V))
    (hd : d ∈ˢ (omega : V)) (hb0 : b ≠ empty)
    (hab : IsFiniteOrdinalGCD (vsucc empty) a b) (hcd : IsFiniteOrdinalGCD (vsucc empty) c d)
    (he : ordinalMul a d = ordinalMul c b) : a = c ∧ b = d := by
  have h1 := hab.scale ha hb hd
  have h2 := hcd.scale hc hd hb
  rw [ordinalMul_one (ordinal_natural hd), ordinalMul_comm_finite hd ha, he,
    ordinalMul_comm_finite hc hb, ordinalMul_comm_finite hd hb] at h1
  rw [ordinalMul_one (ordinal_natural hb)] at h2
  have hdb : d = b := h1.unique h2
  refine ⟨ordinalMul_left_cancel_finite hb hb0 ha hc ?_, hdb.symm⟩
  rw [ordinalMul_comm_finite hb ha, ordinalMul_comm_finite hb hc]
  exact hdb ▸ he

end Jech.Chapter04
