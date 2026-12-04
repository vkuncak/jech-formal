import Jech.Chapter02.FiniteOrdinalArithmetic

/-!
# Multiplication and division of finite ordinals

The multiplication recursion on finite ordinals admits a successor
rule in the left argument as well as the right. This gives
commutativity and distributivity on both sides. Ordinal division of
two finite ordinals has a finite quotient and remainder.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, ordinal multiplication restricted to
$\omega$, pp. 23–24. **Statement:** Increasing the left factor by one
adds the right factor to the product. **Proof:** Induct on the right
factor and commute the two finite addends at the successor stage.
**Formalization:** The factors are internal finite ordinals. -/
theorem ordinalMul_succ_left_finite {a b : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    ordinalMul (vsucc a) b = ordinalAdd (ordinalMul a b) b := by
  have haO := ordinal_natural ha
  apply natural_induction (fun n => ordinalMul (vsucc a) n = ordinalAdd (ordinalMul a n) n) _ _ hb
  · rw [ordinalMul_zero, ordinalMul_zero, ordinalAdd_zero]
  · intro n hn ih
    have hnO := ordinal_natural hn
    have hProd := ordinal_mul haO hnO
    rw [ordinalMul_succ _ hnO, ih, ordinalMul_succ _ hnO,
      ordinalAdd_succ _ haO, ordinalAdd_succ _ hnO,
      ← ordinalAdd_assoc hProd hnO haO, ← ordinalAdd_assoc hProd haO hnO,
      ordinalAdd_comm_finite hn ha]

/-- **Source:** Jech, Chapter 2, ordinal multiplication restricted to
$\omega$, pp. 23–24. **Statement:** Multiplication commutes on finite
ordinals. **Proof:** Induct on the right factor using both successor
equations. **Formalization:** No external numeral indexes the proof. -/
theorem ordinalMul_comm_finite {a b : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    ordinalMul a b = ordinalMul b a := by
  apply natural_induction (fun n => ordinalMul a n = ordinalMul n a) _ _ hb
  · rw [ordinalMul_zero, ordinalMul_zero_left (ordinal_natural ha)]
  · intro n hn ih
    rw [ordinalMul_succ _ (ordinal_natural hn), ordinalMul_succ_left_finite hn ha, ih]

/-- **Source:** Jech, Chapter 2, ordinal multiplication restricted to
$\omega$, pp. 23–24. **Statement:** The first two factors of a
three-factor finite product can be exchanged. **Proof:** Associate,
commute the first product, and associate back.
**Formalization:** The factors are internal finite ordinals. -/
theorem ordinalMul_left_comm_finite {a b c : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V)) :
    ordinalMul a (ordinalMul b c) = ordinalMul b (ordinalMul a c) := by
  rw [ordinalMul_assoc (ordinal_natural ha) (ordinal_natural hb) (ordinal_natural hc),
    ordinalMul_comm_finite ha hb,
    ← ordinalMul_assoc (ordinal_natural hb) (ordinal_natural ha) (ordinal_natural hc)]

/-- **Source:** Jech, Chapter 2, cancellation for ordinal multiplication,
pp. 23–24. **Statement:** A common nonzero left factor cancels from an
equality of finite products. **Proof:** Unequal right factors would
give strictly ordered products. **Formalization:** Ordered comparison
is ordinal membership. -/
theorem ordinalMul_left_cancel_finite {k a b : V} (hk : k ∈ˢ (omega : V)) (hk0 : k ≠ empty)
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (h : ordinalMul k a = ordinalMul k b) : a = b := by
  have hkO := ordinal_natural hk
  have haO := ordinal_natural ha
  have hbO := ordinal_natural hb
  rcases haO.trichotomy hbO with hlt | he | hgt
  · have hlt' := ordinalMul_strictMono hkO hk0 hbO hlt
    exact ((ordinal_mul hkO hbO).not_mem_self (h ▸ hlt')).elim
  · exact he
  · have hgt' := ordinalMul_strictMono hkO hk0 haO hgt
    exact ((ordinal_mul hkO haO).not_mem_self (h.symm ▸ hgt')).elim

/-- **Source:** Jech, Chapter 2, ordinal multiplication restricted to
$\omega$, pp. 23–24. **Statement:** Multiplication of finite ordinals
distributes over addition of its left factor. **Proof:** Commute
factors and apply the ordinal distributive law.
**Formalization:** Strict restrictions to omega justify commutativity. -/
theorem ordinalMul_add_left_finite {a b c : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V)) :
    ordinalMul (ordinalAdd a b) c = ordinalAdd (ordinalMul a c) (ordinalMul b c) := by
  rw [ordinalMul_comm_finite (ordinalAdd_mem_omega ha hb) hc,
    ordinalMul_add (ordinal_natural hc) (ordinal_natural ha) (ordinal_natural hb),
    ordinalMul_comm_finite hc ha, ordinalMul_comm_finite hc hb]

/-- **Source:** Jech, Chapter 2, finite instance of Lemma 2.25(iv), p. 24.
**Statement:** Division of a finite ordinal by a nonzero finite ordinal
has a finite quotient and remainder. **Proof:** The remainder is below
the divisor. The quotient is at most the dividend by the ordinal
product and sum bounds. **Formalization:** Both witnesses belong to
omega, and uniqueness follows from the ordinal division theorem. -/
theorem finiteOrdinal_division {a g : V} (ha : a ∈ˢ (omega : V)) (hane : a ≠ empty)
    (hg : g ∈ˢ (omega : V)) :
    ∃ b r, b ∈ˢ (omega : V) ∧ r ∈ˢ a ∧ g = ordinalAdd (ordinalMul a b) r ∧
      ∀ c s, c ∈ˢ (omega : V) → s ∈ˢ a → g = ordinalAdd (ordinalMul a c) s →
        c = b ∧ s = r := by
  have haO := ordinal_natural ha
  have hgO := ordinal_natural hg
  obtain ⟨b, r, hbO, hr, he, huniq⟩ := ordinal_division haO hane hgO
  have hmulSub : ordinalMul a b ⊆ˢ g := he.symm ▸
    ordinalAdd_left_subset (ordinal_mul haO hbO) (haO.mem hr)
  have hbSub := Subset.trans (ordinalMul_right_subset haO hane hbO) hmulSub
  have hb : b ∈ˢ (omega : V) := by
    rcases (hbO.subset_iff hgO).mp hbSub with h | h
    · exact h.symm ▸ hg
    · exact omega_transitive _ _ hg h
  exact ⟨b, r, hb, hr, he, fun c s hc hs h => huniq c s (ordinal_natural hc) hs h⟩

end Jech.Chapter02
