import Jech.Chapter02.Arithmetic

/-!
# Addition of finite ordinals

On finite ordinals the successor rule for ordinal addition can be used
in either argument. Induction on the right argument proves the missing
left successor rule, and then commutativity. These laws apply directly
to the indices of finite coefficient graphs.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, ordinal addition restricted to $\omega$,
pp. 23–24. **Statement:** A successor in the left argument contributes
one successor to the sum of natural ordinals. **Proof:** Induct on the
right argument using its successor equation. **Formalization:** All
arguments belong to the internal natural number development. -/
theorem ordinalAdd_succ_left_finite (a : V) {b : V} (hb : b ∈ˢ (omega : V)) :
    ordinalAdd (vsucc a) b = vsucc (ordinalAdd a b) := by
  apply natural_induction (fun n => ordinalAdd (vsucc a) n = vsucc (ordinalAdd a n)) _ _ hb
  · rw [ordinalAdd_zero, ordinalAdd_zero]
  · intro n hn ih
    rw [ordinalAdd_succ _ (ordinal_natural hn), ordinalAdd_succ _ (ordinal_natural hn), ih]

/-- **Source:** Jech, Chapter 2, ordinal addition restricted to $\omega$,
pp. 23–24. **Statement:** Addition commutes on finite ordinals.
**Proof:** Use the left and right successor equations in natural
induction. **Formalization:** The induction is over the set $\omega$. -/
theorem ordinalAdd_comm_finite {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    ordinalAdd a b = ordinalAdd b a := by
  apply natural_induction (fun n => ordinalAdd a n = ordinalAdd n a) _ _ hb
  · rw [ordinalAdd_zero, ordinalAdd_zero_left (ordinal_natural ha)]
  · intro n hn ih
    rw [ordinalAdd_succ _ (ordinal_natural hn), ordinalAdd_succ_left_finite _ ha, ih]

/-- **Source:** Jech, Chapter 2, ordinal addition restricted to $\omega$,
pp. 23–24. **Statement:** Increasing the left argument of a finite sum
strictly increases the result. **Proof:** Commute the arguments and
use strict increase in the right argument. **Formalization:** Strict
comparison is membership of finite ordinals. -/
theorem ordinalAdd_strictMono_left_finite {a b c : V}
    (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) (hc : c ∈ˢ (omega : V))
    (hab : a ∈ˢ b) : ordinalAdd a c ∈ˢ ordinalAdd b c := by
  rw [ordinalAdd_comm_finite ha hc, ordinalAdd_comm_finite hb hc]
  exact ordinalAdd_strictMono (ordinal_natural hc) (ordinal_natural hb) hab

end Jech.Chapter02
