import Jech.Chapter07.FiniteAtomicAlgebras

/-!
# Atoms inside relative algebras

Relative algebras change the unit and complement, but their order
is the ambient order restricted to elements below the new unit.
Consequently a positive element is an atom in a relative algebra
exactly when it is an ambient atom. Passing to a positive relative
part of an atomless algebra therefore remains atomless.

Two boundary cases will matter in Exercise 7.32. The part below
zero has just the zero element. The part below an atom $a$ has
exactly two elements, zero and $a$. In contrast, an atomless
nontrivial algebra cannot be finite, because every finite Boolean
algebra has an atom. These facts distinguish the finite factors
from the factors that absorb countable powers.

<details class="proof" markdown="1">
<summary>Order restriction and the two-element boundary</summary>

If $x\le a$, any positive $y\le x$ also lies below $a$.
Thus the tests for minimal positivity are identical in the
ambient and relative algebras. The same observation shows that
first restricting below $a$ and then below $x$ gives the same
actual carrier as restricting directly below $x$.

For an atom $a$, minimality says that every member below $a$
is either zero or $a$. Conversely both belong to that carrier.
An explicit graph sends the two natural binary values to these
two distinct members and is a bijection. No cardinal arithmetic
or Choice is needed for this boundary computation.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, nested relative parts in Exercise 7.32, p.88.
**Statement:** Comparison of two carrier elements gives inclusion of their relative carriers.
**Proof:** Compose the two ambient order comparisons.
**Formalization:** This is inclusion of actual separated sets. -/
theorem relativeBooleanAlgebra_mono {a b : V} (ha : a ∈ˢ B) (hb : b ∈ˢ B)
    (hab : BooleanLE zero meet neg a b) :
    relativeBooleanAlgebra hB a ⊆ˢ relativeBooleanAlgebra hB b := by
  intro x hx
  have hh := mem_relativeBooleanAlgebra.mp hx
  exact mem_relativeBooleanAlgebra.mpr ⟨hh.1, hB.le_trans hh.1 ha hb hh.2 hab⟩

/-- **Source:** Jech, Chapter 7, iterated relative algebras in Exercise 7.32, p.88.
**Statement:** Restricting a relative algebra below one of its members gives the same carrier as the direct ambient restriction.
**Proof:** Relative comparison agrees with ambient comparison, and transitivity gives membership in the first relative carrier.
**Formalization:** Proves equality despite the different formulas for relative complementation. -/
theorem relativeBooleanAlgebra_nested {a x : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hx : x ∈ˢ relativeBooleanAlgebra hB a) :
    relativeBooleanAlgebra (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) x =
      relativeBooleanAlgebra hB x := by
  apply ext
  intro y
  constructor
  · intro hy
    have hh := mem_relativeBooleanAlgebra.mp hy
    exact mem_relativeBooleanAlgebra.mpr ⟨(mem_relativeBooleanAlgebra.mp hh.1).1,
      (relativeBooleanAlgebra_le_iff ha hne hh.1 hx).mp hh.2⟩
  · intro hy
    have hh := mem_relativeBooleanAlgebra.mp hy
    have hyA := relativeBooleanAlgebra_mono (hB := hB)
      (mem_relativeBooleanAlgebra.mp hx).1 ha (mem_relativeBooleanAlgebra.mp hx).2 y hy
    exact mem_relativeBooleanAlgebra.mpr ⟨hyA,
      (relativeBooleanAlgebra_le_iff ha hne hyA hx).mpr hh.2⟩

/-- **Source:** Jech, Chapter 7, relative atoms in Exercise 7.32, p.88.
**Statement:** A member of a positive relative carrier is an atom there exactly when it is an ambient atom.
**Proof:** Every smaller positive element lies in the same relative carrier, where comparisons agree.
**Formalization:** Preserves all membership and positivity hypotheses. -/
theorem relativeBooleanAlgebra_atom_iff {a x : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hx : x ∈ˢ relativeBooleanAlgebra hB a) :
    IsBooleanAtom (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) x ↔ IsBooleanAtom hB x := by
  constructor
  · intro hat
    refine ⟨(mem_relativeBooleanAlgebra.mp hx).1, hat.2.1, ?_⟩
    intro y hy hyn hyx
    have hyA : y ∈ˢ relativeBooleanAlgebra hB a := mem_relativeBooleanAlgebra.mpr ⟨hy,
      hB.le_trans hy (mem_relativeBooleanAlgebra.mp hx).1 ha hyx (mem_relativeBooleanAlgebra.mp hx).2⟩
    exact hat.2.2 y hyA hyn ((relativeBooleanAlgebra_le_iff ha hne hyA hx).mpr hyx)
  · intro hat
    refine ⟨hx, hat.2.1, ?_⟩
    intro y hy hyn hyx
    exact hat.2.2 y (mem_relativeBooleanAlgebra.mp hy).1 hyn
      ((relativeBooleanAlgebra_le_iff ha hne hy hx).mp hyx)

/-- **Source:** Jech, Chapter 7, atomless relative parts in Exercise 7.32, p.88.
**Statement:** Every positive relative part of an atomless algebra is atomless.
**Proof:** A relative atom would be an ambient atom by the preceding equivalence.
**Formalization:** The relative Boolean algebra has its actual positive unit. -/
theorem relativeBooleanAlgebra_atomless (hat : IsAtomlessBooleanAlgebra hB)
    {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsAtomlessBooleanAlgebra (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) := by
  intro x hx hxat
  exact hat x (mem_relativeBooleanAlgebra.mp hx).1 ((relativeBooleanAlgebra_atom_iff ha hne hx).mp hxat)

/-- **Source:** Jech, Chapter 7, infinite atomless factors in Exercise 7.32, p.88.
**Statement:** A nontrivial atomless Boolean algebra is infinite.
**Proof:** Finite atomicity would supply an atom below its nonzero unit.
**Formalization:** Infinitude is the original internal failure of finite equinumerosity, with no Choice premise. -/
theorem atomlessBooleanAlgebra_infinite (hat : IsAtomlessBooleanAlgebra hB) : InfiniteSet B := by
  intro hfin
  obtain ⟨a, ha, _⟩ := finiteBooleanAlgebra_atomic (hB := hB) hfin one hB.one_mem (Ne.symm hB.zero_ne_one)
  exact hat a ha.1 ha

/-- **Source:** Jech, Chapter 7, the finite stable-factor boundary in Exercise 7.32, p.88.
**Statement:** The relative carrier below an atom consists exactly of zero and that atom.
**Proof:** Minimal positivity leaves those two possibilities, and both satisfy the defining bound.
**Formalization:** An exact equality of internal sets. -/
theorem IsBooleanAtom.relative_carrier {a : V} (ha : IsBooleanAtom hB a) :
    relativeBooleanAlgebra hB a = upair zero a := by
  apply ext
  intro x
  constructor
  · intro hx
    have hh := mem_relativeBooleanAlgebra.mp hx
    exact mem_upair.mpr (ha.below_eq_zero_or_eq hh.1 hh.2)
  · intro hx
    rcases mem_upair.mp hx with rfl | rfl
    · exact mem_relativeBooleanAlgebra.mpr ⟨hB.zero_mem, hB.zero_le ha.1⟩
    · exact mem_relativeBooleanAlgebra.mpr ⟨ha.1, hB.le_refl ha.1⟩

/-- **Source:** Jech, Chapter 7, two-element relative factors in Exercise 7.32, p.88.
**Statement:** The relative algebra below an atom is equinumerous with the natural two-element set.
**Proof:** Use the graph sending the two binary natural values to zero and the atom.
**Formalization:** Supplies an actual internal bijection, not just a statement that the carrier has two named members. -/
theorem IsBooleanAtom.relative_equinumerous_two {a : V} (ha : IsBooleanAtom hB a) :
    EquinumerousSets (relativeBooleanAlgebra hB a) (vnat 2) := by
  classical
  rw [ha.relative_carrier]
  apply EquinumerousSets.symm
  let F := fun n : V => if n = empty then zero else a
  have hF0 : F empty = zero := ite_eq_left rfl
  have hF1 : F (vsucc empty) = a := ite_eq_right (vsucc_ne_empty empty)
  refine ⟨graph (vnat 2) F, graph_isBijectionFrom ?_ ?_ ?_⟩
  · intro n hn
    rcases mem_two_iff.mp hn with rfl | rfl
    · exact hF0.symm ▸ mem_upair.mpr (Or.inl rfl)
    · exact hF1.symm ▸ mem_upair.mpr (Or.inr rfl)
  · intro n m hn hm he
    rcases mem_two_iff.mp hn with rfl | rfl <;> rcases mem_two_iff.mp hm with rfl | rfl
    · rfl
    · exact (ha.2.1 (hF1.symm.trans (he.symm.trans hF0))).elim
    · exact (ha.2.1 (hF1.symm.trans (he.trans hF0))).elim
    · rfl
  · intro x hx
    rcases mem_upair.mp hx with rfl | rfl
    · exact ⟨empty, mem_two_iff.mpr (Or.inl rfl), hF0⟩
    · exact ⟨vsucc empty, mem_two_iff.mpr (Or.inr rfl), hF1⟩

/-- **Source:** Jech, Chapter 7, zero-part boundary in Exercise 7.32, p.88.
**Statement:** The relative carrier below zero is the singleton consisting of zero.
**Proof:** The zero comparison forces equality; zero itself belongs.
**Formalization:** The trivial carrier is retained as a set even though it is not a nontrivial Boolean algebra. -/
theorem relativeBooleanAlgebra_zero
    (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    relativeBooleanAlgebra hB zero = sing zero := by
  apply ext
  intro x
  constructor
  · intro hx
    have hh := mem_relativeBooleanAlgebra.mp hx
    exact mem_sing.mpr ((hB.le_zero_iff hh.1).mp hh.2)
  · intro hx
    obtain rfl := mem_sing.mp hx
    exact mem_relativeBooleanAlgebra.mpr ⟨hB.zero_mem, hB.le_refl hB.zero_mem⟩

/-- **Source:** Jech, Chapter 7, unit-part boundary in Exercise 7.32, p.88.
**Statement:** The relative carrier below one is the entire original carrier.
**Proof:** Every carrier element lies below the unit.
**Formalization:** Gives an actual carrier equality used in degenerate decompositions. -/
theorem relativeBooleanAlgebra_one
    (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    relativeBooleanAlgebra hB one = B := by
  apply Subset.antisymm sep_subset
  exact fun x hx => mem_sep.mpr ⟨hx, hB.le_one hx⟩

end Jech.Chapter07
