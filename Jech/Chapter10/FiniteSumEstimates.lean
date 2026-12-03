import Jech.Chapter10.FiniteNonnegativeSums
import Jech.Chapter04.RealMultiplication

/-!
# A common lower bound controls the number of terms

Suppose each value in a finite family is at least a fixed positive
real $c$. If there are $n$ indices, their sum is at least $nc$.
This elementary estimate is the counting step behind (10.8): a
disjoint family in a probability space cannot contain arbitrarily
many sets whose measure is bounded below by the same positive
constant.

The finite index cardinal $n$ is an internal natural ordinal. Its
embedding into the constructed reals is used in the product $nc$.
We verify that this internal size agrees with the length of any
duplicate-free enumeration, so the finite-list calculation yields
the intended cardinal statement.

<details class="proof" markdown="1">
<summary>Proof of the finite counting estimate</summary>

An internal bijection from $n$ to the index set gives an injection
in each direction. The finite-enumeration length theorem applied
to those two injections shows that every duplicate-free enumeration
has length $n$. Induct along this enumeration. At length zero both
sides are zero. Adding one term increases the lower bound from
$nc$ to $(n+1)c=nc+c$, and the new term is at least $c$.
Monotonicity of addition proves the successor comparison. No
enumerations of an infinite family are selected.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, finite-family counting in (10.8), p.128.
**Statement:** Every duplicate-free enumeration of a set of internal size n has external length n.
**Proof:** Compare the enumerations through the size bijection and its inverse.
**Formalization:** Uses the proved internal injection/finite-list bridge, not a new finiteness convention. -/
theorem finite_enumeration_length_of_size {A : V} {n : Nat} {l : List V}
    (hs : HasSize A (vnat n)) (hl : l.Nodup) (he : ∀ x, x ∈ˢ A ↔ x ∈ l) :
    l.length = n := by
  obtain ⟨f, hf⟩ := hs
  obtain ⟨k, hk, hklen, hke⟩ := vnat_enumeration (V := V) n
  have hfor := injection_enumeration_length_le ⟨hf.1, hf.2.1⟩ hk hke he
  have hi := inverse_isBijectionFrom hf
  have hback := injection_enumeration_length_le ⟨hi.1, hi.2.1⟩ hl he hke
  rw [hklen] at hfor hback
  exact Nat.le_antisymm hback hfor

private theorem list_sum_lower_constant {f c : V} (hc : c ∈ˢ (realSet : V)) (l : List V)
    (hbound : ∀ x, x ∈ l → c ⊆ˢ value f x) :
    realMul (realOfRat (l.length : Rat)) c ⊆ˢ
      l.foldr (fun x s => ennAdd (value f x) s) realZero := by
  induction l with
  | nil =>
    change realMul realZero c ⊆ˢ realZero
    rw [realZero_mul hc]
    exact Subset.refl _
  | cons a l ih =>
    change realMul (realOfRat ((l.length + 1 : Nat) : Rat)) c ⊆ˢ
      ennAdd (value f a) (l.foldr (fun x s => ennAdd (value f x) s) realZero)
    have hone : ((1 : Nat) : Rat) = (1 : Rat) := rfl
    rw [Rat.natCast_add l.length 1, hone, ← realAdd_realOfRat]
    change realMul (realAdd (realOfRat (l.length : Rat)) realOne) c ⊆ˢ _
    rw [realMul_add_left (realOfRat_mem (l.length : Rat)) real_zero_one_mem.2 hc,
      realMul_comm real_zero_one_mem.2 hc, realMul_one hc]
    change ennAdd (realMul (realOfRat (l.length : Rat)) c) c ⊆ˢ _
    rw [ennAdd_comm _ c]
    exact ennAdd_mono (hbound a List.mem_cons_self)
      (ih (fun x hx => hbound x (List.mem_cons_of_mem a hx)))

/-- **Source:** Jech, Chapter 10, the finite positive-mass bound behind (10.8), p.128.
**Statement:** If each value on a set of natural size n is at least c, its finite sum is at least the real product n times c.
**Proof:** Use the exact enumeration-length bridge and inductive finite addition of the common lower bound.
**Formalization:** The size and its real embedding are internal; the graph is evaluated only at members of the finite index set. -/
theorem ennFiniteSum_lower_constant {f A n c : V} (hn : n ∈ˢ omega)
    (hs : HasSize A n) (hc : c ∈ˢ (realSet : V))
    (hbound : ∀ x, x ∈ˢ A → c ⊆ˢ value f x) :
    realMul (realNat n) c ⊆ˢ ennFiniteSum f A := by
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp (show FiniteSet A from ⟨vnat N, vnat_mem_omega N, hs⟩)
  have hlen := finite_enumeration_length_of_size hs hl he
  rw [realNat_vnat, ennFiniteSum_eq_list hl he, ← hlen]
  exact list_sum_lower_constant hc l (fun x hx => hbound x ((he x).mpr hx))

end Jech.Chapter10
