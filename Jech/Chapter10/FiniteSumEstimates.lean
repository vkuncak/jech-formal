import Jech.Chapter10.FiniteNonnegativeSums
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.RationalOrdinalPrincipalCuts
import Jech.Chapter04.RealOrdinalMultiplicationBridge

/-!
# A common lower bound controls the number of terms

Suppose each value in a finite family is at least a fixed positive
real $c$. If there are $n$ indices, their sum is at least $nc$.
This elementary estimate is the counting step behind (10.8): a
disjoint family in a probability space cannot contain arbitrarily
many sets whose measure is bounded below by the same positive
constant.

The finite index cardinal $n$ is an internal natural ordinal. Its
embedding into the constructed reals gives the product $nc$.

<details class="proof" markdown="1">
<summary>Proof of the finite counting estimate</summary>

Induct on the finite index set. The empty set has internal size zero.
Adjoining a fresh index increases the size from $n$ to $n^+$ and
increases the lower bound from $nc$ to $nc+c$. The new value is at
least $c$, so monotonicity of addition gives the successor estimate.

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

/-- **Source:** Jech, Chapter 10, the finite positive-mass bound behind (10.8), p.128.
**Statement:** If each value on a set of ordinal size n is at least c, its finite sum is at least the real product n times c.
**Proof:** Induct on the finite index set using the successor laws for the ordinal numeral and the finite sum.
**Formalization:** The counting bijection has an internal ordinal domain, and its numeral is an ordinal rational cut. -/
theorem ennFiniteSum_lower_ordinal_mul_constant {f A n c : V} (hn : n ∈ˢ omega)
    (hs : HasSize A n) (hc : c ∈ˢ (realOrdinalSet : V))
    (hbound : ∀ x, x ∈ˢ A → c ⊆ˢ value f x) :
    realOrdinalMul (realOrdinalNat n) c ⊆ˢ ennFiniteSum f A := by
  refine finiteIndexSet_induction (fun A => ∀ n, n ∈ˢ (omega : V) → HasSize A n →
    (∀ x, x ∈ˢ A → c ⊆ˢ value f x) → realOrdinalMul (realOrdinalNat n) c ⊆ˢ ennFiniteSum f A)
    ?_ ?_ (show FiniteSet A from ⟨n, hn, hs⟩) n hn hs hbound
  · intro n hn hs _
    have he : n = empty := (naturals_equinumerous_iff_eq hn empty_mem_omega).mp
      (EquinumerousSets.trans hs (EquinumerousSets.symm empty_hasSize_zero))
    rw [he, show realOrdinalNat (empty : V) = realOrdinalZero from rfl,
      realOrdinalZero_mul hc, ennFiniteSum_ordinal_empty]
    exact Subset.refl _
  · intro A a hA ha ih n hn hs hb
    obtain ⟨m, hm, hAm⟩ := hA
    have he : n = vsucc m := (naturals_equinumerous_iff_eq hn (vsucc_mem_omega hm)).mp
      (EquinumerousSets.trans hs (EquinumerousSets.symm (hasSize_adjoin hAm hm ha)))
    have hboundA : realOrdinalMul (realOrdinalNat m) c ⊆ˢ ennFiniteSum f A :=
      ih m hm hAm (fun x hx => hb x (mem_binUnion.mpr (Or.inl hx)))
    have ha' : a ∈ˢ binUnion A (sing a) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have hnum : realOrdinalNat (vsucc m) = realOrdinalAdd (realOrdinalNat m) realOrdinalOne := by
      change rationalOrdinalReal (rationalOrdinalNat (vsucc m)) = _
      rw [rationalOrdinalNat_succ hm]
      exact rationalOrdinalReal_add (rationalOrdinalNat_mem hm)
        (rationalOrdinalNat_mem (vsucc_mem_omega empty_mem_omega))
    have hreal : realOrdinalNat m ∈ˢ realOrdinalSet := rationalOrdinalReal_mem (rationalOrdinalNat_mem hm)
    rw [he, hnum, realOrdinalMul_add_left hreal realOrdinalOne_mem hc,
      realOrdinalMul_comm realOrdinalOne_mem hc, realOrdinalMul_one hc,
      ennFiniteSum_ordinal_adjoin ⟨m, hm, hAm⟩ ha]
    change ennOrdinalAdd (realOrdinalMul (realOrdinalNat m) c) c ⊆ˢ _
    rw [ennOrdinalAdd_comm (realOrdinalMul (realOrdinalNat m) c) c]
    exact ennOrdinalAdd_mono (hb a ha') hboundA

/-- **Source:** Jech, Chapter 10, the finite positive-mass bound behind (10.8), p.128.
**Statement:** A family of ordinal size n with a common lower value c has finite sum at least nc.
**Proof:** Apply the internal cut estimate and compare the scalar carriers and multiplication.
**Formalization:** This retains the original real operation notation for existing callers. -/
theorem ennFiniteSum_lower_ordinal_constant {f A n c : V} (hn : n ∈ˢ omega)
    (hs : HasSize A n) (hc : c ∈ˢ (realSet : V))
    (hbound : ∀ x, x ∈ˢ A → c ⊆ˢ value f x) :
    realMul (realOrdinalNat n) c ⊆ˢ ennFiniteSum f A := by
  rw [← realOrdinalSet_eq_realSet] at hc
  rw [← realOrdinalMul_eq]
  exact ennFiniteSum_lower_ordinal_mul_constant hn hs hc hbound

/-- **Source:** Jech, Chapter 10, the finite positive-mass bound behind (10.8), p.128.
**Statement:** The finite lower bound also holds in the original numeral presentation.
**Proof:** Compare the two real numerals and apply the ordinal finite-sum estimate.
**Formalization:** The numeral comparison is equality of internal cuts. -/
theorem ennFiniteSum_lower_constant {f A n c : V} (hn : n ∈ˢ omega)
    (hs : HasSize A n) (hc : c ∈ˢ (realSet : V))
    (hbound : ∀ x, x ∈ˢ A → c ⊆ˢ value f x) :
    realMul (realNat n) c ⊆ˢ ennFiniteSum f A := by
  rw [← realOrdinalNat_eq hn]
  exact ennFiniteSum_lower_ordinal_constant hn hs hc hbound

end Jech.Chapter10
