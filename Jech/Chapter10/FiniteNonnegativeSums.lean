import Jech.Chapter04.ExtendedNonnegative
import Jech.Chapter03.FiniteCardinals
import Init.Data.List.Perm

/-!
# Summing over a finite internal set

## Finite subsums before arbitrary sums

Equation (10.10) defines a nonnegative sum over an arbitrary set
by taking the supremum of its finite subsums. We first make the
finite subsum precise. If $r$ is a function on an index set and
$E$ is a finite subset, then

$$\sum_{i\in E}r(i)$$

must count each index exactly once and must not depend on the order
in which those indices are listed. The already proved finite-set
bridge supplies a duplicate-free finite list of the members of $E$.
Adding along such a list gives a value independent of the list:
two duplicate-free enumerations have the same members and therefore
differ by a permutation, while nonnegative addition is commutative
and associative.

The index set and value graph remain internal sets. Finite lists
serve only to implement and verify the finite recursion. The
evaluation theorem identifies the resulting value with the sum
along every valid enumeration, so an arbitrary enumeration is not
part of the mathematical meaning.

## The basic comparison laws

The empty sum is zero. Adjoining a new index adds its value once.
All terms are nonnegative, so passing to a smaller finite set can
only decrease the sum. Increasing each value has the same effect
on the sum, and a family of zero values has zero total.

<details class="proof" markdown="1">
<summary>Proof of enumeration independence and finite-sum bounds</summary>

Induct on a permutation proof. Keeping the same first member
preserves equality by congruence; swapping two adjacent members
uses associativity and commutativity; composition preserves equality.
This proves the enumeration theorem. Closure in the extended
nonnegative carrier follows by finite induction from zero and
addition closure.

For monotonicity under inclusion, enumerate the larger set and
filter that enumeration to the smaller one. No duplicates are
introduced, and the filtered list enumerates exactly the smaller
set. Removing a term cannot increase a sum of nonnegative values;
induction proves the comparison. Pointwise monotonicity follows
from monotonicity of addition at each step. These arguments do not
select data for an infinite family and need no additional Choice.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def ennListSum (f : V) : List V → V
  | [] => realZero
  | a :: l => ennAdd (value f a) (ennListSum f l)

private theorem ennListSum_perm (f : V) {l k : List V} (hp : l.Perm k) :
    ennListSum f l = ennListSum f k := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (ennAdd (value f a)) ih
  | swap a b l =>
    change ennAdd (value f b) (ennAdd (value f a) (ennListSum f l)) =
      ennAdd (value f a) (ennAdd (value f b) (ennListSum f l))
    rw [← ennAdd_assoc, ennAdd_comm (value f b) (value f a), ennAdd_assoc]
  | trans _ _ ih ik => exact ih.trans ik

private theorem ennListSum_mem {f : V} {l : List V}
    (hv : ∀ x, x ∈ l → value f x ∈ˢ (ennrealSet : V)) : ennListSum f l ∈ˢ (ennrealSet : V) := by
  induction l with
  | nil => exact realZero_mem_ennrealSet
  | cons a l ih =>
    exact ennAdd_mem (hv a (List.mem_cons_self))
      (ih (fun x hx => hv x (List.mem_cons_of_mem a hx)))

private theorem ennListSum_mono {f g : V} {l : List V}
    (hfg : ∀ x, x ∈ l → value f x ⊆ˢ value g x) : ennListSum f l ⊆ˢ ennListSum g l := by
  induction l with
  | nil => exact Subset.refl _
  | cons a l ih =>
    exact ennAdd_mono (hfg a List.mem_cons_self)
      (ih (fun x hx => hfg x (List.mem_cons_of_mem a hx)))

private theorem ennListSum_filter_le {f : V} (P : V → Prop) {l : List V}
    (hv : ∀ x, x ∈ l → value f x ∈ˢ (ennrealSet : V)) :
    ennListSum f (l.filter (fun x => decide (P x))) ⊆ˢ ennListSum f l := by
  classical
  induction l with
  | nil => exact Subset.refl _
  | cons a l ih =>
    have htail : ∀ x, x ∈ l → value f x ∈ˢ (ennrealSet : V) :=
      fun x hx => hv x (List.mem_cons_of_mem a hx)
    by_cases ha : P a
    · simpa [List.filter_cons, ha, ennListSum] using
        ennAdd_mono (Subset.refl (value f a)) (ih htail)
    · simpa [List.filter_cons, ha, ennListSum] using
        Subset.trans (ih htail) (subset_ennAdd_right (hv a List.mem_cons_self) (ennListSum_mem htail))

/-- **Source:** Jech, Chapter 10, finite subsums in equation (10.10), p.129.
**Definition:** The finite subsum adds each value once along a duplicate-free enumeration of the internal finite index set.
**Rationale:** Permutation invariance makes its value independent of the enumeration.
**Formalization:** Uses the proved internal finite-set/list bridge; the operation is harmlessly totalized to zero outside finite sets. -/
noncomputable def ennFiniteSum (f A : V) : V := by
  classical
  exact if h : FiniteSet A then ennListSum f (Classical.choose (finiteSet_iff_finite_list.mp h)) else realZero

/-- **Source:** Jech, Chapter 10, enumeration independence of finite subsums, p.129.
**Statement:** Every duplicate-free finite enumeration of an internal set computes the same finite subsum.
**Proof:** The chosen enumeration and the supplied one have the same members, hence are permutations; sum invariance gives equality.
**Formalization:** The external list is connected to the internal index set by an exact membership equivalence. -/
theorem ennFiniteSum_eq_list {f A : V} {l : List V} (hl : l.Nodup)
    (he : ∀ x, x ∈ˢ A ↔ x ∈ l) :
    ennFiniteSum f A = l.foldr (fun x s => ennAdd (value f x) s) realZero := by
  have hA : FiniteSet A := finiteSet_iff_finite_list.mpr ⟨l, hl, he⟩
  have hlaw : ∀ k : List V, ennListSum f k = k.foldr (fun x s => ennAdd (value f x) s) realZero := by
    intro k
    induction k with
    | nil => rfl
    | cons a k ih => exact congrArg (ennAdd (value f a)) ih
  unfold ennFiniteSum
  rw [dite_eq_left hA]
  have hc := Classical.choose_spec (finiteSet_iff_finite_list.mp hA)
  exact (ennListSum_perm f ((List.perm_ext_iff_of_nodup hc.1 hl).mpr
    (fun x => (hc.2 x).symm.trans (he x)))).trans (hlaw l)

private theorem ennFiniteSum_eq_ennListSum {f A : V} {l : List V} (hl : l.Nodup)
    (he : ∀ x, x ∈ˢ A ↔ x ∈ l) : ennFiniteSum f A = ennListSum f l := by
  rw [ennFiniteSum_eq_list hl he]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ennAdd (value f a) (l.foldr _ realZero) = ennAdd (value f a) (ennListSum f l)
    have hall : ∀ k : List V, k.foldr (fun x s => ennAdd (value f x) s) realZero = ennListSum f k := by
      intro k
      induction k with
      | nil => rfl
      | cons x k hi => exact congrArg (ennAdd (value f x)) hi
    exact congrArg (ennAdd (value f a)) (hall l)

/-- **Source:** Jech, Chapter 10, empty finite subsum in (10.10), p.129.
**Statement:** The finite sum over the empty internal set is zero.
**Proof:** Use its empty duplicate-free enumeration.
**Formalization:** Fixes the convention needed for empty arbitrary sums. -/
theorem ennFiniteSum_empty (f : V) : ennFiniteSum f empty = (realZero : V) := by
  exact ennFiniteSum_eq_ennListSum (List.nodup_nil) (fun x => by simp only [List.not_mem_nil, iff_false]; exact not_mem_empty x)

/-- **Source:** Jech, Chapter 10, validity of finite subsums in (10.10), p.129.
**Statement:** A finite sum of extended nonnegative values is an extended nonnegative value.
**Proof:** Enumerate the finite set and use closure under zero and addition.
**Formalization:** Only values at actual index-set members need to belong to the codomain. -/
theorem ennFiniteSum_mem {f A : V} (hA : FiniteSet A)
    (hv : ∀ x, x ∈ˢ A → value f x ∈ˢ (ennrealSet : V)) :
    ennFiniteSum f A ∈ˢ (ennrealSet : V) := by
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp hA
  rw [ennFiniteSum_eq_ennListSum hl he]
  exact ennListSum_mem (fun x hx => hv x ((he x).mpr hx))

/-- **Source:** Jech, Chapter 10, adding one term to a finite subsum, p.129.
**Statement:** Adjoining a new index adds exactly its value to the previous finite sum.
**Proof:** Prepend the new index to a duplicate-free enumeration of the old set.
**Formalization:** The absence of the new index is explicit, preventing double counting. -/
theorem ennFiniteSum_adjoin {f A a : V} (hA : FiniteSet A) (ha : ¬ a ∈ˢ A) :
    ennFiniteSum f (binUnion A (sing a)) = ennAdd (value f a) (ennFiniteSum f A) := by
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp hA
  have hn : (a :: l).Nodup := List.nodup_cons.mpr ⟨fun hx => ha ((he a).mpr hx), hl⟩
  have hen : ∀ x, x ∈ˢ binUnion A (sing a) ↔ x ∈ a :: l := by
    intro x
    simp only [mem_binUnion, mem_sing, List.mem_cons, ← he x]
    exact Or.comm
  rw [ennFiniteSum_eq_ennListSum hn hen, ennFiniteSum_eq_ennListSum hl he]
  rfl

/-- **Source:** Jech, Chapter 10, monotonicity of finite subsums in (10.10), p.129.
**Statement:** A subset of a finite nonnegative index family has no larger sum.
**Proof:** Filter a duplicate-free enumeration of the larger set and remove only nonnegative terms.
**Formalization:** Both sums are on internal sets, and finiteness of the smaller set follows from the enumeration. -/
theorem ennFiniteSum_mono {f A B : V} (hB : FiniteSet B) (hAB : A ⊆ˢ B)
    (hv : ∀ x, x ∈ˢ B → value f x ∈ˢ (ennrealSet : V)) :
    ennFiniteSum f A ⊆ˢ ennFiniteSum f B := by
  classical
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp hB
  let k := l.filter (fun x => decide (x ∈ˢ A))
  have hk : k.Nodup := hl.filter _
  have hke : ∀ x, x ∈ˢ A ↔ x ∈ k := by
    intro x
    simp only [k, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨(he x).mp (hAB x hx), hx⟩, fun hx => hx.2⟩
  rw [ennFiniteSum_eq_ennListSum hk hke, ennFiniteSum_eq_ennListSum hl he]
  exact ennListSum_filter_le (fun x => x ∈ˢ A) (fun x hx => hv x ((he x).mpr hx))

/-- **Source:** Jech, Chapter 10, valuewise comparison of finite subsums, p.129.
**Statement:** Increasing every value on a finite index set increases its finite sum.
**Proof:** Use the same enumeration on both sides and apply monotonicity of addition at each step.
**Formalization:** No finiteness of the individual values is required for the inclusion comparison. -/
theorem ennFiniteSum_pointwise_mono {f g A : V} (hA : FiniteSet A)
    (hfg : ∀ x, x ∈ˢ A → value f x ⊆ˢ value g x) :
    ennFiniteSum f A ⊆ˢ ennFiniteSum g A := by
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp hA
  rw [ennFiniteSum_eq_ennListSum hl he, ennFiniteSum_eq_ennListSum hl he]
  exact ennListSum_mono (fun x hx => hfg x ((he x).mpr hx))

/-- **Source:** Jech, Chapter 10, equality of finite subsums in (10.10), p.129.
**Statement:** Equal values on a finite index set give equal finite sums.
**Proof:** Pointwise equality gives monotonicity in both directions.
**Formalization:** Values outside the specified finite set are irrelevant. -/
theorem ennFiniteSum_congr {f g A : V} (hA : FiniteSet A)
    (hfg : ∀ x, x ∈ˢ A → value f x = value g x) : ennFiniteSum f A = ennFiniteSum g A :=
  Subset.antisymm (ennFiniteSum_pointwise_mono hA (fun x hx => (hfg x hx) ▸ Subset.refl _))
    (ennFiniteSum_pointwise_mono hA (fun x hx => (hfg x hx).symm ▸ Subset.refl _))

/-- **Source:** Jech, Chapter 10, zero finite subsums in (10.10), p.129.
**Statement:** A finite family of zero values has finite sum zero.
**Proof:** Enumerate the family and use finite induction with zero plus zero.
**Formalization:** Includes the empty index set and requires equality only at actual indices. -/
theorem ennFiniteSum_zero {f A : V} (hA : FiniteSet A)
    (hz : ∀ x, x ∈ˢ A → value f x = realZero) : ennFiniteSum f A = (realZero : V) := by
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp hA
  rw [ennFiniteSum_eq_ennListSum hl he]
  have hmain : ∀ k : List V, (∀ x, x ∈ k → value f x = realZero) → ennListSum f k = realZero := by
    intro k
    induction k with
    | nil => intro _; rfl
    | cons x k ih =>
      intro hk
      change ennAdd (value f x) (ennListSum f k) = realZero
      rw [hk x List.mem_cons_self, ih (fun y hy => hk y (List.mem_cons_of_mem x hy))]
      exact ennAdd_zero realZero_mem_ennrealSet
  exact hmain l (fun x hx => hz x ((he x).mpr hx))

/-- **Source:** Jech, Chapter 10, singleton finite subsums in (10.10), p.129.
**Statement:** The finite sum over one index is its nonnegative value.
**Proof:** Use the one-element enumeration and the additive zero law.
**Formalization:** The value codomain justifies removal of the trailing zero. -/
theorem ennFiniteSum_singleton {f a : V} (ha : value f a ∈ˢ (ennrealSet : V)) :
    ennFiniteSum f (sing a) = value f a := by
  have hn : ([a] : List V).Nodup := by simp
  have he : ∀ x, x ∈ˢ sing a ↔ x ∈ ([a] : List V) := by
    intro x
    simp only [mem_sing, List.mem_singleton]
  rw [ennFiniteSum_eq_ennListSum hn he]
  exact ennAdd_zero ha

end Jech.Chapter10
