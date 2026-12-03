import Jech.Chapter10.FiniteNonnegativeSums

/-!
# Relabelling finite sums and discarding zero terms

Two elementary facts make the arbitrary-sum construction useful
for measures. First, an injective relabelling of a finite family
preserves its sum when corresponding values agree. Injectivity is
essential: it prevents two indices from being merged into one.
Second, deleting indices at which the value is zero preserves the
sum. Neither operation chooses a new ordering of the family.

We prove both facts for actual finite internal sets. A finite
enumeration serves as a proof device: relabelling maps that list
without introducing duplicates, while deletion filters it. The
enumeration-independence theorem then gives the intended equalities
of internal finite sums.

<details class="proof" markdown="1">
<summary>Proof of the two finite-sum transport laws</summary>

Take a duplicate-free enumeration of the source set. An injective
assignment maps it to a duplicate-free enumeration of the image.
Corresponding entries have equal values, so induction along the
source list proves equality of the two folded sums. The finite-sum
enumeration theorem identifies both folds with the internal sums.

For deletion, filter the enumeration by membership in the retained
set. At a retained entry both folds add the same value. At a deleted
entry the original value is zero, and adding zero leaves the valid
nonnegative tail sum unchanged. The filtered list enumerates exactly
the intersection of the original finite index set with the retained
set. This proves the claimed equality, including the empty cases.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

omit [SetTheory V] in
private theorem nodup_map_on (F : V → V) {l : List V} (hl : l.Nodup)
    (hinj : ∀ a, a ∈ l → ∀ b, b ∈ l → F a = F b → a = b) : (l.map F).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
      exact ha ((hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self he) ▸ hb)
    · exact ih ht (fun x hx y hy he =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) he)

private theorem fold_sum_map_eq {f g : V} (F : V → V) (l : List V)
    (he : ∀ x, x ∈ l → value g (F x) = value f x) :
    (l.map F).foldr (fun x s => ennAdd (value g x) s) realZero =
      l.foldr (fun x s => ennAdd (value f x) s) realZero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ennAdd (value g (F a)) ((l.map F).foldr _ realZero) =
      ennAdd (value f a) (l.foldr _ realZero)
    rw [he a List.mem_cons_self, ih (fun x hx => he x (List.mem_cons_of_mem a hx))]

/-- **Source:** Jech, Chapter 10, relabelling finite subsums in (10.10) and Lemma 10.6, p.129.
**Statement:** An injective relabelling of a finite index set preserves its sum when corresponding values agree.
**Proof:** Map a duplicate-free enumeration, prove it remains duplicate-free, and identify the two folded value lists.
**Formalization:** The resulting index set is the actual Replacement image; injectivity is required only on the source set. -/
theorem ennFiniteSum_injective_image {f g E : V} (F : V → V) (hE : FiniteSet E)
    (hinj : ∀ x, x ∈ˢ E → ∀ y, y ∈ˢ E → F x = F y → x = y)
    (hvalues : ∀ x, x ∈ˢ E → value g (F x) = value f x) :
    ennFiniteSum g (image F E) = ennFiniteSum f E := by
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp hE
  have hm := nodup_map_on F hl (fun x hx y hy hxy =>
    hinj x ((he x).mpr hx) y ((he y).mpr hy) hxy)
  have henum : ∀ y, y ∈ˢ image F E ↔ y ∈ l.map F := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hyx⟩ := mem_image.mp hy
      exact List.mem_map.mpr ⟨x, (he x).mp hx, hyx.symm⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
      exact mem_image.mpr ⟨x, (he x).mpr hx, hxy.symm⟩
  rw [ennFiniteSum_eq_list hm henum, ennFiniteSum_eq_list hl he]
  exact fold_sum_map_eq F l (fun x hx => hvalues x ((he x).mpr hx))

private theorem fold_sum_mem {f : V} (l : List V)
    (hv : ∀ x, x ∈ l → value f x ∈ˢ (ennrealSet : V)) :
    l.foldr (fun x s => ennAdd (value f x) s) realZero ∈ˢ (ennrealSet : V) := by
  induction l with
  | nil => exact realZero_mem_ennrealSet
  | cons a l ih =>
    exact ennAdd_mem (hv a List.mem_cons_self)
      (ih (fun x hx => hv x (List.mem_cons_of_mem a hx)))

private theorem fold_sum_filter_zero {f : V} (P : V → Prop) (l : List V)
    (hv : ∀ x, x ∈ l → value f x ∈ˢ (ennrealSet : V))
    (hz : ∀ x, x ∈ l → ¬ P x → value f x = realZero) :
    l.foldr (fun x s => ennAdd (value f x) s) realZero =
      (l.filter (fun x => decide (P x))).foldr (fun x s => ennAdd (value f x) s) realZero := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hvt : ∀ x, x ∈ l → value f x ∈ˢ (ennrealSet : V) :=
      fun x hx => hv x (List.mem_cons_of_mem a hx)
    have hzt : ∀ x, x ∈ l → ¬ P x → value f x = realZero :=
      fun x hx hn => hz x (List.mem_cons_of_mem a hx) hn
    by_cases ha : P a
    · simpa [List.filter_cons, ha] using congrArg (ennAdd (value f a)) (ih hvt hzt)
    · simpa [List.filter_cons, ha, hz a List.mem_cons_self ha, ennZero_add (fold_sum_mem l hvt)] using ih hvt hzt

/-- **Source:** Jech, Chapter 10, deletion of zero terms in (10.10) and Lemma 10.6, p.129.
**Statement:** Intersecting a finite index set with a set containing all its nonzero terms preserves the finite sum.
**Proof:** Filter a duplicate-free enumeration and remove only entries with value zero.
**Formalization:** Both sums retain the original value graph; zero is removed using the proved extended nonnegative addition law. -/
theorem ennFiniteSum_inter_of_zero {f E J : V} (hE : FiniteSet E)
    (hv : ∀ x, x ∈ˢ E → value f x ∈ˢ (ennrealSet : V))
    (hz : ∀ x, x ∈ˢ E → ¬ x ∈ˢ J → value f x = realZero) :
    ennFiniteSum f E = ennFiniteSum f (inter E J) := by
  classical
  obtain ⟨l, hl, he⟩ := finiteSet_iff_finite_list.mp hE
  let k := l.filter (fun x => decide (x ∈ˢ J))
  have hk : k.Nodup := hl.filter _
  have henum : ∀ x, x ∈ˢ inter E J ↔ x ∈ k := by
    intro x
    simp only [k, mem_inter, List.mem_filter, decide_eq_true_eq, ← he x]
  rw [ennFiniteSum_eq_list hl he, ennFiniteSum_eq_list hk henum]
  exact fold_sum_filter_zero (fun x => x ∈ˢ J) l
    (fun x hx => hv x ((he x).mpr hx)) (fun x hx hn => hz x ((he x).mpr hx) hn)

end Jech.Chapter10
