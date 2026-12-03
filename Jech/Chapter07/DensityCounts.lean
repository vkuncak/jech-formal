import Jech.Chapter07.Filters
import Jech.Chapter04.Rationals

/-!
# Counting a subset along the natural initial segments

## From finite cardinality to a density ratio

The density of a set of natural numbers asks what proportion of a long
initial segment it occupies. At the positive index $n$, that proportion is
$|A\cap n|/n$. Before using a limit, we verify that the numerator really
counts the internal set $A\cap n$.

We read the already constructed natural ordinals by their proved numeral
codes. Filter the duplicate-free list $0,\ldots,n-1$ by membership in $A$.
Its length is the numerator, and a checked internal bijection identifies
that many natural ordinals with $A\cap n$. Thus the finite computation is
a faithful description of set cardinality, not a replacement definition
of the book's finite sets.

Two estimates drive the ideal argument. Inclusion cannot increase the
count, and the count of a union is at most the sum of the two counts.
The inequality can be strict because a point in both sets is counted
twice in the sum. The empty set has count zero, whereas the whole natural
carrier has count $n$.

<details class="proof" markdown="1">
<summary>The counting bridge and the two estimates</summary>

The filtered numeral list contains exactly the members of $A\cap n$.
It has no repetitions by injectivity of numeral coding. The established
finite-enumeration theorem gives a counting graph; finite injection
bounds identify its cardinal with this list's exact length.

Passing from $n$ to $n+1$ adds one to the count exactly when $n\in A$.
Induction on this recurrence proves monotonicity and the union bound.
Each induction step is the corresponding elementary inequality for the
two membership indicators. No Choice hypothesis is needed.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def prefixList (A : V) (n : Nat) : List V := by
  classical
  exact ((List.range n).filter (fun i => decide ((vnat i : V) ∈ˢ A))).map vnat

private theorem prefixList_mem {A x : V} {n : Nat} :
    x ∈ prefixList A n ↔ x ∈ˢ inter A (vnat n) := by
  classical
  simp only [prefixList, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,hA⟩,rfl⟩
    exact mem_inter.mpr ⟨hA,finiteOrdinal_mem_iff.mpr hi⟩
  · intro hx
    obtain ⟨hA,hn⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_finiteOrdinal_iff.mp hn
    exact ⟨i,⟨hi,hA⟩,rfl⟩

private theorem prefixList_nodup (A : V) (n : Nat) : (prefixList A n).Nodup := by
  classical
  unfold prefixList
  change List.Pairwise (fun x y => x ≠ y) (List.map vnat _)
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp (R := fun a b : Nat => a ≠ b)
    (fun h he => h (finiteOrdinal_eq_iff.mp he))
  exact (List.nodup_range).filter _

/-- **Source:** Jech, Chapter 7, density-zero ideal example, p.74.
**Definition:** The initial count is the length of the filtered numeral list below the given finite index.
**Rationale:** Its counting-bijection theorem identifies it with the book's numerator.
**Formalization:** Numerals and finite lists are connected to internal omega and actual finite counting graphs by previously proved bridges. -/
noncomputable def initialCount (A : V) (n : Nat) : Nat := (prefixList A n).length

/-- **Source:** Jech, Chapter 7, numerator in the density ratio, p.74.
**Statement:** The initial segment intersection has exactly the stated initial count.
**Proof:** Enumerate the intersection without duplicates and compare finite counting lengths in both directions.
**Formalization:** The conclusion supplies an actual internal bijection from the count numeral to the intersection. -/
theorem initialCount_hasSize (A : V) (n : Nat) :
    HasSize (inter A (vnat n)) (vnat (initialCount A n)) := by
  let l := prefixList A n
  have hl : l.Nodup := prefixList_nodup A n
  have hen : ∀ x, x ∈ˢ inter A (vnat n) ↔ x ∈ l := fun _ => prefixList_mem.symm
  obtain ⟨k,hk,f,hf⟩ := finiteSet_iff_finite_list.mpr ⟨l,hl,hen⟩
  obtain ⟨m,rfl⟩ := mem_omega_iff.mp hk
  obtain ⟨t,ht,hlen,hten⟩ := vnat_enumeration (V := V) m
  have hleft := injection_enumeration_length_le ⟨hf.1,hf.2.1⟩ ht hten hen
  have hright := injection_enumeration_length_le
    ⟨(inverse_isBijectionFrom hf).1,(inverse_isBijectionFrom hf).2.1⟩ hl hen hten
  rw [hlen] at hleft hright
  have he : m = initialCount A n := Nat.le_antisymm hleft hright
  exact he ▸ ⟨f,hf⟩

/-- **Source:** Jech, Chapter 7, density counts at the empty initial segment, p.74.
**Statement:** The zero initial count is zero.
**Proof:** The initial list is empty.
**Formalization:** This permits a harmless total value at the zero index. -/
theorem initialCount_zero (A : V) : initialCount A 0 = 0 := by
  simp only [initialCount,prefixList,List.range_zero,List.filter_nil,List.map_nil,List.length_nil]

/-- **Source:** Jech, Chapter 7, finite counting step for the density example, p.74.
**Statement:** The next count adds exactly the membership indicator of the new natural point.
**Proof:** Append the last numeral and evaluate the filter.
**Formalization:** This recurrence computes the exact finite numerator already identified by a bijection. -/
theorem initialCount_succ (A : V) (n : Nat) :
    initialCount A (n+1) = initialCount A n + (if (vnat n : V) ∈ˢ A then 1 else 0) := by
  classical
  by_cases h : (vnat n : V) ∈ˢ A <;>
    simp [initialCount,prefixList,List.range_succ,h]

/-- **Source:** Jech, Chapter 7, zero-density empty-set example, p.74.
**Statement:** Every initial count of the empty set is zero.
**Proof:** Induct using the recurrence and empty membership.
**Formalization:** No limiting argument is needed for this numerator. -/
theorem initialCount_empty (n : Nat) : initialCount (empty : V) n = 0 := by
  induction n with
  | zero => exact initialCount_zero _
  | succ n ih => rw [initialCount_succ,ite_eq_right (not_mem_empty (vnat n : V)),ih,Nat.zero_add]

/-- **Source:** Jech, Chapter 7, properness of the density-zero ideal, p.74.
**Statement:** The natural carrier occupies every point of each initial segment.
**Proof:** Every new numeral belongs to omega, so each successor adds one.
**Formalization:** This proves that its positive-index density is exactly one. -/
theorem initialCount_omega (n : Nat) : initialCount (omega : V) n = n := by
  induction n with
  | zero => exact initialCount_zero _
  | succ n ih => rw [initialCount_succ,ite_eq_left (vnat_mem_omega (V := V) n),ih]

/-- **Source:** Jech, Chapter 7, downward closure of density zero, p.74.
**Statement:** Inclusion bounds every initial count.
**Proof:** Induct on the initial segment; an indicator for the smaller set is at most the larger indicator.
**Formalization:** The statement applies to arbitrary sets and counts only their natural members. -/
theorem initialCount_mono {A B : V} (hAB : A ⊆ˢ B) (n : Nat) :
    initialCount A n ≤ initialCount B n := by
  classical
  induction n with
  | zero => rw [initialCount_zero,initialCount_zero]; omega
  | succ n ih =>
    rw [initialCount_succ,initialCount_succ]
    by_cases hA : (vnat n : V) ∈ˢ A
    · rw [ite_eq_left hA,ite_eq_left (hAB _ hA)]
      omega
    · rw [ite_eq_right hA]
      split <;> omega

/-- **Source:** Jech, Chapter 7, union closure of density zero, p.74.
**Statement:** The count of a union is at most the sum of the two counts.
**Proof:** Induct, using the elementary inequality for the three membership indicators.
**Formalization:** Overlap causes only overcounting on the right-hand side. -/
theorem initialCount_binUnion_le (A B : V) (n : Nat) :
    initialCount (binUnion A B) n ≤ initialCount A n + initialCount B n := by
  classical
  induction n with
  | zero => rw [initialCount_zero,initialCount_zero,initialCount_zero]; omega
  | succ n ih =>
    rw [initialCount_succ,initialCount_succ,initialCount_succ]
    by_cases hA : (vnat n : V) ∈ˢ A <;> by_cases hB : (vnat n : V) ∈ˢ B <;>
      simp only [mem_binUnion,hA,hB,or_self,or_true,true_or,ite_true,ite_false] <;> omega

end Jech.Chapter07
