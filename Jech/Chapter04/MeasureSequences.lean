import Jech.Chapter04.Borel

/-!
# Finite prefixes and disjoint countable families

To prove countable additivity, one first controls finite initial
families. For an internal sequence $F$, its prefix union at $n$ is
the union of the sets $F(i)$ for $i<n$. The empty prefix is empty;
the next prefix adds exactly the set at the previous length.

Any countable family can also be made disjoint in a specified way:
replace $F(n)$ by the part not already in its prefix union. No set is
lost, because the prefix unions of the new family agree exactly with
the original prefix unions. The resulting pieces are disjoint: a
point in an earlier piece has already appeared when a later piece
removes its prefix. These constructions use explicit graphs and
finite induction, with no selection principle.

<details class="proof" markdown="1">
<summary>Proof that disjointification preserves the union</summary>

Induct on the natural prefix length. At a successor stage, the new
union is the previous union together with the part of the next set
outside that previous union. This equals the previous union together
with the entire next set. Thus both families have identical finite
prefix unions. Every member of either countable union occurs in
some finite successor prefix, proving equality of the full unions.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, finite stages in countable measure
additivity, p. 42. **Definition:** Union the values at indices strictly
below the supplied prefix length.
**Rationale:** Connects finite union laws with omega-domain sequences.
**Formalization:** This is the union of an actual Replacement image. -/
noncomputable def setPrefixUnion (F n : V) : V := sUnion (image (value F) n)

/-- **Source:** Jech, Chapter 4, finite-prefix union membership,
p. 42. **Statement:** Membership in the prefix union means membership
in a sequence value at some strictly earlier index.
**Proof:** Unpack union and image membership.
**Formalization:** The index witness is an actual member of the prefix ordinal. -/
theorem mem_setPrefixUnion {F n x : V} :
    x ∈ˢ setPrefixUnion F n ↔ ∃ i, i ∈ˢ n ∧ x ∈ˢ value F i := by
  constructor
  · intro hx
    obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, hi, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 4, zero-length set prefix, p. 42.
**Statement:** The empty prefix has empty union.
**Proof:** It has no possible index witness.
**Formalization:** Includes the initial stage of every later induction. -/
theorem setPrefixUnion_zero (F : V) : setPrefixUnion F empty = empty :=
  eq_empty (fun _ hx => by
    obtain ⟨i, hi, _⟩ := mem_setPrefixUnion.mp hx
    exact not_mem_empty i hi)

/-- **Source:** Jech, Chapter 4, successor set prefixes, p. 42.
**Statement:** The next prefix adds the set at the previous length.
**Proof:** Successor membership is earlier membership or equality
with the previous length.
**Formalization:** An exact set identity, before natural-index restrictions. -/
theorem setPrefixUnion_succ (F n : V) :
    setPrefixUnion F (vsucc n) = binUnion (setPrefixUnion F n) (value F n) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, hx⟩ := mem_setPrefixUnion.mp hx
    rcases mem_vsucc.mp hi with hi | he
    · exact mem_binUnion.mpr (Or.inl (mem_setPrefixUnion.mpr ⟨i, hi, hx⟩))
    · exact mem_binUnion.mpr (Or.inr (he ▸ hx))
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · obtain ⟨i, hi, hx⟩ := mem_setPrefixUnion.mp hx
      exact mem_setPrefixUnion.mpr ⟨i, mem_vsucc.mpr (Or.inl hi), hx⟩
    · exact mem_setPrefixUnion.mpr ⟨n, mem_vsucc.mpr (Or.inr rfl), hx⟩

/-- **Source:** Jech, Chapter 4, bounds on finite set prefixes,
p. 42. **Statement:** Every natural prefix of a sequence of subsets
of X is again a subset of X.
**Proof:** An earlier natural index has a power-set-valued sequence entry.
**Formalization:** The natural-domain condition is used to justify evaluation. -/
theorem setPrefixUnion_subset {F X n : V} (hF : IsFunctionFrom F omega (power X))
    (hn : n ∈ˢ (omega : V)) : setPrefixUnion F n ⊆ˢ X := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_setPrefixUnion.mp hx
  exact mem_power.mp (function_value_mem hF ((ordinal_omega (V := V)).subset_of_mem hn i hi)) x hx

/-- **Source:** Jech, Chapter 4, inclusion of finite prefixes in the
full union, p. 42. **Statement:** Every natural prefix union is included
in the union of the sequence's range.
**Proof:** Its witnessing value belongs to the actual function range.
**Formalization:** Uses exact omega domain rather than an external sequence. -/
theorem setPrefixUnion_subset_full {F Y n : V} (hF : IsFunctionFrom F omega Y)
    (hn : n ∈ˢ (omega : V)) : setPrefixUnion F n ⊆ˢ sUnion (ran F) := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_setPrefixUnion.mp hx
  have hiω := (ordinal_omega (V := V)).subset_of_mem hn i hi
  exact mem_sUnion.mpr ⟨value F i, value_mem_ran hF.1 (hF.2.1.symm ▸ hiω), hx⟩

/-- **Source:** Jech, Chapter 4, finite-prefix algebra closure,
p. 42. **Statement:** A natural prefix union of a sequence in a set
algebra belongs to that algebra.
**Proof:** Natural induction uses empty-set membership and binary union closure.
**Formalization:** Avoids selecting a separate finite enumeration of the prefix. -/
theorem IsSetAlgebra.prefix_mem {M X F n : V} (hM : IsSetAlgebra M X)
    (hF : IsFunctionFrom F omega M) (hn : n ∈ˢ (omega : V)) : setPrefixUnion F n ∈ˢ M := by
  apply natural_induction (fun n => setPrefixUnion F n ∈ˢ M) _ _ hn
  · rw [setPrefixUnion_zero]
    exact hM.empty_mem
  · intro k hk ih
    rw [setPrefixUnion_succ]
    exact hM.union_mem ih (function_value_mem hF hk)

/-- **Source:** Jech, Chapter 4, relative difference in measurable
algebras, p. 42. **Statement:** The difference of two members of a set
algebra belongs to the algebra.
**Proof:** Intersect the first set with the relative complement of the second.
**Formalization:** Carrier inclusion validates this difference identity. -/
theorem IsSetAlgebra.diff_mem {M X A B : V} (hM : IsSetAlgebra M X)
    (hA : A ∈ˢ M) (hB : B ∈ˢ M) : diff A B ∈ˢ M := by
  have h := hM.inter_mem hA (hM.complement_mem hB)
  have he : inter A (diff X B) = diff A B := by
    apply ext
    intro x
    constructor
    · intro hx
      exact mem_diff.mpr ⟨(mem_inter.mp hx).1, (mem_diff.mp (mem_inter.mp hx).2).2⟩
    · intro hx
      have hx' := mem_diff.mp hx
      exact mem_inter.mpr ⟨hx'.1, mem_diff.mpr ⟨hM.member_subset hA x hx'.1, hx'.2⟩⟩
  exact he ▸ h

/-- **Source:** Jech, Chapter 4, disjoint sequences in countable
measure additivity, p. 42. **Definition:** Values at distinct natural
indices are disjoint sets.
**Rationale:** Repeated empty values are permitted, but repeated nonempty
values cannot be counted twice in an additive family.
**Formalization:** Disjointness concerns indices, not merely distinct range members. -/
def IsDisjointSetSequence (F : V) : Prop :=
  ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ≠ j →
    DisjointSets (value F i) (value F j)

/-- **Source:** Jech, Chapter 4, disjointification of countable
families, p. 42. **Definition:** At index n retain exactly the part of
the n-th set outside the union of its earlier sets.
**Rationale:** Gives a specified disjoint family with the same union.
**Formalization:** Replacement forms the actual omega-domain graph. -/
noncomputable def disjointify (F : V) : V :=
  graph omega (fun n => diff (value F n) (setPrefixUnion F n))

/-- **Source:** Jech, Chapter 4, bounded disjointification,
p. 42. **Statement:** Disjointification preserves sequences of subsets
of the carrier.
**Proof:** Each new value is a subset of its original value.
**Formalization:** Proves the output graph's exact domain and range bound. -/
theorem disjointify_function {F X : V} (hF : IsFunctionFrom F omega (power X)) :
    IsFunctionFrom (disjointify F) omega (power X) := by
  apply graph_isFunctionFrom
  intro n hn
  exact mem_power.mpr (Subset.trans sep_subset (mem_power.mp (function_value_mem hF hn)))

/-- **Source:** Jech, Chapter 4, measurable disjointification,
p. 42. **Statement:** Disjointifying a sequence in a set algebra keeps
all its values in the same algebra.
**Proof:** Each removed prefix is a finite algebra union, and relative
difference preserves algebra membership.
**Formalization:** The resulting membership proof does not assume countable closure. -/
theorem IsSetAlgebra.disjointify_function {M X F : V} (hM : IsSetAlgebra M X)
    (hF : IsFunctionFrom F omega M) : IsFunctionFrom (disjointify F) omega M := by
  apply graph_isFunctionFrom
  intro n hn
  exact hM.diff_mem (function_value_mem hF hn) (hM.prefix_mem hF hn)

/-- **Source:** Jech, Chapter 4, exact finite unions after
disjointification, p. 42. **Statement:** Every natural prefix union is
unchanged by disjointification.
**Proof:** At a successor stage the previous union together with the
new remainder equals the previous union together with the whole new set.
**Formalization:** Natural induction proves an equality of actual internal sets. -/
theorem setPrefixUnion_disjointify (F : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    setPrefixUnion (disjointify F) n = setPrefixUnion F n := by
  apply natural_induction (fun n => setPrefixUnion (disjointify F) n = setPrefixUnion F n) _ _ hn
  · rw [setPrefixUnion_zero, setPrefixUnion_zero]
  · intro k hk ih
    rw [setPrefixUnion_succ, setPrefixUnion_succ, ih]
    have hv : value (disjointify F) k = diff (value F k) (setPrefixUnion F k) := value_graph_on _ _ hk
    rw [hv]
    apply ext
    intro x
    simp only [mem_binUnion, mem_diff]
    grind

/-- **Source:** Jech, Chapter 4, countable union preservation under
disjointification, p. 42. **Statement:** An internal subset sequence
and its disjointification have the same full union.
**Proof:** Each disjoint piece lies in its original value. Conversely
every original value lies in a successor prefix, which is unchanged.
**Formalization:** No least-index choice or countable selector is used. -/
theorem disjointify_union {F X : V} (hF : IsFunctionFrom F omega (power X)) :
    sUnion (ran (disjointify F)) = sUnion (ran F) := by
  have hD := disjointify_function hF
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
    obtain ⟨n, hp⟩ := mem_ran.mp hA
    have hn : n ∈ˢ (omega : V) := hD.2.1 ▸ mem_dom.mpr ⟨A, hp⟩
    have he : value (disjointify F) n = A := value_eq_of_pair hD.1 hp
    have hv : value (disjointify F) n = diff (value F n) (setPrefixUnion F n) := value_graph_on _ _ hn
    have hxD : x ∈ˢ diff (value F n) (setPrefixUnion F n) := (he.symm.trans hv) ▸ hx
    exact mem_sUnion.mpr ⟨value F n, value_mem_ran hF.1 (hF.2.1.symm ▸ hn), (mem_diff.mp hxD).1⟩
  · intro hx
    obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
    obtain ⟨n, hp⟩ := mem_ran.mp hA
    have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hp⟩
    have he : value F n = A := value_eq_of_pair hF.1 hp
    have hxP : x ∈ˢ setPrefixUnion F (vsucc n) :=
      mem_setPrefixUnion.mpr ⟨n, mem_vsucc.mpr (Or.inr rfl), he.symm ▸ hx⟩
    rw [← setPrefixUnion_disjointify F (vsucc_mem_omega hn)] at hxP
    exact setPrefixUnion_subset_full hD (vsucc_mem_omega hn) x hxP

/-- **Source:** Jech, Chapter 4, disjointness of the new pieces,
p. 42. **Statement:** Every disjointified family is disjoint at distinct
natural indices.
**Proof:** In whichever direction the indices are ordered, membership
in the earlier original set contradicts exclusion of the later prefix.
**Formalization:** This depends only on the ordinal order of actual natural indices. -/
theorem disjointify_disjoint (F : V) : IsDisjointSetSequence (disjointify F) := by
  intro i hi j hj hne x hx hy
  have hvi : value (disjointify F) i = diff (value F i) (setPrefixUnion F i) := value_graph_on _ _ hi
  have hvj : value (disjointify F) j = diff (value F j) (setPrefixUnion F j) := value_graph_on _ _ hj
  rw [hvi] at hx
  rw [hvj] at hy
  have hx' := mem_diff.mp hx
  have hy' := mem_diff.mp hy
  rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | he | hji
  · exact hy'.2 (mem_setPrefixUnion.mpr ⟨i, hij, hx'.1⟩)
  · exact hne he
  · exact hx'.2 (mem_setPrefixUnion.mpr ⟨j, hji, hy'.1⟩)

/-- **Source:** Jech, Chapter 4, finite additivity of disjoint prefixes,
p. 42. **Statement:** The next value of a disjoint sequence is disjoint
from the union of all its earlier values.
**Proof:** Any point in the earlier prefix has an earlier index witness,
contradicting indexed disjointness with the current value.
**Formalization:** Repeated empty values cause no exception. -/
theorem IsDisjointSetSequence.prefix_disjoint {F n : V} (hF : IsDisjointSetSequence F)
    (hn : n ∈ˢ (omega : V)) : DisjointSets (setPrefixUnion F n) (value F n) := by
  intro x hx hy
  obtain ⟨i, hi, hx⟩ := mem_setPrefixUnion.mp hx
  have hiω := (ordinal_omega (V := V)).subset_of_mem hn i hi
  have hne : i ≠ n := by
    intro he
    exact (ordinal_natural hn).not_mem_self (he ▸ hi)
  exact hF i hiω n hn hne x hx hy

end Jech.Chapter04
