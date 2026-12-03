import Jech.Chapter07.FilterExamples

/-!
# Selecting points from countable partitions

## P-points and Ramsey ultrafilters

A nonprincipal ultrafilter on $\omega$ can respond to a
countable partition in different ways. If one piece belongs
to the ultrafilter, that piece is already a large homogeneous
choice. The interesting case is when every piece is small.

A **p-point** has a large set meeting each piece of such a
partition in only finitely many points. A **Ramsey ultrafilter**
has a large set meeting each piece in exactly one point. Here
the partition consists of countably infinitely many nonempty
parts, as in the source. The latter property immediately implies
the former, because a singleton is finite.

The definitions below also make sense on another carrier, which
is useful when an ultrafilter is transported to a countable
linear order. Nonprincipality is part of each definition. It
is not replaced by a tacit assumption that every large set is
infinite; that equivalence is established separately.

### Finite partitions behave differently

An ultrafilter chooses a member of every finite partition.
Indeed, if a finite union belongs to an ultrafilter, at least
one summand does. This follows by repeating the binary-union
property from Exercise 7.3. Thus a partition all of whose
pieces are outside the ultrafilter cannot be finite.

<details class="proof" markdown="1">
<summary>Proof of finite-union primeness and the Ramsey implication</summary>

Induct on a finite family of carrier subsets. The empty union
does not belong to a proper ultrafilter. Adjoining one subset
turns the union into a binary union. Exercise 7.3 says that
either the previous union or the new subset belongs to the
ultrafilter; apply induction in the first case.

For a Ramsey ultrafilter, use the set provided by its partition
selection property. Each intersection with a partition piece
is a singleton, hence finite, giving exactly the p-point condition.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, p-points, p.76, and Exercise 7.8, p.86.
**Definition:** A p-point is a nonprincipal ultrafilter with a large set meeting each small part of any countably infinite partition only finitely.
**Rationale:** It partially concentrates a countable list of smallness conditions into one large set.
**Formalization:** The partition is an actual family of nonempty disjoint subsets; its countable cardinality is internal. -/
structure IsPPointOn (D S : V) : Prop extends IsUltrafilterOn D S where
  nonprincipal : ¬ IsPrincipalFilterOn D S
  partition_finite : ∀ P, IsPartition P S → CountableSet P →
    (∀ A, A ∈ˢ P → ¬ A ∈ˢ D) →
    ∃ X, X ∈ˢ D ∧ ∀ A, A ∈ˢ P → FiniteSet (inter X A)

/-- **Source:** Jech, Chapter 7, Ramsey ultrafilters, p.76.
**Definition:** A Ramsey ultrafilter is nonprincipal and has a large exact transversal for every countably infinite partition into small parts.
**Rationale:** It strengthens finite intersections with the parts to one-point intersections.
**Formalization:** Exact singleton equalities retain the source's one-point, rather than at-most-one-point, requirement. -/
structure IsRamseyUltrafilterOn (D S : V) : Prop extends IsUltrafilterOn D S where
  nonprincipal : ¬ IsPrincipalFilterOn D S
  partition_singleton : ∀ P, IsPartition P S → CountableSet P →
    (∀ A, A ∈ˢ P → ¬ A ∈ˢ D) →
    ∃ X, X ∈ˢ D ∧ ∀ A, A ∈ˢ P → ∃ a, inter X A = sing a

/-- **Source:** Jech, Chapter 7, every Ramsey ultrafilter is a p-point, p.76.
**Statement:** Exact partition transversals give the p-point finite-intersection property.
**Proof:** Each singleton intersection is finite.
**Formalization:** The same chosen large set witnesses both properties; no Choice is added. -/
theorem IsRamseyUltrafilterOn.toIsPPointOn {D S : V} (hD : IsRamseyUltrafilterOn D S) :
    IsPPointOn D S := by
  refine ⟨hD.toIsUltrafilterOn, hD.nonprincipal, ?_⟩
  intro P hP hc hn
  obtain ⟨X, hX, hs⟩ := hD.partition_singleton P hP hc hn
  refine ⟨X, hX, ?_⟩
  intro A hA
  obtain ⟨a, he⟩ := hs A hA
  exact he.symm ▸ finiteSet_singleton a

private theorem union_adjoin (H A : V) :
    sUnion (binUnion H (sing A)) = binUnion (sUnion H) A := by
  apply ext
  intro x
  constructor
  · intro h
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp h
    rcases mem_binUnion.mp hB with hb | hb
    · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨B, hb, hxB⟩))
    · exact mem_binUnion.mpr (Or.inr ((mem_sing.mp hb) ▸ hxB))
  · intro h
    rcases mem_binUnion.mp h with h | h
    · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp h
      exact mem_sUnion.mpr ⟨B, mem_binUnion.mpr (Or.inl hB), hxB⟩
    · exact mem_sUnion.mpr ⟨A, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), h⟩

/-- **Source:** Jech, Chapter 7, finite-partition consequence of Exercise 7.3, pp.76,86.
**Statement:** If a finite family of carrier subsets has large union, one family member is large.
**Proof:** Induct on the finite family and use binary-union primeness.
**Formalization:** The conclusion includes an actual member of the family; empty families are excluded by properness. -/
theorem IsUltrafilterOn.finite_union_mem {D S H : V} (hD : IsUltrafilterOn D S)
    (hfin : FiniteSet H) (hH : H ⊆ˢ power S) (hu : sUnion H ∈ˢ D) :
    ∃ A, A ∈ˢ H ∧ A ∈ˢ D := by
  apply finiteSet_induction
    (fun H => H ⊆ˢ power S → sUnion H ∈ˢ D → ∃ A, A ∈ˢ H ∧ A ∈ˢ D) ?_ ?_ hfin hH hu
  · intro _ h
    have he : sUnion (empty : V) = empty := by
      apply eq_empty
      intro x hx
      obtain ⟨A, hA, _⟩ := mem_sUnion.mp hx
      exact not_mem_empty A hA
    exact (hD.empty_not_mem (he ▸ h)).elim
  · intro K A _ ih hsub hmem
    have hK : K ⊆ˢ power S := fun B hB => hsub B (mem_binUnion.mpr (Or.inl hB))
    have hAS := mem_power.mp (hsub A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))
    have huS : sUnion K ⊆ˢ S := by
      intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      exact mem_power.mp (hK B hB) x hxB
    rw [union_adjoin] at hmem
    rcases (exercise_7_3 hD huS hAS).mp hmem with hk | ha
    · obtain ⟨B, hB, hBD⟩ := ih hK hk
      exact ⟨B, mem_binUnion.mpr (Or.inl hB), hBD⟩
    · exact ⟨A, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), ha⟩

/-- **Source:** Jech, Chapter 7, finite versus countable partitions in the p-point definition, p.76.
**Statement:** A partition into sets outside an ultrafilter cannot be finite.
**Proof:** Its union is the whole carrier, and finite-union primeness would select a large piece.
**Formalization:** No nonprincipality or countability assumption is needed for this obstruction. -/
theorem IsUltrafilterOn.small_partition_infinite {D S P : V}
    (hD : IsUltrafilterOn D S) (hP : IsPartition P S)
    (hn : ∀ A, A ∈ˢ P → ¬ A ∈ˢ D) : InfiniteSet P := by
  intro hf
  have hPS : P ⊆ˢ power S := by
    intro A hA
    apply mem_power.mpr
    intro x hx
    exact hP.2.2 ▸ mem_sUnion.mpr ⟨A, hA, hx⟩
  obtain ⟨A, hA, hAD⟩ := hD.finite_union_mem hf hPS (hP.2.2.symm ▸ hD.whole_mem)
  exact hn A hA hAD

end Jech.Chapter07
