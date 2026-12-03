import Jech.Chapter09.FiniteSubsets

/-!
# The last point of a finite ordinal configuration

The induction on arity will replace an $(n+1)$-element configuration
by its first $n$ points and its last point. For a finite subset of an
ordinal, the inherited order has exactly its natural-number size.
Its canonical increasing enumeration therefore supplies the last
point without any choice of an unordered listing.

The largest point also has a direct set-theoretic description: it is
the union of the configuration. Every other member is a smaller
ordinal and hence a subset of the largest one; conversely, the
largest member contributes all of its elements to that union.
This observation will let profile colors refer to the largest point
by an actual set operation.

<details class="proof" markdown="1">
<summary>Removing and recovering the last point</summary>

Let the configuration have size $n+1$. Evaluate its increasing
enumeration at $n$. Every other value occurs at an index below $n$,
so it is smaller than this final value. Removing the final member
leaves a set of size $n$ by the already proved finite-removal theorem.
Adjoining that same member recovers the original configuration.

For a positive natural size, write it as a successor and apply the
same argument. The union calculation then identifies the largest
member with the union of the whole finite configuration.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, increasing finite configurations and the finite-arity strengthening after Lemma 9.26, pp.107,121.
**Statement:** A successor-sized finite subset of an ordinal has a largest point, and removing it leaves exactly the predecessor size.
**Proof:** Evaluate its canonical increasing enumeration at the final index; inverse evaluation places every other member at a smaller index, and finite removal computes the remaining size.
**Formalization:** The enumeration and the remaining difference set are internal; no Choice is used. -/
theorem successor_subset_maximum {A n X : V} (hA : IsOrdinal A)
    (hn : n ∈ˢ (omega : V)) (hX : X ∈ˢ subsetsOfSize A (vsucc n)) :
    ∃ a, a ∈ˢ X ∧ HasSize (diff X (sing a)) n ∧
      ∀ x, x ∈ˢ X → x = a ∨ x ∈ˢ a := by
  have he := increasingEnumeration_isomorphism hA (vsucc_mem_omega hn) hX
  let e := increasingEnumeration X
  let a := value e n
  have ha : a ∈ˢ X := function_value_mem he.1.1 (self_mem_vsucc n)
  refine ⟨a, ha, hasSize_diff_singleton hn (mem_subsetsOfSize.mp hX).2 ha, ?_⟩
  intro x hx
  have hi := function_value_mem he.inverse.1.1 hx
  have hv := bijection_value_inverse he.1 hx
  rcases mem_vsucc.mp hi with hi | hi
  · right
    have hlt := (he.2 _ (mem_vsucc.mpr (Or.inl hi)) n (self_mem_vsucc n)).mp hi
    exact hv ▸ hlt
  · left
    rw [hi] at hv
    exact hv.symm

/-- **Source:** Jech, Chapter 9, the last-point decomposition used in the finite-arity strengthening after Lemma 9.26.
**Statement:** Every positive finite configuration of ordinals has a largest member.
**Proof:** A nonzero natural size is a successor; apply the exact successor-configuration result.
**Formalization:** Positivity is explicit, since an empty configuration has no largest point. -/
theorem finite_configuration_maximum {A n X : V} (hA : IsOrdinal A)
    (hn : n ∈ˢ (omega : V)) (hne : n ≠ empty)
    (hX : X ∈ˢ subsetsOfSize A n) :
    ∃ a, a ∈ˢ X ∧ ∀ x, x ∈ˢ X → x = a ∨ x ∈ˢ a := by
  obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hne
  obtain ⟨a, ha, _, hmax⟩ := successor_subset_maximum hA hm hX
  exact ⟨a, ha, hmax⟩

/-- **Source:** Jech, Chapter 9, canonical finite-configuration bounds in the finite-arity strengthening after Lemma 9.26.
**Statement:** The union of a positive finite ordinal configuration is its largest member, and the configuration lies at or below that member.
**Proof:** Its largest member contains all smaller members and is itself included in the union family; compute the union by the two inclusions.
**Formalization:** This identifies the canonical bound by the original internal Union operation rather than an external selection. -/
theorem finite_configuration_union_maximum {A n X : V} (hA : IsOrdinal A)
    (hn : n ∈ˢ (omega : V)) (hne : n ≠ empty)
    (hX : X ∈ˢ subsetsOfSize A n) :
    sUnion X ∈ˢ X ∧ X ⊆ˢ vsucc (sUnion X) := by
  obtain ⟨a, ha, hmax⟩ := finite_configuration_maximum hA hn hne hX
  have haO := hA.mem ((mem_subsetsOfSize.mp hX).1 a ha)
  have he : sUnion X = a := by
    apply Subset.antisymm
    · apply union_subset_iff.mpr
      intro x hx
      rcases hmax x hx with rfl | hx
      · exact Subset.refl _
      · exact haO.subset_of_mem hx
    · intro x hx
      exact mem_sUnion.mpr ⟨a, ha, hx⟩
  rw [he]
  exact ⟨ha, fun x hx => (hmax x hx).elim
    (fun h => mem_vsucc.mpr (Or.inr h))
    (fun h => mem_vsucc.mpr (Or.inl h))⟩

/-- **Source:** Jech, Chapter 9, recovery from the last-point decomposition in the finite-arity argument after Lemma 9.26.
**Statement:** Removing a member and then adjoining that same member recovers the original set.
**Proof:** Membership in the difference or the singleton gives the two directions by a case split on equality with the removed member.
**Formalization:** This is an equality of the actual internal sets used as coloring arguments. -/
theorem finiteConfiguration_remove_adjoin {X a : V} (ha : a ∈ˢ X) :
    binUnion (diff X (sing a)) (sing a) = X := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact (mem_diff.mp hx).1
    · exact (mem_sing.mp hx).symm ▸ ha
  · intro hx
    by_cases he : x = a
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
    · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, fun h => he (mem_sing.mp h)⟩))

end Jech.Chapter09
