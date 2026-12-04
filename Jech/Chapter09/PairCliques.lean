import Jech.Chapter09.PartitionRelations
import Jech.Chapter05.Zorn

/-!
# Extending monochromatic sets of pairs

## Maximal homogeneous sets below a specified point

A set whose every pair has a specified color is often called a
**clique in that color**. The description is convenient even when
the set is empty or a singleton: the pair condition is then vacuous.

Exercise 9.3 considers, for each limit ordinal $\alpha<\omega_1$,
a maximal set $K_\alpha\subseteq\alpha$ such that all pairs in
$K_\alpha\cup\{\alpha\}$ have color one. Maximality is within
the given ordinal, and the top point is required to stay in the
monochromatic set. It does not claim that this set has largest
possible cardinality.

<details class="proof" markdown="1">
<summary>Existence by bounded Zorn</summary>

Start with the singleton containing the top point. Among subsets of
the permitted carrier, consider the actual family of monochromatic
extensions of this singleton, ordered by proper inclusion. It is
nonempty. The union of a chain is still monochromatic: two points
lie together in the larger of two comparable chain members. The
union still contains the prescribed starting set.

The already proved Zorn theorem therefore gives a maximal internal
extension. Removing the top point yields the desired predecessor
set. Conversely, adding a new compatible predecessor would enlarge
the maximal extension, so such a predecessor was already present.
All families used by Zorn are separated subsets of a power set.
The Choice parameter is explicit throughout.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, pair homogeneity in Theorem 9.7 and Exercise 9.3, pp.112,121.
**Statement:** Pair monochromaticity is exactly the stated color equation on every two distinct carrier points.
**Proof:** Display a two-element set as its unordered pair, and conversely classify each two-element subset.
**Formalization:** This gives the exact bridge between actual pair-subset colorings and pointwise graph equations. -/
theorem monochromatic_pairs_iff {f H i : V} :
    IsMonochromaticOn f H (vsucc (vsucc empty)) i ↔
      ∀ x, x ∈ˢ H → ∀ y, y ∈ˢ H → x ≠ y → value f (upair x y) = i := by
  constructor
  · intro h x hx y hy hne
    exact h _ (mem_subsetsOfSize_two.mpr ⟨x, hx, y, hy, hne, rfl⟩)
  · intro h X hX
    obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_subsetsOfSize_two.mp hX
    exact h x hx y hy hne

/-- **Source:** Jech, Chapter 9, initial homogeneous sets in Exercise 9.3.
**Statement:** A singleton is pair-monochromatic in any prescribed color.
**Proof:** It has no pair of distinct members.
**Formalization:** This supplies the nonempty starting object in the bounded maximality argument. -/
theorem monochromatic_pairs_singleton (f a i : V) :
    IsMonochromaticOn f (sing a) (vsucc (vsucc empty)) i := by
  apply monochromatic_pairs_iff.mpr
  intro x hx y hy hne
  exact (hne ((mem_sing.mp hx).trans (mem_sing.mp hy).symm)).elim

/-- **Source:** Jech, Chapter 9, adjoining a compatible point in Exercise 9.3.
**Statement:** Adjoining one point preserves pair monochromaticity if every new distinct pair has the prescribed color.
**Proof:** A pair in the union either was already in the old set or contains the new point; use symmetry of unordered pairs in the reversed case.
**Formalization:** Repeated occurrences of the adjoined point are excluded by pair distinctness. -/
theorem monochromatic_pairs_adjoin {f C a i : V}
    (hC : IsMonochromaticOn f C (vsucc (vsucc empty)) i)
    (ha : ∀ x, x ∈ˢ C → x ≠ a → value f (upair x a) = i) :
    IsMonochromaticOn f (binUnion C (sing a)) (vsucc (vsucc empty)) i := by
  apply monochromatic_pairs_iff.mpr
  intro x hx y hy hne
  rcases mem_binUnion.mp hx with hx | hx <;> rcases mem_binUnion.mp hy with hy | hy
  · exact monochromatic_pairs_iff.mp hC x hx y hy hne
  · have hey := mem_sing.mp hy
    exact hey ▸ ha x hx (hey ▸ hne)
  · have hex := mem_sing.mp hx
    rw [hex, upair_comm]
    exact ha y hy (fun h => hne (hex.trans h.symm))
  · exact (hne ((mem_sing.mp hx).trans (mem_sing.mp hy).symm)).elim

/-- **Source:** Jech, Chapter 9, maximal pair-homogeneous sets in Exercise 9.3.
**Statement:** The union of an inclusion-chain of sets monochromatic in one pair color remains monochromatic in that color.
**Proof:** Any two points occur together in the larger of two comparable members of the chain.
**Formalization:** The chain is an actual set family; its empty case is valid as well. -/
theorem monochromatic_pairs_union {f F i : V}
    (hF : ∀ C, C ∈ˢ F → IsMonochromaticOn f C (vsucc (vsucc empty)) i)
    (hcomp : ∀ C, C ∈ˢ F → ∀ D, D ∈ˢ F → C ⊆ˢ D ∨ D ⊆ˢ C) :
    IsMonochromaticOn f (sUnion F) (vsucc (vsucc empty)) i := by
  apply monochromatic_pairs_iff.mpr
  intro x hx y hy hne
  obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
  obtain ⟨D, hD, hyD⟩ := mem_sUnion.mp hy
  rcases hcomp C hC D hD with hCD | hDC
  · exact monochromatic_pairs_iff.mp (hF D hD) x (hCD x hxC) y hyD hne
  · exact monochromatic_pairs_iff.mp (hF C hC) x hxC y (hDC y hyD) hne

/-- **Source:** Jech, Chapter 9, maximality construction in Exercise 9.3, p.121.
**Statement:** Under explicit Choice, every prescribed pair-monochromatic subset extends to an actual maximal such subset of a fixed carrier.
**Proof:** Apply bounded Zorn to the separated family of monochromatic extensions; chain unions supply upper bounds.
**Formalization:** The maximality quantifies over internal subsets, and the entire Zorn carrier lies in the power set.
**Axiom note:** AC is passed explicitly to the previously verified Zorn theorem. -/
theorem maximal_monochromatic_pairs (hAC : AxiomOfChoice V) {A C f i : V}
    (hCA : C ⊆ˢ A) (hC : IsMonochromaticOn f C (vsucc (vsucc empty)) i) :
    ∃ B, B ⊆ˢ A ∧ C ⊆ˢ B ∧ IsMonochromaticOn f B (vsucc (vsucc empty)) i ∧
      ∀ D, D ⊆ˢ A → IsMonochromaticOn f D (vsucc (vsucc empty)) i → B ⊆ˢ D → D = B := by
  classical
  let F := sep (power A) (fun B => C ⊆ˢ B ∧ IsMonochromaticOn f B (vsucc (vsucc empty)) i)
  let q : V → V → Prop := fun B D => B ⊆ˢ D ∧ B ≠ D
  have hq : IsStrictOrderOn q F := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro B D E _ _ _ hBD hDE
    refine ⟨Subset.trans hBD.1 hDE.1, ?_⟩
    intro he
    exact hBD.2 (Subset.antisymm hBD.1 (he.symm ▸ hDE.1))
  have hne : ∃ B, B ∈ˢ F :=
    ⟨C, mem_sep.mpr ⟨mem_power.mpr hCA, Subset.refl C, hC⟩⟩
  have hub : HasChainUpperBounds q F := by
    intro K hK
    have hsub : ∀ B, B ∈ˢ K → B ⊆ˢ A :=
      fun B hB => mem_power.mp (mem_sep.mp (hK.1 B hB)).1
    have hmono : ∀ B, B ∈ˢ K → IsMonochromaticOn f B (vsucc (vsucc empty)) i :=
      fun B hB => (mem_sep.mp (hK.1 B hB)).2.2
    have hcomp : ∀ B, B ∈ˢ K → ∀ D, D ∈ˢ K → B ⊆ˢ D ∨ D ⊆ˢ B := by
      intro B hB D hD
      rcases hK.2.2.trichotomy hB hD with h | h | h
      · exact Or.inl h.1
      · exact Or.inl (h ▸ Subset.refl B)
      · exact Or.inr h.1
    have hCU : C ⊆ˢ sUnion K := by
      obtain ⟨B, hB⟩ := hK.2.1
      exact Subset.trans (mem_sep.mp (hK.1 B hB)).2.1 (subset_union_of_mem hB)
    refine ⟨sUnion K, mem_sep.mpr ⟨mem_power.mpr (union_subset_iff.mpr hsub),
      hCU, monochromatic_pairs_union hmono hcomp⟩, ?_⟩
    intro B hB
    by_cases he : B = sUnion K
    · exact Or.inl he
    · exact Or.inr ⟨subset_union_of_mem hB, he⟩
  obtain ⟨B, hB, hmax⟩ := zorn hAC hq hne hub
  have hB' := mem_sep.mp hB
  refine ⟨B, mem_power.mp hB'.1, hB'.2.1, hB'.2.2, ?_⟩
  intro D hDA hD hBD
  apply Classical.byContradiction
  intro hneDB
  have hDF : D ∈ˢ F := mem_sep.mpr ⟨mem_power.mpr hDA,
    Subset.trans hB'.2.1 hBD, hD⟩
  exact hmax D hDF ⟨hBD, fun he => hneDB he.symm⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.3, the maximal predecessor set in the hint.
**Definition:** An apex clique is a subset below the specified point whose union with that point is pair-monochromatic.
**Rationale:** The apex compatibility is required in addition to internal pair homogeneity.
**Formalization:** Its carrier is the actual ordinal parameter; applications supply ordinalhood. -/
def IsApexClique (f a i K : V) : Prop :=
  K ⊆ˢ a ∧ IsMonochromaticOn f (binUnion K (sing a)) (vsucc (vsucc empty)) i

/-- **Source:** Jech, Chapter 9, Exercise 9.3, maximal apex clique.
**Statement:** Every prescribed apex has an actual inclusion-maximal predecessor clique in any specified pair color, assuming Choice.
**Proof:** Extend its singleton maximally inside the successor ordinal, remove the apex, and transfer maximality back to predecessor subsets.
**Formalization:** No arbitrary class-sized maximal family is used. -/
theorem maximal_apex_clique (hAC : AxiomOfChoice V) (f a i : V) (ha : IsOrdinal a) :
    ∃ K, IsApexClique f a i K ∧
      ∀ L, IsApexClique f a i L → K ⊆ˢ L → L = K := by
  obtain ⟨B, hB, haB, hmono, hmax⟩ := maximal_monochromatic_pairs hAC
    (A := vsucc a) (C := sing a)
    (fun x hx => mem_vsucc.mpr (Or.inr (mem_sing.mp hx)))
    (monochromatic_pairs_singleton f a i)
  let K := diff B (sing a)
  have hKa : K ⊆ˢ a := by
    intro x hx
    obtain ⟨hxB, hxne⟩ := mem_diff.mp hx
    rcases mem_vsucc.mp (hB x hxB) with hx | he
    · exact hx
    · exact (hxne (mem_sing.mpr he)).elim
  have he : binUnion K (sing a) = B := by
    apply ext
    intro x
    constructor
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact (mem_diff.mp hx).1
      · exact haB x hx
    · intro hx
      by_cases hxa : x ∈ˢ sing a
      · exact mem_binUnion.mpr (Or.inr hxa)
      · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, hxa⟩))
  refine ⟨K, ⟨hKa, he.symm ▸ hmono⟩, ?_⟩
  intro L hL hKL
  have hLU : binUnion L (sing a) ⊆ˢ vsucc a := by
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_vsucc.mpr (Or.inl (hL.1 x hx))
    · exact mem_vsucc.mpr (Or.inr (mem_sing.mp hx))
  have hBU : B ⊆ˢ binUnion L (sing a) := by
    rw [← he]
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_binUnion.mpr (Or.inl (hKL x hx))
    · exact mem_binUnion.mpr (Or.inr hx)
  have hEq := hmax _ hLU hL.2 hBU
  apply Subset.antisymm ?_ hKL
  intro x hx
  refine mem_diff.mpr ⟨hEq ▸ mem_binUnion.mpr (Or.inl hx), ?_⟩
  intro hxa
  have haa : a ∈ˢ a := (mem_sing.mp hxa) ▸ hL.1 x hx
  exact ha.not_mem_self haa

end Jech.Chapter09
