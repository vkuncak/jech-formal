import Jech.Chapter10.TotalMeasures
import Jech.Chapter10.CountableMeasureFamilies

/-!
# Continuity of countably additive measure

A countable union is approximated by its finite prefix unions, even if the
original sets overlap. For an increasing sequence these finite approximants
are just the sequence values, up to the initial empty set.

<details class="proof" markdown="1">
<summary>Proof by disjointification</summary>

Remove all earlier terms from each set. The finite prefix unions are unchanged,
and finite additivity identifies the measure of each prefix with the corresponding
partial sum of the disjoint pieces. Countable additivity then identifies the
measure of the full union with the supremum of these finite prefix measures.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, countable additivity and finite approximations, pp.125,133.
**Statement:** A finite prefix of a disjoint measurable sequence has measure equal to its finite partial sum.
**Proof:** Use the empty measure and add the next piece, which is disjoint from the entire preceding prefix.
**Formalization:** The prefix length and sequence are internal and the values are extended nonnegative cuts. -/
theorem measure_disjoint_prefix {m M S F : V} (hm : IsMeasureOn m M S)
    (hF : IsFunctionFrom F omega M) (hd : IsDisjointSetSequence F)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    value m (setPrefixUnion F n) = ennPartialSum (graph omega (fun i => value m (value F i))) n := by
  apply natural_induction (fun n => value m (setPrefixUnion F n) =
    ennPartialSum (graph omega (fun i => value m (value F i))) n) _ _ hn
  · rw [setPrefixUnion_zero, ennPartialSum_zero, hm.empty_eq]
  · intro i hi ih
    rw [setPrefixUnion_succ, ennPartialSum_succ _ hi, value_graph_on _ _ hi, ← ih]
    refine measure_binary_add hm (hm.sigmaAlgebra.toIsSetAlgebra.prefix_mem hF hi)
      (function_value_mem hF hi) ?_
    intro x hx hx'
    obtain ⟨j, hj, hxj⟩ := mem_setPrefixUnion.mp hx
    have hj' := (ordinal_omega (V := V)).subset_of_mem hi j hj
    have hne : j ≠ i := fun he => (ordinal_natural hi).not_mem_self (he ▸ hj)
    exact hd j hj' i hi hne x hxj hx'

/-- **Source:** Jech, Chapter 10, countable additivity and finite approximations, pp.125,133.
**Statement:** The measure of a countable union is the supremum of the measures of its finite prefix unions.
**Proof:** Disjointify the sequence and apply the finite-prefix sum formula and countable additivity.
**Formalization:** Uses the actual internal sequence and its range union; the equality also covers infinite total mass. -/
theorem measure_union_eq_sup_prefix {m M S F : V} (hm : IsMeasureOn m M S)
    (hF : IsFunctionFrom F omega M) : value m (sUnion (ran F)) =
      ennSup (image (fun n => value m (setPrefixUnion F n)) (omega : V)) := by
  have hD := hm.sigmaAlgebra.toIsSetAlgebra.disjointify_function hF
  have hsub : IsFunctionFrom F omega (power S) := ⟨hF.1, hF.2.1, fun A hA =>
    mem_power.mpr (hm.sigmaAlgebra.toIsSetAlgebra.member_subset (hF.2.2 A hA))⟩
  have ha := hm.countable_add _ hD (disjointify_disjoint F)
  rw [disjointify_union hsub] at ha
  rw [ha, ennSum]
  congr 1
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨n, hn, by
      rw [← setPrefixUnion_disjointify F hn, measure_disjoint_prefix hm hD (disjointify_disjoint F) hn]⟩
  · intro hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨n, hn, by
      rw [← setPrefixUnion_disjointify F hn, measure_disjoint_prefix hm hD (disjointify_disjoint F) hn]⟩

/-- **Source:** Jech, Chapter 10, countable approximation for full-domain measures, pp.125,133.
**Statement:** For a measure on the whole power set, the measure of a countable union is the supremum of the finite prefix measures.
**Proof:** Specialize the countable union theorem to the power-set sigma algebra.
**Formalization:** Keeps the original full-domain interface for cutoff and other measure constructions. -/
theorem total_measure_union_eq_sup_prefix {m S F : V} (hm : IsMeasureOn m (power S) S)
    (hF : IsFunctionFrom F omega (power S)) : value m (sUnion (ran F)) =
      ennSup (image (fun n => value m (setPrefixUnion F n)) (omega : V)) :=
  measure_union_eq_sup_prefix hm hF

/-- **Source:** Jech, Chapter 10, measure continuity, p.125, applied to the null-section argument of Chapter 11.
**Statement:** An upper bound on the values of an increasing measurable sequence bounds the value of its full union.
**Proof:** Each finite prefix union is contained in the value at the next index, so the bound passes to the supremum of prefix measures.
**Formalization:** The sequence lives in the specified measurable sigma algebra and the upper bound can be any extended nonnegative value. -/
theorem measure_increasing_union_le {m M S F t : V} (hm : IsMeasureOn m M S)
    (hF : IsFunctionFrom F omega M) (ht : t ∈ˢ (ennrealSet : V))
    (hmono : ∀ n, n ∈ˢ (omega : V) → ∀ i, i ∈ˢ n → value F i ⊆ˢ value F n)
    (hbound : ∀ n, n ∈ˢ (omega : V) → value m (value F n) ⊆ˢ t) :
    value m (sUnion (ran F)) ⊆ˢ t := by
  rw [measure_union_eq_sup_prefix hm hF]
  apply (ennSup_image_subset_iff _ ht).mpr
  intro n hn
  refine Subset.trans (measure_monotone hm (hm.sigmaAlgebra.toIsSetAlgebra.prefix_mem hF hn)
    (function_value_mem hF hn) ?_) (hbound n hn)
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_setPrefixUnion.mp hx
  exact hmono n hn i hi x hxi

/-- **Source:** Jech, Chapter 10, continuity of probability and the finite cutoffs of (10.15), pp.125,133.
**Statement:** Any real cut strictly below the measure of a countable union is reached by the measure of some finite prefix union.
**Proof:** If every prefix had smaller measure than the cut, that cut would bound the supremum.
**Formalization:** The threshold is an actual finite nonnegative cut and the witness is an internal finite ordinal. -/
theorem total_measure_finite_prefix_reaches {m S F b : V} (hm : IsMeasureOn m (power S) S)
    (hF : IsFunctionFrom F omega (power S)) (hb : b ∈ˢ (ennrealSet : V))
    (hbelow : ¬ value m (sUnion (ran F)) ⊆ˢ b) :
    ∃ n, n ∈ˢ (omega : V) ∧ b ⊆ˢ value m (setPrefixUnion F n) := by
  apply Classical.byContradiction
  intro hn
  apply hbelow
  rw [total_measure_union_eq_sup_prefix hm hF]
  apply (ennSup_image_subset_iff _ hb).mpr
  intro n hnω
  have hmem := function_value_mem hm.function (mem_power.mpr (setPrefixUnion_subset hF hnω))
  rcases enn_subset_total hmem hb with hle | hge
  · exact hle
  · exact (hn ⟨n, hnω, hge⟩).elim

/-- **Source:** Jech, Chapter 10, finite additivity and probability complements, p.125.
**Statement:** A subset and its relative complement have masses adding to one.
**Proof:** Apply finite additivity to their disjoint union.
**Formalization:** The complement is relative to the actual carrier. -/
theorem probability_complement_add_eq_one {m S A : V} (hm : IsProbabilityMeasureOn m (power S) S)
    (hA : A ⊆ˢ S) : realAdd (value m A) (value m (diff S A)) = realOne := by
  have hD : diff S A ⊆ˢ S := sep_subset
  have h := measure_binary_add hm.1 (mem_power.mpr hA) (mem_power.mpr hD)
    (fun x hx hy => (mem_diff.mp hy).2 hx)
  have he : binUnion A (diff S A) = S := by
    apply ext
    intro x
    rw [mem_binUnion, mem_diff]
    constructor
    · rintro (hx | hx)
      · exact hA x hx
      · exact hx.1
    · intro hx
      by_cases hxa : x ∈ˢ A
      · exact Or.inl hxa
      · exact Or.inr ⟨hx, hxa⟩
  rw [he, hm.2] at h
  exact h.symm

private theorem padded_value_cases {p W n : V} (hp : IsInjectionFrom p W omega)
    (hn : n ∈ˢ (omega : V)) : value (countableSetFamilySequence p) n = empty ∨
      value (countableSetFamilySequence p) n ∈ˢ W := by
  classical
  rw [countableSetFamilySequence, value_graph_on _ _ hn]
  by_cases h : n ∈ˢ ran p
  · rw [ite_eq_left h]
    have hb : IsBijectionFrom p W (ran p) := ⟨⟨hp.1.1, hp.1.2.1, Subset.refl _⟩, hp.2, rfl⟩
    exact Or.inr (function_value_mem (inverse_isBijectionFrom hb).1 h)
  · rw [ite_eq_right h]
    exact Or.inl rfl

private theorem binUnion_eq_right_of_sub {A B : V} (h : A ⊆ˢ B) : binUnion A B = B :=
  Subset.antisymm (fun x hx => (mem_binUnion.mp hx).elim (h x) id) (subset_binUnion_right A B)

private theorem binUnion_eq_left_of_sub {A B : V} (h : B ⊆ˢ A) : binUnion A B = A :=
  Subset.antisymm (fun x hx => (mem_binUnion.mp hx).elim id (h x)) (subset_binUnion_left A B)

/-- **Source:** Jech, Chapter 10, continuity for countable nested families, pp.125,137.
**Statement:** An upper bound on the measures of a countable inclusion-chain also bounds the measure of its union.
**Proof:** Pad a countable enumeration by empty sets. Each finite prefix union is empty or a member of the chain, so the supremum of its prefix measures has the same upper bound.
**Formalization:** The family and its enumeration are internal sets. The statement includes the empty family. -/
theorem total_measure_countable_chain_union_le {m S W t : V} (hm : IsMeasureOn m (power S) S)
    (hW : W ⊆ˢ power S) (hc : AtMostCountable W) (ht : t ∈ˢ (ennrealSet : V))
    (hchain : ∀ A, A ∈ˢ W → ∀ B, B ∈ˢ W → A ⊆ˢ B ∨ B ⊆ˢ A)
    (hbound : ∀ A, A ∈ˢ W → value m A ⊆ˢ t) : value m (sUnion W) ⊆ˢ t := by
  obtain ⟨p, hp⟩ := hc.cardinalLE
  let F := countableSetFamilySequence p
  have hF := countableSetFamilySequence_function hp hW
  have hcases : ∀ n, n ∈ˢ (omega : V) → setPrefixUnion F n = empty ∨ setPrefixUnion F n ∈ˢ W := by
    intro n hn
    apply natural_induction (fun i => setPrefixUnion F i = empty ∨ setPrefixUnion F i ∈ˢ W) _ _ hn
    · exact Or.inl (setPrefixUnion_zero F)
    · intro i hi ih
      rw [setPrefixUnion_succ]
      rcases padded_value_cases hp hi with hzero | hmem
      · rwa [hzero, binUnion_eq_left_of_sub (empty_subset _)]
      · rcases ih with he | hprev
        · rw [he, binUnion_eq_right_of_sub (empty_subset _)]
          exact Or.inr hmem
        · rcases hchain _ hprev _ hmem with h | h
          · rw [binUnion_eq_right_of_sub h]
            exact Or.inr hmem
          · rw [binUnion_eq_left_of_sub h]
            exact Or.inr hprev
  rw [← countableSetFamilySequence_union hp hW, total_measure_union_eq_sup_prefix hm hF]
  apply (ennSup_image_subset_iff _ ht).mpr
  intro n hn
  rcases hcases n hn with he | hWn
  · rw [he, hm.empty_eq]
    exact enn_nonnegative ht
  · exact hbound _ hWn

end Jech.Chapter10
