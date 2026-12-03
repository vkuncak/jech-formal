import Jech.Chapter07.AlmostTowers

/-!
# The filter carried by an almost decreasing sequence

## Keeping the finite errors in the definition

An almost decreasing sequence of infinite natural subsets gives a proper
filter once we include all sets that almost contain one of its stages.
For a nonempty ordinal sequence $(X_\alpha)_{\alpha<\delta}$, put
$$\mathcal F=\{A\subseteq\omega:
  X_\alpha\setminus A\text{ is finite for some }\alpha<\delta\}.$$
Every stage belongs to this filter, as does every cofinite subset of
$\omega$. Thus an ultrafilter extending it will be nonprincipal and will
retain every constant-or-injective requirement achieved by a stage.

The finite-error closure is essential to this formulation. The recursion
only guarantees almost containment at limit stages. Accordingly we make
the closure under finite deletions explicit in the final family; literal
upward closure alone does not follow to be a filter from the almost
decreasing invariant. This supplies the missing detail in the final
family displayed in the source proof of Theorem 7.8.

<details class="proof" markdown="1">
<summary>Why the family is a proper filter</summary>

The whole carrier almost contains every stage. The empty set cannot almost
contain an infinite stage, so the family is proper. Upward closure follows
by shrinking the exceptional difference.

For intersections, take stages witnessing membership of $A$ and $B$.
Ordinal comparison gives a later one of these two stages. It is almost
contained in both witnesses, hence almost contained in $A\cap B$.
Only a finite union of exceptional sets is lost. Finally, the difference
between any stage and a cofinite set is finite, so all cofinite sets
belong to the family. No additional Choice principle is used here.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, final filter construction in Theorem 7.8, p.77.
**Definition:** The tower filter consists of natural subsets almost containing a stage.
**Rationale:** Finite-error closure matches the actual limit-stage invariant.
**Formalization:** This is an internal separated subset of the power set of omega. -/
noncomputable def almostTowerFilter (T a : V) : V :=
  sep (power omega) (fun X => ∃ i, i ∈ˢ a ∧ AlmostSubset (value T i) X)

/-- **Source:** Jech, Chapter 7, membership in the final family of Theorem 7.8, p.77.
**Statement:** Membership gives the carrier bound and an almost-contained stage.
**Proof:** Unpack Separation and the power-set predicate.
**Formalization:** The finite difference is the existing internal finiteness predicate. -/
theorem mem_almostTowerFilter {T a X : V} :
    X ∈ˢ almostTowerFilter T a ↔
      X ⊆ˢ omega ∧ ∃ i, i ∈ˢ a ∧ AlmostSubset (value T i) X := by
  constructor
  · intro h
    have hh := mem_sep.mp h
    exact ⟨mem_power.mp hh.1,hh.2⟩
  · intro h
    exact mem_sep.mpr ⟨mem_power.mpr h.1,h.2⟩

/-- **Source:** Jech, Chapter 7, retention of stage requirements in Theorem 7.8, p.77.
**Statement:** Every stage belongs to the tower filter.
**Proof:** Use its own index and the empty exceptional difference.
**Formalization:** The sequence's function-space bound supplies the natural-subset condition. -/
theorem IsAlmostDecreasingSequence.stage_mem_filter {T a i : V}
    (hT : IsAlmostDecreasingSequence T a) (hi : i ∈ˢ a) :
    value T i ∈ˢ almostTowerFilter T a :=
  mem_almostTowerFilter.mpr ⟨mem_power.mp (function_value_mem hT.isFunctionFrom hi),
    i,hi,almostSubset_of_subset (Subset.refl _)⟩

/-- **Source:** Jech, Chapter 7, properness and finite intersections in Theorem 7.8, p.77.
**Statement:** A nonempty almost decreasing ordinal sequence of infinite sets generates a proper filter.
**Proof:** Compare the two witnessing indices, use almost-containment transitivity, and combine finite exceptions.
**Formalization:** Almost containment, rather than only literal containment, is included in the displayed final family. -/
theorem IsAlmostDecreasingSequence.isFilter {T a : V}
    (hT : IsAlmostDecreasingSequence T a) (ha : IsOrdinal a)
    (hne : ∃ i, i ∈ˢ a) : IsFilterOn (almostTowerFilter T a) omega := by
  have hcommon : ∀ i j, i ∈ˢ a → j ∈ˢ a →
      ∃ k, k ∈ˢ a ∧ AlmostSubset (value T k) (value T i) ∧
        AlmostSubset (value T k) (value T j) := by
    intro i j hi hj
    rcases (ha.mem hi).trichotomy (ha.mem hj) with hij | he | hji
    · exact ⟨j,hj,hT.decreasing i j hi hj hij,almostSubset_of_subset (Subset.refl _)⟩
    · subst j
      exact ⟨i,hi,almostSubset_of_subset (Subset.refl _),almostSubset_of_subset (Subset.refl _)⟩
    · exact ⟨i,hi,almostSubset_of_subset (Subset.refl _),hT.decreasing j i hj hi hji⟩
  refine ⟨sep_subset,?_,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hne
    exact mem_almostTowerFilter.mpr ⟨Subset.refl _,i,hi,
      almostSubset_of_subset (mem_power.mp (function_value_mem hT.isFunctionFrom hi))⟩
  · intro h
    obtain ⟨_,i,hi,hbelow⟩ := mem_almostTowerFilter.mp h
    exact hbelow.infinite (hT.infinite i hi) empty_finiteSet
  · intro A B hA hB
    obtain ⟨hAS,i,hi,hAi⟩ := mem_almostTowerFilter.mp hA
    obtain ⟨_hBS,j,hj,hBj⟩ := mem_almostTowerFilter.mp hB
    obtain ⟨k,hk,hki,hkj⟩ := hcommon i j hi hj
    exact mem_almostTowerFilter.mpr ⟨fun x hx => hAS x (mem_inter.mp hx).1,
      k,hk,(hki.trans hAi).inter (hkj.trans hBj)⟩
  · intro A B hA hBS hAB
    obtain ⟨_,i,hi,hAi⟩ := mem_almostTowerFilter.mp hA
    exact mem_almostTowerFilter.mpr ⟨hBS,i,hi,hAi.trans (almostSubset_of_subset hAB)⟩

/-- **Source:** Jech, Chapter 7, nonprincipality in Theorem 7.8, p.77.
**Statement:** The tower filter contains every cofinite natural subset.
**Proof:** A stage's exceptional set is contained in the finite complement.
**Formalization:** This gives the existing Frechet-filter inclusion criterion for every later ultrafilter extension. -/
theorem IsAlmostDecreasingSequence.frechet_subset {T a : V}
    (hT : IsAlmostDecreasingSequence T a) (hne : ∃ i, i ∈ˢ a) :
    frechetFilter omega ⊆ˢ almostTowerFilter T a := by
  obtain ⟨i,hi⟩ := hne
  intro X hX
  obtain ⟨hXS,hfin⟩ := mem_frechetFilter.mp hX
  refine mem_almostTowerFilter.mpr ⟨hXS,i,hi,finiteSet_subset hfin ?_⟩
  intro x hx
  have hd := mem_diff.mp hx
  exact mem_diff.mpr ⟨mem_power.mp (function_value_mem hT.isFunctionFrom hi) x hd.1,hd.2⟩

end Jech.Chapter07
