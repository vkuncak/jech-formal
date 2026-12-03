import Jech.Chapter08.SmallSubsetDirectedUnions
import Jech.Chapter05.EarlyChoiceConsequences
import Jech.Chapter03.Dedekind
import Jech.Chapter02.WellFounded

/-!
# Finite supports in increasing families

A finite subset of the union of an increasing nonempty chain is
already included in one stage. Each of its finitely many elements
appears at a stage; repeatedly taking the later of two stages
collects all of them. No cofinality condition on the length is
needed for this finite-support observation.

Two other finite facts organize the closure constructions. Proper
inclusion is well-founded among the finite subsets of a fixed set:
a proper subset has strictly smaller finite cardinality. Also,
if a set has size below an uncountable regular cardinal, so does
its family of finite subsets. For an infinite set the two sizes
are equal, while for a finite set the power set is still finite.

These are statements about the existing internal finite-subset
carrier. The recursion to follow will therefore have an actual
set as its domain and actual predecessor graphs as its histories.

<details class="proof" markdown="1">
<summary>Why proper finite inclusion permits recursion</summary>

For a nonempty family of finite sets, form the set of their
finite cardinalities and choose its least member. Any set in the
family with this size has no proper subset in the family, since
a finite set is never equinumerous with a proper subset. This is
exactly the minimal-element definition of well-foundedness proved
in Chapter 2, which supplies its set-coded recursion theorem.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, finite-size induction in Lemma 8.26, p.102.
**Statement:** A proper subset of a finite set has smaller cardinality.
**Proof:** Inclusion gives the weak bound, and equality would contradict the proved Dedekind finiteness of a finite set.
**Formalization:** Uses the canonical cardinal representatives and actual internal bijections. -/
theorem finite_properSubset_cardinality_lt (hAC : AxiomOfChoice V) {e d : V}
    (hd : FiniteSet d) (hed : ProperSubset e d) : cardinality hAC e ∈ˢ cardinality hAC d := by
  apply (cardinality_lt_iff hAC).mpr
  exact ⟨cardinalLE_of_subset hed.1,
    fun he => hed.2 (finiteSet_dedekindFinite hd e hed.1 he.symm)⟩

/-- **Source:** Jech, Chapter 8, recursion on finite subsets in Lemma 8.26, p.102.
**Statement:** Proper inclusion is well-founded on the finite subsets of any set.
**Proof:** A nonempty family has a member of least finite cardinality; proper predecessors would have smaller cardinality.
**Formalization:** Proves internal subset minimality and hence permits the existing set-coded well-founded recursion. -/
theorem finiteSubsets_properSubset_wellFounded (hAC : AxiomOfChoice V) (A : V) :
    IsWellFoundedOn ProperSubset (finiteSubsets A) := by
  intro X hX hne
  let K := image (cardinality hAC) X
  have hK : K ⊆ˢ (omega : V) := by
    intro n hn
    obtain ⟨e, he, rfl⟩ := mem_image.mp hn
    exact (finiteSet_iff_cardinality_mem_omega hAC).mp (mem_finiteSubsets.mp (hX e he)).2
  have hKn : ∃ n, n ∈ˢ K := by
    obtain ⟨e, he⟩ := hne
    exact ⟨_, mem_image.mpr ⟨e, he, rfl⟩⟩
  obtain ⟨n, hn, hnleast⟩ := ordinal_omega.2.least K hK hKn
  obtain ⟨e, he, hen⟩ := mem_image.mp hn
  refine ⟨e, he, ?_⟩
  intro d hd hde
  have hlt := finite_properSubset_cardinality_lt hAC
    (mem_finiteSubsets.mp (hX e he)).2 hde
  have hdK : cardinality hAC d ∈ˢ K := mem_image.mpr ⟨d, hd, rfl⟩
  rcases hnleast _ hdK with heq | hlt'
  · rw [← hen, heq] at hlt
    exact (ordinal_natural (hK n hn)).not_mem_self hlt
  · rw [hen] at hlt'
    exact (cardinality_isCardinal hAC e).ordinal.not_mem_self
      ((cardinality_isCardinal hAC e).ordinal.transitive _ _ hlt hlt')

/-- **Source:** Jech, Chapter 8, size of finite supports in Lemma 8.26, p.102.
**Statement:** The family of finite subsets of a small set has size below an uncountable regular cardinal.
**Proof:** If the set is finite its finite-subset family is contained in its finite power set; otherwise Chapter 5 identifies its cardinality with that of its finite subsets.
**Formalization:** The smallness conclusion uses the same canonical cardinal comparison as P_kappa(A). -/
theorem smallSubsets_finiteSubsets_small (hAC : AxiomOfChoice V) {k A x : V}
    (hk : IsRegularCardinal k) (hx : x ∈ˢ smallCardinalSubsets hAC A k) :
    CardinalLT (finiteSubsets x) k := by
  classical
  by_cases hfin : FiniteSet x
  · exact smallSubsets_finite_family_small hAC hk
      (finiteSet_subset (finiteSet_power hfin) sep_subset)
  · have he := exercise_5_2 hAC hfin
    have hcx := (mem_smallCardinalSubsets hAC).mp hx
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_congr hAC he, cardinality_of_cardinal hAC hk.1]
    exact hcx.2

/-- **Source:** Jech, Chapter 8, closedness of finite-support closure families, p.102.
**Statement:** Every finite subset of an increasing nonempty ordinal-chain union is included in one stage.
**Proof:** Induct by adjoining one point, find a stage containing that point, and replace the previous stage by the later of the two stages.
**Formalization:** The chain is an actual graph, and the conclusion supplies an internal index in its exact domain. -/
theorem finite_subset_inclusionChain_stage {a f e P : V}
    (ha : IsOrdinal a) (han : a ≠ empty) (hf : IsFunctionFrom f a P)
    (hinc : IsInclusionIncreasing f a) (he : FiniteSet e) (hes : e ⊆ˢ sequenceSup f) :
    ∃ i, i ∈ˢ a ∧ e ⊆ˢ value f i := by
  have hall : ∀ d, FiniteSet d → d ⊆ˢ sequenceSup f → ∃ i, i ∈ˢ a ∧ d ⊆ˢ value f i := by
    intro d hd
    apply finiteSet_induction
      (fun d => d ⊆ˢ sequenceSup f → ∃ i, i ∈ˢ a ∧ d ⊆ˢ value f i) ?_ ?_ hd
    · intro _
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr han
      exact ⟨i, hi, empty_subset _⟩
    · intro d x _ ih hdx
      obtain ⟨i, hi, hdi⟩ := ih (fun z hz => hdx z (mem_binUnion.mpr (Or.inl hz)))
      have hx := hdx x (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
      obtain ⟨j, hj, hxj⟩ := (mem_sequenceSup hf.1).mp hx
      have hja : j ∈ˢ a := hf.2.1 ▸ hj
      rcases (ha.mem hi).subset_total (ha.mem hja) with hij | hji
      · refine ⟨j, hja, ?_⟩
        intro z hz
        rcases mem_binUnion.mp hz with hzd | hzx
        · exact hinc.mono_le ha hi hja hij z (hdi z hzd)
        · exact (mem_sing.mp hzx) ▸ hxj
      · refine ⟨i, hi, ?_⟩
        intro z hz
        rcases mem_binUnion.mp hz with hzd | hzx
        · exact hdi z hzd
        · exact (mem_sing.mp hzx) ▸ (hinc.mono_le ha hja hi hji x hxj)
  exact hall e he hes

/-- **Source:** Jech, Chapter 8, finite supports as small points, p.102.
**Statement:** Every finite subset of A belongs to P_kappa(A) for an infinite regular kappa.
**Proof:** Its finite cardinality is below kappa, and its carrier inclusion is part of finite-subset membership.
**Formalization:** Bridges the actual finite-subset and small-subset carriers. -/
theorem finiteSubset_mem_smallSubsets (hAC : AxiomOfChoice V) {k A e : V}
    (hk : IsRegularCardinal k) (he : e ∈ˢ finiteSubsets A) :
    e ∈ˢ smallCardinalSubsets hAC A k := by
  refine (mem_smallCardinalSubsets hAC).mpr ⟨(mem_finiteSubsets.mp he).1, ?_⟩
  have h := (cardinality_lt_iff hAC).mpr
    (smallSubsets_finite_family_small hAC hk (mem_finiteSubsets.mp he).2)
  rwa [cardinality_of_cardinal hAC hk.1] at h

end Jech.Chapter08
