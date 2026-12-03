import Jech.Chapter08.SmallSubsetClubs

/-!
# Intersections of clubs on small-subset spaces

## Theorem 8.22: the generalized club filter is complete

**Statement.** The club filter on $P_\kappa(A)$ is
$\kappa$-complete, for regular uncountable $\kappa$ and
$|A|\geq\kappa$.

The central construction produces a point of the intersection
of any fewer than $\kappa$ clubs above a prescribed small
set. At each stage, extend the current set separately into
each club, then take the union of these extensions. The union
is still small. Repeat this operation countably often.

The final union belongs to every club. For a fixed club, its
chosen extensions lie between consecutive stages of the main
sequence. They therefore form an increasing chain with the
same union. Applying closedness to that chain puts the final
union in the chosen club. This interleaving argument accounts
for all the membership requirements simultaneously.

<details class="proof" markdown="1">
<summary>The small intersection and filter proofs</summary>

Choice supplies one actual extension graph on the set of all
pairs consisting of a small starting point and a club in the
given family. Its outputs are small sets in the indicated
clubs. The union of the outputs at a fixed point defines the
iteration step. If the club family is nonempty, the step
contains its input; an empty family has the whole space as
its intersection and is handled directly.

Regularity makes each step small, and uncountability makes the
union of the countable iteration small. The interleaved chain
for each club has exactly this union. The intersection is
closed because every chain in it is a chain in every factor.

Finally, select an included club for every member of a small
family in the club filter. The selected club family remains
small, so its club intersection lies inside the intersection
of the original filter members. This proves completeness,
including the empty-family case. Binary intersection and
nonempty club membership also establish all proper-filter
axioms.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem smallIntersection_le_lt {X Y k : V} (hXY : CardinalLE X Y) (hY : CardinalLT Y k) :
    CardinalLT X k := cardinalLT_iff.mpr ⟨hXY.trans hY.1,
      fun h => (cardinalLT_iff.mp hY).2 (h.trans hXY)⟩

/-- **Source:** Jech, Chapter 8, small families of club extensions in Theorem 8.22, p.101.
**Statement:** The image of a family of cardinality below k also has cardinality below k.
**Proof:** Its assignment graph is onto the image, and Choice provides the proved reverse cardinal comparison.
**Formalization:** Uses the actual Replacement image and the explicit Choice parameter. -/
theorem smallSubsets_image_small (hAC : AxiomOfChoice V) {H k : V} (hH : CardinalLT H k)
    (F : V → V) : CardinalLT (image F H) k :=
  smallIntersection_le_lt ((cardinality_le_iff hAC).mp (cardinality_image_le hAC H F)) hH

/-- **Source:** Jech, Chapter 8, finite intersections within Theorem 8.22, p.101.
**Statement:** Every finite family has cardinality below an infinite regular cardinal.
**Proof:** Its cardinality is a natural ordinal, which lies in the infinite cardinal.
**Formalization:** Includes empty and singleton families. -/
theorem smallSubsets_finite_family_small (hAC : AxiomOfChoice V) {H k : V}
    (hk : IsRegularCardinal k) (hH : FiniteSet H) : CardinalLT H k := by
  apply (cardinality_lt_iff hAC).mp
  rw [cardinality_of_cardinal hAC hk.1]
  exact hk.2.1 _ ((finiteSet_iff_cardinality_mem_omega hAC).mp hH)

/-- **Source:** Jech, Chapter 8, increasing iteration in Theorem 8.22, p.101.
**Statement:** Iterating a carrier-preserving assignment from a carrier point gives an actual omega-sequence into that carrier.
**Proof:** Natural induction verifies every value, then the exact sequence domain and range laws give the function statement.
**Formalization:** Uses the existing internal recursion graph for omega iteration. -/
theorem inclusionIteration_isFunction {P x : V} (H : V → V) (hx : x ∈ˢ P)
    (hH : ∀ y, y ∈ˢ P → H y ∈ˢ P) : IsFunctionFrom (omegaIteration H x) omega P := by
  have hs := omegaIteration_sequence H x
  have hv : ∀ n, n ∈ˢ (omega : V) → value (omegaIteration H x) n ∈ˢ P := by
    apply natural_induction
    · rw [omegaIteration_zero]
      exact hx
    · intro n hn ih
      rw [omegaIteration_succ H x hn]
      exact hH _ ih
  refine ⟨hs.2.1, hs.2.2, ?_⟩
  intro y hy
  obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hy
  exact hv n hn

/-- **Source:** Jech, Chapter 8, nondecreasing-chain calculation for Theorem 8.22, p.101.
**Statement:** An inclusion-increasing sequence on an ordinal also respects non-strict comparison of indices.
**Proof:** Two ordinal indices related by inclusion are equal or strictly increasing.
**Formalization:** Keeps both indices in the actual domain. -/
theorem IsInclusionIncreasing.mono_le {f a i j : V} (hf : IsInclusionIncreasing f a)
    (ha : IsOrdinal a) (hi : i ∈ˢ a) (hj : j ∈ˢ a) (hij : i ⊆ˢ j) : value f i ⊆ˢ value f j := by
  rcases ((ha.mem hi).subset_iff (ha.mem hj)).mp hij with he | hm
  · exact he ▸ Subset.refl _
  · exact hf i hi j hj hm

/-- **Source:** Jech, Chapter 8, countable chain construction in Theorem 8.22, p.101.
**Statement:** Iteration of a carrier-preserving extension assignment is increasing by inclusion.
**Proof:** Each next value contains the preceding one; natural induction gives all earlier-to-later inclusions.
**Formalization:** No ordinal-valuedness is imposed on the small subsets being iterated. -/
theorem inclusionIteration_increasing {P x : V} (H : V → V) (hx : x ∈ˢ P)
    (hH : ∀ y, y ∈ˢ P → H y ∈ˢ P) (hup : ∀ y, y ∈ˢ P → y ⊆ˢ H y) :
    IsInclusionIncreasing (omegaIteration H x) omega := by
  have hf := inclusionIteration_isFunction H hx hH
  have hstep : ∀ n, n ∈ˢ (omega : V) →
      value (omegaIteration H x) n ⊆ˢ value (omegaIteration H x) (vsucc n) := by
    intro n hn
    rw [omegaIteration_succ H x hn]
    exact hup _ (function_value_mem hf hn)
  have hall : ∀ j, j ∈ˢ (omega : V) → ∀ i, i ∈ˢ (omega : V) → i ∈ˢ j →
      value (omegaIteration H x) i ⊆ˢ value (omegaIteration H x) j := by
    apply natural_induction
    · intro i _ hi
      exact (not_mem_empty i hi).elim
    · intro j hj ih i hi hij
      rcases mem_vsucc.mp hij with hlt | he
      · exact Subset.trans (ih i hi hlt) (hstep j hj)
      · exact he.symm ▸ hstep j hj
  exact fun i hi j hj hij => hall j hj i hi hij

/-- **Source:** Jech, Chapter 8, closedness of intersections in Theorem 8.22, p.101.
**Statement:** Any relative intersection of closed small-subset families is closed.
**Proof:** Regularity keeps a chain union in the ambient space, while each factor's closedness supplies every required membership.
**Formalization:** Handles an empty family without an artificial nonempty-intersection hypothesis. -/
theorem smallSubset_familyInter_closed (hAC : AxiomOfChoice V) {k A H : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A)
    (hH : ∀ C, C ∈ˢ H → IsClosedOnSmallSubsets hAC k A C) :
    IsClosedOnSmallSubsets hAC k A (familyInter (smallCardinalSubsets hAC A k) H) := by
  refine ⟨familyInter_subset _ _, ?_⟩
  intro a f ha han hak hf hmono
  have hfP : IsFunctionFrom f a (smallCardinalSubsets hAC A k) :=
    ⟨hf.1, hf.2.1, fun x hx => (mem_familyInter.mp (hf.2.2 x hx)).1⟩
  refine mem_familyInter.mpr ⟨smallSubsets_sequenceUnion_mem hAC hk hlarge ha hak hfP, ?_⟩
  intro C hC
  exact (hH C hC).chain_union ha han hak
    ⟨hf.1, hf.2.1, fun x hx => (mem_familyInter.mp (hf.2.2 x hx)).2 C hC⟩ hmono

/-- **Source:** Jech, Chapter 8, small intersections of clubs underlying Theorem 8.22, p.101.
**Statement:** The relative intersection of fewer than k clubs on the small-subset space is club.
**Proof:** Select extensions in all factors, iterate their union countably often, and use the interleaved increasing chain inside each factor to identify the common union.
**Formalization:** A single actual selector on the product of the point carrier and the club family implements simultaneous extension; all unions are justified by regularity and uncountability.
**Axiom note:** The selector consumes exactly the explicit AxiomOfChoice argument. -/
theorem smallSubset_familyInter_isClub (hAC : AxiomOfChoice V) {k A H : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hsmall : CardinalLT H k) (hH : ∀ C, C ∈ˢ H → IsClubOnSmallSubsets hAC k A C) :
    IsClubOnSmallSubsets hAC k A (familyInter (smallCardinalSubsets hAC A k) H) := by
  classical
  by_cases hHe : H = empty
  · rw [hHe, familyInter_empty]
    exact smallSubsets_whole_isClub hAC hk hlarge
  obtain ⟨C₀, hC₀⟩ := nonempty_iff_ne_empty.mpr hHe
  let P := smallCardinalSubsets hAC A k
  obtain ⟨E, _, hE⟩ := hAC.select (prod P H) P
    (fun p y => ∀ x, x ∈ˢ P → ∀ C, C ∈ˢ H → p = kpair x C → y ∈ˢ C ∧ x ⊆ˢ y) (by
      intro p hp
      obtain ⟨x, hx, C, hC, rfl⟩ := mem_prod.mp hp
      obtain ⟨y, hy, hxy⟩ := (hH C hC).unbounded x hx
      refine ⟨y, (hH C hC).subset y hy, ?_⟩
      intro x' _ C' _ he
      obtain ⟨rfl, rfl⟩ := kpair_inj he
      exact ⟨hy, hxy⟩)
  have hext : ∀ x, x ∈ˢ P → ∀ C, C ∈ˢ H →
      value E (kpair x C) ∈ˢ C ∧ x ⊆ˢ value E (kpair x C) := by
    intro x hx C hC
    exact hE _ (kpair_mem_prod.mpr ⟨hx, hC⟩) x hx C hC rfl
  let step := fun x => sUnion (image (fun C => value E (kpair x C)) H)
  have hstep_mem : ∀ x, x ∈ˢ P → step x ∈ˢ P := by
    intro x hx
    apply smallSubsets_smallUnion_mem hAC hk hlarge ?_ (smallSubsets_image_small hAC hsmall _)
    intro y hy
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hy
    exact (hH C hC).subset _ (hext x hx C hC).1
  have hstep_contains : ∀ x, x ∈ˢ P → x ⊆ˢ step x := by
    intro x hx
    exact Subset.trans (hext x hx C₀ hC₀).2
      (subset_union_of_mem (mem_image.mpr ⟨C₀, hC₀, rfl⟩))
  have hmiddle : ∀ x, x ∈ˢ P → ∀ C, C ∈ˢ H → value E (kpair x C) ⊆ˢ step x := by
    intro x _ C hC
    exact subset_union_of_mem (mem_image.mpr ⟨C, hC, rfl⟩)
  refine ⟨smallSubset_familyInter_closed hAC hk hlarge (fun C hC => (hH C hC).toIsClosedOnSmallSubsets), ?_⟩
  intro x hx
  let f := omegaIteration step x
  have hf : IsFunctionFrom f omega P := inclusionIteration_isFunction step hx hstep_mem
  have hmono : IsInclusionIncreasing f omega := inclusionIteration_increasing step hx hstep_mem hstep_contains
  have hsup : sequenceSup f ∈ˢ P := smallSubsets_sequenceUnion_mem hAC hk hlarge ordinal_omega hu hf
  refine ⟨sequenceSup f, mem_familyInter.mpr ⟨hsup, ?_⟩, ?_⟩
  · intro C hC
    let g := graph omega (fun n => value E (kpair (value f n) C))
    have hg : IsFunctionFrom g omega C := graph_isFunctionFrom
      (fun n hn => (hext _ (function_value_mem hf hn) C hC).1)
    have hgmono : IsInclusionIncreasing g omega := by
      intro n hn m hm hnm
      rw [value_graph_on _ _ hn, value_graph_on _ _ hm]
      have hnm' : vsucc n ⊆ˢ m := (IsOrdinal.succ_subset_iff (ordinal_natural hm)).mpr hnm
      have hle := hmono.mono_le ordinal_omega (vsucc_mem_omega hn) hm hnm'
      rw [show value f (vsucc n) = step (value f n) from omegaIteration_succ step x hn] at hle
      exact Subset.trans (hmiddle _ (function_value_mem hf hn) C hC)
        (Subset.trans hle (hext _ (function_value_mem hf hm) C hC).2)
    have heq : sequenceSup g = sequenceSup f := by
      apply ext
      intro z
      constructor
      · intro hz
        obtain ⟨n, hn, hzn⟩ := (mem_sequenceSup hg.1).mp hz
        have hnω : n ∈ˢ (omega : V) := hg.2.1 ▸ hn
        rw [value_graph_on _ _ hnω] at hzn
        have hzstep := hmiddle _ (function_value_mem hf hnω) C hC z hzn
        apply (mem_sequenceSup hf.1).mpr
        refine ⟨vsucc n, hf.2.1.symm ▸ vsucc_mem_omega hnω, ?_⟩
        rw [show value f (vsucc n) = step (value f n) from omegaIteration_succ step x hnω]
        exact hzstep
      · intro hz
        obtain ⟨n, hn, hzn⟩ := (mem_sequenceSup hf.1).mp hz
        have hnω : n ∈ˢ (omega : V) := hf.2.1 ▸ hn
        apply (mem_sequenceSup hg.1).mpr
        refine ⟨n, hg.2.1.symm ▸ hnω, ?_⟩
        rw [value_graph_on _ _ hnω]
        exact (hext _ (function_value_mem hf hnω) C hC).2 z hzn
    exact heq ▸ (hH C hC).chain_union ordinal_omega omega_ne_zero hu hg hgmono
  · have hzero := value_subset_sequenceSup hf.1 (hf.2.1.symm ▸ empty_mem_omega)
    rw [show value f empty = x from omegaIteration_zero step x] at hzero
    exact hzero

/-- **Source:** Jech, Chapter 8, binary club intersections in Theorem 8.22, p.101.
**Statement:** The intersection of two clubs on the small-subset space is club.
**Proof:** Apply the small-family intersection theorem to the family consisting of the two clubs.
**Formalization:** Identifies the relative family intersection with the actual binary intersection. -/
theorem IsClubOnSmallSubsets.inter {hAC : AxiomOfChoice V} {k A C D : V}
    (hC : IsClubOnSmallSubsets hAC k A C) (hD : IsClubOnSmallSubsets hAC k A D)
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) :
    IsClubOnSmallSubsets hAC k A (Jech.Chapter01.inter C D) := by
  let H := binUnion (sing C) (sing D)
  have hsmall : CardinalLT H k := smallSubsets_finite_family_small hAC hk
    (finiteSet_binUnion (finiteSet_singleton C) (finiteSet_singleton D))
  have hc := smallSubset_familyInter_isClub hAC hk hu hlarge hsmall (by
    intro B hB
    rcases mem_binUnion.mp hB with h | h
    · exact (mem_sing.mp h).symm ▸ hC
    · exact (mem_sing.mp h).symm ▸ hD)
  have heq : familyInter (smallCardinalSubsets hAC A k) H = Jech.Chapter01.inter C D := by
    apply ext
    intro x
    rw [mem_familyInter, mem_inter]
    constructor
    · rintro ⟨_, hh⟩
      exact ⟨hh C (mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))),
        hh D (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))⟩
    · rintro ⟨hxC, hxD⟩
      refine ⟨hC.subset x hxC, ?_⟩
      intro B hB
      rcases mem_binUnion.mp hB with h | h
      · exact (mem_sing.mp h).symm ▸ hxC
      · exact (mem_sing.mp h).symm ▸ hxD
  exact heq ▸ hc

/-- **Source:** Jech, Chapter 8, proper club filter in Theorem 8.22, p.101.
**Statement:** The families containing a club form a proper filter on the small-subset space.
**Proof:** Use the whole-space club, nonemptiness of clubs, binary club intersection, and preservation of a contained club under enlarging a family.
**Formalization:** Verifies the existing Chapter 7 filter structure on the exact internal point carrier. -/
theorem smallSubsetClubFilter_isFilter (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) :
    IsFilterOn (smallSubsetClubFilter hAC k A) (smallCardinalSubsets hAC A k) := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact (mem_smallSubsetClubFilter hAC).mpr ⟨Subset.refl _, _,
      smallSubsets_whole_isClub hAC hk hlarge, Subset.refl _⟩
  · intro h
    obtain ⟨_, C, hC, hCe⟩ := (mem_smallSubsetClubFilter hAC).mp h
    obtain ⟨x, hx⟩ := hC.inhabited hk hlarge
    exact not_mem_empty x (hCe x hx)
  · intro X Y hX hY
    obtain ⟨hXP, C, hC, hCX⟩ := (mem_smallSubsetClubFilter hAC).mp hX
    obtain ⟨_, D, hD, hDY⟩ := (mem_smallSubsetClubFilter hAC).mp hY
    refine (mem_smallSubsetClubFilter hAC).mpr
      ⟨Subset.trans (inter_subset_left _ _) hXP, inter C D, hC.inter hD hk hu hlarge, ?_⟩
    intro x hx
    exact mem_inter.mpr ⟨hCX x (mem_inter.mp hx).1, hDY x (mem_inter.mp hx).2⟩
  · intro X Y hX hYP hXY
    obtain ⟨_, C, hC, hCX⟩ := (mem_smallSubsetClubFilter hAC).mp hX
    exact (mem_smallSubsetClubFilter hAC).mpr ⟨hYP, C, hC, Subset.trans hCX hXY⟩

/-- **Source:** Jech, Chapter 8, full Theorem 8.22, p.101.
**Statement:** The club filter on the small-subset space is k-complete.
**Proof:** Select an included club for each member of a small filter family, intersect the small image of selected clubs, and retain that club inside the original family intersection.
**Formalization:** The conclusion uses the existing cardinal-family completeness structure, including empty families, with actual bounded club selection. -/
theorem theorem_8_22 (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) :
    IsKappaCompleteFilterOn (smallSubsetClubFilter hAC k A) (smallCardinalSubsets hAC A k) k := by
  refine ⟨smallSubsetClubFilter_isFilter hAC hk hu hlarge, ?_⟩
  intro H hH hsmall
  let P := smallCardinalSubsets hAC A k
  obtain ⟨E, _, hE⟩ := hAC.select H (power P)
    (fun X C => IsClubOnSmallSubsets hAC k A C ∧ C ⊆ˢ X) (by
      intro X hX
      obtain ⟨_, C, hC, hCX⟩ := (mem_smallSubsetClubFilter hAC).mp (hH X hX)
      exact ⟨C, mem_power.mpr hC.subset, hC, hCX⟩)
  let K := image (value E) H
  have hK := smallSubsets_image_small hAC hsmall (value E)
  have hclubs : ∀ C, C ∈ˢ K → IsClubOnSmallSubsets hAC k A C := by
    intro C hC
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hC
    exact (hE X hX).1
  refine (mem_smallSubsetClubFilter hAC).mpr ⟨familyInter_subset _ _,
    familyInter P K, smallSubset_familyInter_isClub hAC hk hu hlarge hK hclubs, ?_⟩
  intro x hx
  refine mem_familyInter.mpr ⟨(mem_familyInter.mp hx).1, ?_⟩
  intro X hX
  exact (hE X hX).2 x ((mem_familyInter.mp hx).2 _ (mem_image.mpr ⟨X, hX, rfl⟩))

end Jech.Chapter08
