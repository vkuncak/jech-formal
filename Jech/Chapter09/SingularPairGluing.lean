import Jech.Chapter09.SingularPairBlocks
import Jech.Chapter09.SeparatedCofinalIndices

/-!
# Gluing the singular-cardinal homogeneous set

The ingredients now fit together. We have full-sized color-zero
sets $Z_i$ of regular sizes $\kappa_i$, uniform forbidden-set
bounds $a_i$, and increasing cofinal indices $j_\nu$ such that
$a_{j_\eta}<j_\nu$ whenever $\eta<\nu$.
Define the retained piece by

$$H_\nu=Z_{j_\nu}\setminus
  \bigcup_{\eta<\nu}\ \bigcup_{x\in Z_{j_\eta}}D_x,$$

where $D_x$ contains both the ordinal segment $x+1$ and the forward
color-one neighbors of $x$. Finally put $H=\bigcup_{\nu<\lambda}H_\nu$.

Each retained piece still has cardinality $\kappa_{j_\nu}$.
Pairs within it have color zero because it is contained in $Z_{j_\nu}$.
If a point comes from an earlier piece and another from a later one,
the later point avoids the earlier point's entire forbidden block.
It is therefore greater than that point and their pair has color zero.
The piece sizes are cofinal in $\kappa$, so their union has size
$\kappa$. As a full-sized subset of the initial ordinal $\kappa$,
it has exact inherited order type $\kappa$.

<details class="proof" markdown="1">
<summary>The two small-union estimates</summary>

Fix the current coordinate $j_\nu$ and an earlier coordinate $j_\eta$.
There are $\kappa_{j_\eta}<\kappa_{j_\nu}$ points in its block.
Every forbidden set belonging to such a point has size below
$\kappa_{a_{j_\eta}}<\kappa_{j_\nu}$, because the index
subsequence passes the earlier bound label. Regularity of
$\kappa_{j_\nu}$ therefore makes the union of these forbidden
sets smaller than $\kappa_{j_\nu}$.

There are only $\nu<\lambda<\kappa_{j_\nu}$ earlier coordinates.
A second use of the same regular small-union theorem bounds their
whole union below $\kappa_{j_\nu}$. Removing it from the current
full-sized block preserves the block's cardinality. This is the
precise estimate behind the source's assertion that each $H_\nu$
has its original size. No regularity of the singular target
$\kappa$ is used.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem gluing_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem gluing_small_iff (hAC : AxiomOfChoice V) {X k : V} (hk : IsCardinal k) :
    CardinalLT X k ↔ cardinality hAC X ∈ˢ k := by
  rw [← cardinality_lt_iff hAC, cardinality_of_cardinal hAC hk]

/-- **Source:** Jech, Chapter 9, the excluded union in the singular-case definition of H-nu, p.113.
**Definition:** The earlier forbidden union collects the forbidden blocks of every point in every selected block at an earlier subsequence position.
**Rationale:** Excluding the whole earlier selected blocks is sufficient and makes the construction independent of which of their points survive.
**Formalization:** Two bounded Replacement images and two unions form an actual internal set. -/
noncomputable def pairBlockEarlierUnion (S f Z j a : V) : V :=
  sUnion (image (fun i => sUnion (image (pairAvoidanceBlock S f) (value Z (value j i)))) a)

/-- **Source:** Jech, Chapter 9, membership in the earlier forbidden union in Theorem 9.7.
**Statement:** A point lies in the earlier union exactly when one earlier selected-block point forbids it.
**Proof:** Expand the two union and image membership laws.
**Formalization:** Both witnesses are members of the actual bounded carriers occurring in the definition. -/
theorem mem_pairBlockEarlierUnion {S f Z j a y : V} :
    y ∈ˢ pairBlockEarlierUnion S f Z j a ↔
      ∃ i, i ∈ˢ a ∧ ∃ x, x ∈ˢ value Z (value j i) ∧ y ∈ˢ pairAvoidanceBlock S f x := by
  constructor
  · intro hy
    obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
    obtain ⟨D, hD, hyD⟩ := mem_sUnion.mp hyU
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hD
    exact ⟨i, hi, x, hx, hyD⟩
  · rintro ⟨i, hi, x, hx, hy⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨i, hi, rfl⟩,
      mem_sUnion.mpr ⟨_, mem_image.mpr ⟨x, hx, rfl⟩, hy⟩⟩

/-- **Source:** Jech, Chapter 9, the retained block H-nu in Theorem 9.7, p.113.
**Definition:** A retained block removes the earlier forbidden union from the currently selected color-zero set.
**Rationale:** Every surviving point will have color zero with all earlier selected points and lie after them.
**Formalization:** The difference is an actual separated subset of the selected internal block. -/
noncomputable def retainedPairBlock (S f Z j a : V) : V :=
  diff (value Z (value j a)) (pairBlockEarlierUnion S f Z j a)

/-- **Source:** Jech, Chapter 9, the final homogeneous set H in Theorem 9.7, p.113.
**Definition:** The glued set is the union of the retained blocks over the full index cardinal.
**Rationale:** Cofinality of their sizes will make this union as large as the singular target.
**Formalization:** Replacement and Union construct one internal carrier, not an external union over a proper class. -/
noncomputable def gluedPairBlocks (l S f Z j : V) : V :=
  sUnion (image (retainedPairBlock S f Z j) l)

/-- **Source:** Jech, Chapter 9, membership in the final singular-case union.
**Statement:** Membership in the glued set is membership in one retained block at an actual index.
**Proof:** Expand the defining image union.
**Formalization:** Exposes the bounded index witness used for pair comparisons. -/
theorem mem_gluedPairBlocks {l S f Z j x : V} :
    x ∈ˢ gluedPairBlocks l S f Z j ↔ ∃ a, a ∈ˢ l ∧ x ∈ˢ retainedPairBlock S f Z j a := by
  constructor
  · intro hx
    obtain ⟨H, hH, hxH⟩ := mem_sUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hH
    exact ⟨a, ha, hxH⟩
  · rintro ⟨a, ha, hx⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨a, ha, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 9, the cardinal estimate for the excluded points in Theorem 9.7, p.113.
**Statement:** At every position of a separated cofinal index sequence, the entire earlier forbidden union is smaller than the current regular successor-cardinal size.
**Proof:** Bound the forbidden union of each earlier block using its smaller size and uniform bound, then bound the union over the smaller set of earlier positions by regularity once more.
**Formalization:** Both levels of the small-union argument concern explicit internal Replacement families, with Choice passed to the proved regular-union bound. -/
theorem pairBlockEarlierUnion_small (hAC : AxiomOfChoice V) {M l k S f Z b j a : V}
    (hM : IsSuccessorCardinalScale M l k) (hk : IsOrdinal k) (hl : IsRegularCardinal l)
    (hZ : IsUniformPairBlockFamily M l S f Z b)
    (hj : IsIncreasingCofinalSequence j l l)
    (hsep : ∀ i, i ∈ˢ l → ∀ v, v ∈ˢ l → i ∈ˢ v → value b (value j i) ∈ˢ value j v)
    (ha : a ∈ˢ l) :
    CardinalLT (pairBlockEarlierUnion S f Z j a) (cardinalSuccessor (value M (value j a))) := by
  have hja := function_value_mem hj.1.1 ha
  have hcurrent := hM.successor_regular hAC hl.1.ordinal hl.2.1 hja
  rw [successorCardinalSequence_value hja] at hcurrent
  let c := cardinalSuccessor (value M (value j a))
  have hc : IsRegularCardinal c := hcurrent.1
  have hac : a ∈ˢ c := hc.1.ordinal.transitive _ _ hcurrent.2 ha
  have hC := hM.successor_cofinal hk
  apply regular_small_image_union hAC hc hac
  intro i hi
  have hil := hl.1.ordinal.transitive _ _ ha hi
  have hji := function_value_mem hj.1.1 hil
  have hprev : cardinalSuccessor (value M (value j i)) ∈ˢ c := by
    have h := hC.2.2.2 _ hji _ hja (hj.2.2.2 i hil a ha hi)
    simpa only [successorCardinalSequence_value hji, successorCardinalSequence_value hja] using h
  have hbi := function_value_mem hZ.bounds hji
  have hbound : cardinalSuccessor (value M (value b (value j i))) ∈ˢ c := by
    have h := hC.2.2.2 _ hbi _ hja (hsep i hil a ha hi)
    simpa only [successorCardinalSequence_value hbi, successorCardinalSequence_value hja] using h
  apply (gluing_small_iff hAC hc.1).mpr
  apply regular_smallUnion_closed hAC hc
  · have hz : cardinality hAC (value Z (value j i)) = cardinalSuccessor (value M (value j i)) :=
      (cardinality_congr hAC (hZ.size _ hji)).trans
        (cardinality_of_cardinal hAC (cardinalSuccessor_isCardinal _))
    exact gluing_le_lt (cardinality_isCardinal hAC _).ordinal
      (cardinality_isCardinal hAC _).ordinal hc.1.ordinal
      (cardinality_image_le hAC (value Z (value j i)) (pairAvoidanceBlock S f))
      (hz.symm ▸ hprev)
  · intro D hD
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hD
    have hsmall := (gluing_small_iff hAC (cardinalSuccessor_isCardinal _)).mp (hZ.small _ hji x hx)
    exact hc.1.ordinal.transitive _ _ hbound hsmall

/-- **Source:** Jech, Chapter 9, the equality of the retained-block sizes in Theorem 9.7, p.113.
**Statement:** Every retained block has exactly the full size of its original successor-cardinal block.
**Proof:** The earlier forbidden union is smaller, and its removal from the full block preserves the uncountable cardinal size.
**Formalization:** Uncountability follows from the strict bound above the infinite index cardinal; it is not left implicit in the removal theorem. -/
theorem retainedPairBlock_size (hAC : AxiomOfChoice V) {M l k S f Z b j a : V}
    (hM : IsSuccessorCardinalScale M l k) (hk : IsOrdinal k) (hl : IsRegularCardinal l)
    (hZ : IsUniformPairBlockFamily M l S f Z b)
    (hj : IsIncreasingCofinalSequence j l l)
    (hsep : ∀ i, i ∈ˢ l → ∀ v, v ∈ˢ l → i ∈ˢ v → value b (value j i) ∈ˢ value j v)
    (ha : a ∈ˢ l) :
    EquinumerousSets (retainedPairBlock S f Z j a) (cardinalSuccessor (value M (value j a))) := by
  have hja := function_value_mem hj.1.1 ha
  have hcurrent := hM.successor_regular hAC hl.1.ordinal hl.2.1 hja
  rw [successorCardinalSequence_value hja] at hcurrent
  exact full_cardinal_size_diff_small hAC hcurrent.1.1
    (gluing_le_lt ordinal_omega hl.1.ordinal hcurrent.1.1.ordinal hl.2.1 hcurrent.2)
    (hZ.size _ hja) (pairBlockEarlierUnion_small hAC hM hk hl hZ hj hsep ha)

/-- **Source:** Jech, Chapter 9, the carrier of the final union in Theorem 9.7.
**Statement:** Every point in the glued set belongs to the original large carrier.
**Proof:** It lies in a retained subset of a selected block, and all selected blocks belong to the power set of that carrier.
**Formalization:** Only the exact graph-domain and power-set typing are needed for this inclusion. -/
theorem gluedPairBlocks_subset {M l S f Z b j : V}
    (hZ : IsUniformPairBlockFamily M l S f Z b) (hj : IsFunctionFrom j l l) :
    gluedPairBlocks l S f Z j ⊆ˢ S := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := mem_gluedPairBlocks.mp hx
  exact (mem_power.mp (function_value_mem hZ.sets (function_value_mem hj ha))) x (mem_diff.mp hx).1

/-- **Source:** Jech, Chapter 9, cross-block pair comparison in Theorem 9.7, p.113.
**Statement:** A carrier point avoiding another point's augmented forbidden block lies strictly above it and forms a color-zero pair with it.
**Proof:** Ordinal trichotomy and avoidance of the initial segment give strict increase; the binary-coloring alternatives and avoidance of the forward neighborhood give color zero.
**Formalization:** Both the ordering and the color conclusion are proved, making the source's forward-neighborhood orientation explicit. -/
theorem pairAvoidanceBlock_color_zero {k S f x y : V} (hk : IsOrdinal k)
    (hS : S ⊆ˢ k) (hf : IsColoring f k (vsucc (vsucc empty)) (vsucc (vsucc empty)))
    (hx : x ∈ˢ S) (hy : y ∈ˢ S) (hnot : ¬ y ∈ˢ pairAvoidanceBlock S f x) :
    x ∈ˢ y ∧ value f (upair x y) = empty := by
  have hlt : x ∈ˢ y := by
    rcases (hk.mem (hS x hx)).trichotomy (hk.mem (hS y hy)) with h | he | h
    · exact h
    · exact (hnot (mem_binUnion.mpr (Or.inl (mem_vsucc.mpr (Or.inr he.symm))))).elim
    · exact (hnot (mem_binUnion.mpr (Or.inl (mem_vsucc.mpr (Or.inl h))))).elim
  refine ⟨hlt, ?_⟩
  have hne : x ≠ y := fun he => (hk.mem (hS y hy)).not_mem_self (he ▸ hlt)
  have hc := function_value_mem hf (mem_subsetsOfSize_two.mpr
    ⟨x, hS x hx, y, hS y hy, hne, rfl⟩)
  rcases mem_two_iff.mp hc with hz | ho
  · exact hz
  · exact (hnot (mem_binUnion.mpr (Or.inr (mem_forwardOneNeighbours.mpr ⟨hy, hlt, ho⟩)))).elim

/-- **Source:** Jech, Chapter 9, homogeneity of the final singular-case union in Theorem 9.7, p.113.
**Statement:** The glued set is color zero throughout its pair family.
**Proof:** A pair in one retained block inherits color zero. For two different block positions, the later point avoids the earlier point's forbidden block, which forces color zero.
**Formalization:** The argument compares the actual ordinal index witnesses and proves all cross-block comparisons without an assumed ordering of the initial blocks. -/
theorem gluedPairBlocks_zero {M l k S f Z b j : V}
    (hk : IsOrdinal k) (hl : IsOrdinal l) (hS : S ⊆ˢ k)
    (hf : IsColoring f k (vsucc (vsucc empty)) (vsucc (vsucc empty)))
    (hZ : IsUniformPairBlockFamily M l S f Z b) (hj : IsFunctionFrom j l l) :
    IsMonochromaticOn f (gluedPairBlocks l S f Z j) (vsucc (vsucc empty)) empty := by
  apply monochromatic_pairs_iff.mpr
  intro x hx y hy hne
  have hxS := gluedPairBlocks_subset hZ hj x hx
  have hyS := gluedPairBlocks_subset hZ hj y hy
  obtain ⟨a, ha, hxA⟩ := mem_gluedPairBlocks.mp hx
  obtain ⟨v, hv, hyV⟩ := mem_gluedPairBlocks.mp hy
  have hcross : ∀ p q u w, p ∈ˢ q → u ∈ˢ retainedPairBlock S f Z j p →
      w ∈ˢ retainedPairBlock S f Z j q → u ∈ˢ S → w ∈ˢ S → value f (upair u w) = empty := by
    intro p q u w hpq hu hw huS hwS
    apply (pairAvoidanceBlock_color_zero hk hS hf huS hwS ?_).2
    intro hbad
    exact (mem_diff.mp hw).2 (mem_pairBlockEarlierUnion.mpr
      ⟨p, hpq, u, (mem_diff.mp hu).1, hbad⟩)
  rcases (hl.mem ha).trichotomy (hl.mem hv) with hav | he | hva
  · exact hcross a v x y hav hxA hyV hxS hyS
  · subst v
    exact monochromatic_pairs_iff.mp (hZ.monochromatic _ (function_value_mem hj ha))
      x (mem_diff.mp hxA).1 y (mem_diff.mp hyV).1 hne
  · rw [upair_comm]
    exact hcross v a y x hva hyV hxA hyS hxS

/-- **Source:** Jech, Chapter 9, full cardinality of the final homogeneous union in Theorem 9.7, p.113.
**Statement:** The glued set has the full target cardinal size.
**Proof:** Every retained block has its cofinal successor-cardinal size and is contained in the union. A smaller cardinality for the union would lie below one of those block sizes and also bound it, a contradiction.
**Formalization:** Cofinality is witnessed by the actual composite of the scale's successor graph and the separated index graph; the conclusion is an internal bijection. -/
theorem gluedPairBlocks_size (hAC : AxiomOfChoice V) {M l k S f Z b j : V}
    (hM : IsSuccessorCardinalScale M l k) (hk : IsCardinal k) (hl : IsRegularCardinal l)
    (hS : S ⊆ˢ k) (hZ : IsUniformPairBlockFamily M l S f Z b)
    (hj : IsIncreasingCofinalSequence j l l)
    (hsep : ∀ i, i ∈ˢ l → ∀ v, v ∈ˢ l → i ∈ˢ v → value b (value j i) ∈ˢ value j v) :
    EquinumerousSets (gluedPairBlocks l S f Z j) k := by
  let H := gluedPairBlocks l S f Z j
  apply Classical.byContradiction
  intro hnot
  have hsmall : CardinalLT H k :=
    ⟨cardinalLE_of_subset (Subset.trans (gluedPairBlocks_subset hZ hj.1.1) hS), hnot⟩
  have hc := (gluing_small_iff hAC hk).mp hsmall
  have hC := hM.successor_cofinal hk.ordinal
  have hcomp := increasing_cofinal_comp hk.ordinal hC hj
  obtain ⟨a, ha, hca⟩ := (cofinalMap_iff_above hk.ordinal hcomp.1.1).mp hcomp.1
    (cardinality hAC H) hc
  rw [value_compose_from hC.1.1 hj.1.1 ha,
    successorCardinalSequence_value (function_value_mem hj.1.1 ha)] at hca
  have hpiece := retainedPairBlock_size hAC hM hk.ordinal hl hZ hj hsep ha
  have hPH : retainedPairBlock S f Z j a ⊆ˢ H :=
    fun x hx => mem_gluedPairBlocks.mpr ⟨a, ha, hx⟩
  have hle := (cardinality_le_iff hAC).mpr
    (hpiece.symm.cardinalLE.trans (cardinalLE_of_subset hPH))
  rw [cardinality_of_cardinal hAC (cardinalSuccessor_isCardinal _)] at hle
  exact (cardinality_isCardinal hAC H).ordinal.not_mem_self (hle _ hca)

/-- **Source:** Jech, Chapter 9, the complete singular gluing step in Theorem 9.7, p.113.
**Statement:** A uniform pair-block family along a singular cardinal's successor scale yields a full-sized color-zero subset of exact order type the singular cardinal.
**Proof:** Form the canonical separated cofinal index graph, retain each block outside the earlier forbidden union, and combine the proved size, carrier, and pair-color calculations.
**Formalization:** The final subset and its exact order-isomorphism graph are internal; only the displayed AC premise is used in the cardinal estimates. -/
theorem singular_pair_gluing (hAC : AxiomOfChoice V) {M k S f Z b : V}
    (hk : IsSingularCardinal k) (hS : S ⊆ˢ k)
    (hf : IsColoring f k (vsucc (vsucc empty)) (vsucc (vsucc empty)))
    (hM : IsSuccessorCardinalScale M (cofinality k) k)
    (hZ : IsUniformPairBlockFamily M (cofinality k) S f Z b) :
    ∃ H, H ⊆ˢ S ∧ EquinumerousSets H k ∧ OrderIsomorphic Mem Mem H k ∧
      IsMonochromaticOn f H (vsucc (vsucc empty)) empty := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hl := cofinality_regular hlim (ne_empty_of_mem (hk.2.1 _ empty_mem_omega))
  let j := separatedCofinalIndices (cofinality k) b
  have hj := separatedCofinalIndices_spec hl hZ.bounds
  let H := gluedPairBlocks (cofinality k) S f Z j
  have hHS : H ⊆ˢ S := gluedPairBlocks_subset hZ hj.1.1.1
  have hsize : EquinumerousSets H k := gluedPairBlocks_size hAC hM hk.1 hl hS hZ hj.1 hj.2
  exact ⟨H, hHS, hsize, ordinalSubset_orderIsomorphic_cardinal hk.1 (Subset.trans hHS hS) hsize,
    gluedPairBlocks_zero hk.1.ordinal hl.1.ordinal hS hf hZ hj.1.1.1⟩

end Jech.Chapter09

