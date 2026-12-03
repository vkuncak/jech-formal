import Jech.Chapter09.RegularPairAvoidance

/-!
# Removing a small set preserves a large block

The singular-case construction will remove all earlier forbidden
neighbors from each new homogeneous block. Its cardinality survives
provided that the removed set is smaller than the block.

For the uncountable cardinals used there, two smaller sets have a
smaller union even if the bounding cardinal is singular. Choose one
infinite cardinal below that bound which contains both smaller
cardinalities. The union injects into the tagged sum, and an infinite
cardinal absorbs the sum of two sets of its own size. This finite-union
argument needs no regularity assumption.

<details class="proof" markdown="1">
<summary>Why the remaining block has its original size</summary>

Let $|S|=\theta$, where $\theta$ is uncountable, and let
$|B|<\theta$. Inclusion shows $|S\setminus B|\leq\theta$.
If the remaining set also had size below $\theta$, the union
$(S\setminus B)\cup B$ would still be smaller than $\theta$.
But that union contains $S$, contradicting its size. Thus
$|S\setminus B|=\theta$.

The set $B$ need not be contained in $S$. This is useful for the
forbidden blocks, which also contain ordinal initial segments outside
the current homogeneous piece. The comparison and the resulting
equinumerosity are expressed by actual internal injection graphs.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem removal_cardinal_max {a b : V} (ha : IsCardinal a) (hb : IsCardinal b) :
    IsCardinal (ordinalMax a b) := by
  rcases ordinalMax_eq_either ha.ordinal hb.ordinal with he | he
  · exact he.symm ▸ ha
  · exact he.symm ▸ hb

private theorem removal_size_le_lt {X Y k : V} (hXY : CardinalLE X Y)
    (hY : CardinalLT Y k) : CardinalLT X k :=
  cardinalLT_iff.mpr ⟨hXY.trans hY.1, fun h => (cardinalLT_iff.mp hY).2 (h.trans hXY)⟩

/-- **Source:** Jech, Chapter 9, finite-union bounds in the singular case of Theorem 9.7, pp.112–113.
**Statement:** A binary union of sets each injecting into one infinite cardinal also injects into that cardinal.
**Proof:** Tag a point by the first set if it belongs there and by the second otherwise; this injects the union into the tagged sum, which is bounded by the infinite cardinal square.
**Formalization:** The tagging map is an actual graph and needs no additional Choice. -/
theorem cardinalLE_binUnion_infinite {A B m : V} (hm : IsCardinal m)
    (hω : (omega : V) ⊆ˢ m) (hA : CardinalLE A m) (hB : CardinalLE B m) :
    CardinalLE (binUnion A B) m := by
  classical
  let F : V → V := fun x => if x ∈ˢ A then sumLeft x else sumRight x
  have hvalue : ∀ x, pairSecond (F x) = x := by
    intro x
    by_cases hx : x ∈ˢ A <;> simp [F, hx, sumLeft, sumRight, pairSecond_kpair]
  have hinj : IsInjectionFrom (graph (binUnion A B) F) (binUnion A B) (cardinalSumCarrier A B) := by
    apply graph_isInjectionFrom
    · intro x hx
      by_cases hxA : x ∈ˢ A
      · simpa only [F, ite_eq_left hxA] using sumLeft_mem (B := B) hxA
      · simpa only [F, ite_eq_right hxA] using
          sumRight_mem (A := A) ((mem_binUnion.mp hx).resolve_left hxA)
    · intro x y _ _ he
      have h := congrArg pairSecond he
      rwa [hvalue x, hvalue y] at h
  exact (show CardinalLE (binUnion A B) (cardinalSumCarrier A B) from ⟨_, hinj⟩).trans
    (cardinalSum_le_infinite_cardinal hm hω hA hB)

/-- **Source:** Jech, Chapter 9, the small finite unions used in Theorem 9.7.
**Statement:** The union of two sets smaller than an uncountable cardinal is still smaller than that cardinal.
**Proof:** The maximum of omega and their two cardinalities is an infinite cardinal below the given cardinal and bounds the binary union.
**Formalization:** Regularity of the bounding cardinal is not assumed; canonical cardinal representatives use the explicit AC premise. -/
theorem uncountable_cardinal_small_binUnion (hAC : AxiomOfChoice V) {k A B : V}
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k)
    (hA : CardinalLT A k) (hB : CardinalLT B k) : CardinalLT (binUnion A B) k := by
  have hca : cardinality hAC A ∈ˢ k := by
    simpa only [cardinality_of_cardinal hAC hk] using (cardinality_lt_iff hAC).mpr hA
  have hcb : cardinality hAC B ∈ˢ k := by
    simpa only [cardinality_of_cardinal hAC hk] using (cardinality_lt_iff hAC).mpr hB
  let m := ordinalMax omega (ordinalMax (cardinality hAC A) (cardinality hAC B))
  have hm : IsCardinal m := removal_cardinal_max omega_isCardinal
    (removal_cardinal_max (cardinality_isCardinal hAC A) (cardinality_isCardinal hAC B))
  have hmk : m ∈ˢ k := (ordinalMax_mem_iff ordinal_omega
    (ordinal_max (cardinality_isCardinal hAC A).ordinal (cardinality_isCardinal hAC B).ordinal)
    hk.ordinal).mpr ⟨hω, (ordinalMax_mem_iff (cardinality_isCardinal hAC A).ordinal
      (cardinality_isCardinal hAC B).ordinal hk.ordinal).mpr ⟨hca, hcb⟩⟩
  have hωm : (omega : V) ⊆ˢ m := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hAm : CardinalLE A m := (cardinality_equinumerous hAC A).cardinalLE.trans
    (cardinalLE_of_subset (fun _ hx => mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inl hx)))))
  have hBm : CardinalLE B m := (cardinality_equinumerous hAC B).cardinalLE.trans
    (cardinalLE_of_subset (fun _ hx => mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inr hx)))))
  apply removal_size_le_lt (cardinalLE_binUnion_infinite hm hωm hAm hBm)
  exact cardinalLT_iff.mpr ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem hmk),
    hk.not_cardinalLE_smaller hmk⟩

/-- **Source:** Jech, Chapter 9, preserving each thinned block's size in Theorem 9.7, p.113.
**Statement:** Removing a smaller set from a set of uncountable cardinal size preserves that full size.
**Proof:** If the difference were smaller too, its union with the removed set would be small yet contain the original full-sized set.
**Formalization:** The removed set need not be a subset of the original carrier, and the conclusion is an actual internal equinumerosity. -/
theorem full_cardinal_size_diff_small (hAC : AxiomOfChoice V) {k S B : V}
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k)
    (hS : EquinumerousSets S k) (hB : CardinalLT B k) :
    EquinumerousSets (diff S B) k := by
  apply Classical.byContradiction
  intro hnot
  have hD : CardinalLT (diff S B) k :=
    ⟨(cardinalLE_of_subset (fun _ hx => (mem_diff.mp hx).1)).trans hS.cardinalLE, hnot⟩
  have hU := uncountable_cardinal_small_binUnion hAC hk hω hD hB
  have hcover : S ⊆ˢ binUnion (diff S B) B := by
    intro x hx
    by_cases hb : x ∈ˢ B
    · exact mem_binUnion.mpr (Or.inr hb)
    · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, hb⟩))
  exact (cardinalLT_iff.mp hU).2 (hS.symm.cardinalLE.trans (cardinalLE_of_subset hcover))

end Jech.Chapter09
