import Jech.Chapter09.OrdinalSequenceTrees

/-!
# Small levels and a full-sized color class

Two cardinal estimates finish the passage from a coloring tree to
a homogeneous set.

First, below a strong limit cardinal $\kappa$, the function set
$B^A$ is smaller than $\kappa$ whenever both $A$ and $B$ are.
The proof normalizes these two actual carriers to their cardinal
representatives and applies the established closure of smaller
cardinal powers. In a sequence tree, its $\alpha$ level is a
subset of $I^\alpha$. Thus an inaccessible cardinal and a
smaller color carrier ensure that every level is small.

Second, a function from a set of size a regular cardinal $\kappa$
into fewer than $\kappa$ colors has a fibre of full size.
If every fibre were smaller, regularity would make their whole
union smaller, although that union covers the original set.
The returned fibre is an actual separated subset. This will be
applied to the next-color labels of nodes on a full branch.

<details class="proof" markdown="1">
<summary>Tracking the internal families in the estimates</summary>

For the function-space bound, the canonical cardinality
bijections of $A$ and $B$ transport the internal function set to
the function set on their cardinal representatives. The already
proved exponent laws handle zero and finite carriers as well
as infinite ones.

For the fibre bound, replace each color by the separated set of
domain points having that value. This Replacement family has
cardinality no greater than the color carrier. Every member is
smaller by the contrary assumption, so regular small-union
closure applies. The value of the given function labels each
domain point with one fibre containing it, proving coverage.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem bounds_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem bounds_small_iff (hAC : AxiomOfChoice V) {X k : V} (hk : IsCardinal k) :
    CardinalLT X k ↔ cardinality hAC X ∈ˢ k := by
  rw [← cardinality_lt_iff hAC, cardinality_of_cardinal hAC hk]

/-- **Source:** Jech, Chapter 9, the function-space estimate for levels in Lemma 9.26(ii), p.120.
**Statement:** At a strong limit cardinal, the internal function set between two smaller sets is itself smaller.
**Proof:** Replace the two carriers by their canonical cardinalities, apply smaller-cardinal power closure, and undo the cardinality normalization of base and exponent.
**Formalization:** Both carriers may be empty or finite; the actual function-space cardinality and the explicit AC premise are retained. -/
theorem strongLimit_functionSet_small (hAC : AxiomOfChoice V) {k A B : V}
    (hk : IsStrongLimitCardinal hAC k) (hA : CardinalLT A k) (hB : CardinalLT B k) :
    CardinalLT (functionSet A B) k := by
  have hp := hk.power_closed hAC (cardinality_isCardinal hAC B) (cardinality_isCardinal hAC A)
    ((bounds_small_iff hAC hk.1).mp hB) ((bounds_small_iff hAC hk.1).mp hA)
  rw [cardinalPow_cardinality_base, cardinalPow_cardinality_exponent] at hp
  exact (bounds_small_iff hAC hk.1).mpr hp

/-- **Source:** Jech, Chapter 9, the small-level assertion in Lemma 9.26(ii), p.120.
**Statement:** A bounded ordinal sequence tree with fewer colors than an inaccessible cardinal has smaller levels at every index below that cardinal.
**Proof:** Its alpha level is contained in the internal alpha-to-color function space, which is small by strong-limit closure.
**Formalization:** Level height equals graph domain by a proved tree theorem; neither equality nor the function-space bound is assumed. -/
theorem IsOrdinalSequenceTree.inaccessible_levels_small (hAC : AxiomOfChoice V)
    {T k I : V} (hT : IsOrdinalSequenceTree T k I)
    (hk : IsInaccessibleCardinal hAC k) (hI : CardinalLT I k) :
    ∀ a, a ∈ˢ k → CardinalLT (treeLevel TreeSequenceLT T a) k := by
  intro a ha
  have haSmall : CardinalLT a k := (bounds_small_iff hAC hk.1.1).mpr
    (cardinality_ordinal_lt hAC hk.1.1.ordinal ha)
  have hf := strongLimit_functionSet_small hAC hk.2.2 haSmall hI
  have hle := cardinalLE_of_subset (hT.level_subset_functionSet (a := a))
  exact cardinalLT_iff.mpr ⟨hle.trans hf.1, fun hback => (cardinalLT_iff.mp hf).2 (hback.trans hle)⟩

/-- **Source:** Jech, Chapter 9, the full-sized branch-color class in Lemma 9.26(ii), p.121.
**Statement:** A function from a full-sized set at a regular cardinal into a smaller color carrier has a fibre of full cardinal size.
**Proof:** If every fibre were smaller, the actual family of fibres would be small and regular small-union closure would contradict its coverage of the full domain.
**Formalization:** Returns the exact separated fibre with an internal equinumerosity witness; all union and cardinal-normalization choices are explicit in AC. -/
theorem regular_function_full_fibre (hAC : AxiomOfChoice V) {k S I f : V}
    (hk : IsRegularCardinal k) (hS : EquinumerousSets S k)
    (hf : IsFunctionFrom f S I) (hI : CardinalLT I k) :
    ∃ i, i ∈ˢ I ∧ EquinumerousSets (sep S (fun x => value f x = i)) k := by
  apply Classical.byContradiction
  intro hnone
  let F := fun i => sep S (fun x => value f x = i)
  have hm : ∀ i, i ∈ˢ I → CardinalLT (F i) k := by
    intro i hi
    exact ⟨(cardinalLE_of_subset sep_subset).trans hS.cardinalLE, fun he => hnone ⟨i, hi, he⟩⟩
  have hsmall : CardinalLT (sUnion (image F I)) k := by
    apply (bounds_small_iff hAC hk.1).mpr
    apply regular_smallUnion_closed hAC hk
    · exact bounds_le_lt (cardinality_isCardinal hAC _).ordinal
        (cardinality_isCardinal hAC I).ordinal hk.1.ordinal
        (cardinality_image_le hAC I F) ((bounds_small_iff hAC hk.1).mp hI)
    · intro X hX
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
      exact (bounds_small_iff hAC hk.1).mp (hm i hi)
  have hcover : S ⊆ˢ sUnion (image F I) := by
    intro x hx
    exact mem_sUnion.mpr ⟨F (value f x), mem_image.mpr ⟨value f x, function_value_mem hf hx, rfl⟩,
      mem_sep.mpr ⟨hx, rfl⟩⟩
  exact (cardinalLT_iff.mp hsmall).2 (hS.symm.cardinalLE.trans (cardinalLE_of_subset hcover))

end Jech.Chapter09

