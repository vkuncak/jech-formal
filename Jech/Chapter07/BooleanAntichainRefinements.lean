import Jech.Chapter07.StableBooleanParts
import Jech.Chapter05.StrongLimits
import Jech.Chapter05.IndexedCardinalBounds

/-!
# Counting refinements of a partition

## How an antichain meets one part

Fix an antichain $W$ and a positive element $a$. Its **trace**
at $a$ is the subfamily of members $w$ with $a\cdot w\ne0$.
The map $w\mapsto a\cdot w$ is injective on this trace:
two distinct antichain members cannot have a common positive
part. Its image is an antichain in the relative algebra below
$a$. Thus the relative chain condition bounds exactly how
many members of $W$ can meet that part.

If $T$ is a partition of one, every member of $W$ meets at
least one member of $T$. Consequently $W$ is the union of its
traces at the members of $T$. This is the internal family of
sets behind the source's counting argument in Theorem 7.15.

<details class="proof" markdown="1">
<summary>Proof of the regular-cardinal counting step</summary>

Suppose $\lambda$ is regular, $|T|<\lambda$, and every
relative algebra below a member of $T$ has the
$\lambda$-chain condition. Each trace has size less than
$\lambda$, by its explicit bijection with a relative
antichain. The family of traces has cardinality at most
$|T|$. Regular small-union closure therefore makes $W$ itself
smaller than $\lambda$. Since $W$ was arbitrary, the whole
algebra has the $\lambda$-chain condition.

</details>

## Combining refinements of disjoint parts

The converse construction is equally concrete. Put an
antichain below each member of a disjoint family of positive
parent elements. Antichains belonging to different parents
are disjoint as sets and mutually incompatible, so their
ordinary union is still an antichain. Forgetting the index is
a bijection from their tagged sum to that union.

<details class="proof" markdown="1">
<summary>Proof of the union and cardinal-sum bound</summary>

A meet of refinements lies below the meet of their parent
elements. Distinct parents have zero meet, so their refinements
are incompatible. A positive element cannot occur in both
families: it would then have zero meet with itself.

Within one family the supplied antichain law applies. This
proves the union antichain law in all cases. Pairwise set
disjointness makes the established tag-forgetting map a
bijection onto the union. Any supplied fibre cardinal bounds
can then be combined using the existing actual indexed-sum
injections, with their Choice hypothesis explicit.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, disjoint refinements in Theorem 7.15, pp.84–85.
**Statement:** Refinements of two elements with zero meet also have zero meet.
**Proof:** Monotonicity puts their meet below zero, and zero is the least element.
**Formalization:** Every order comparison carries its ambient carrier witnesses. -/
theorem IsBooleanAlgebraOn.meet_zero_of_le_disjoint (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {x y a b : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (ha : a ∈ˢ B) (hb : b ∈ˢ B)
    (hxa : BooleanLE zero meet neg x a) (hyb : BooleanLE zero meet neg y b)
    (hab : meet a b = zero) : meet x y = zero := by
  have hh := hB.meet_mono hx hy ha hb hxa hyb
  rw [hab] at hh
  exact (hB.le_zero_iff (hB.meet_closed hx hy)).mp hh

/-- **Source:** Jech, Chapter 7, distinct antichain members have no positive common part, p.84.
**Statement:** Two members of an antichain above one positive element are equal.
**Proof:** If distinct, their meet is zero; a positive common lower bound would lie below zero.
**Formalization:** Supplies the injectivity argument for the actual trace-to-refinement map. -/
theorem IsBooleanAntichain.common_refinement_eq {W x a b : V} (hW : IsBooleanAntichain hB W)
    (hx : x ∈ˢ B) (hxn : x ≠ zero) (ha : a ∈ˢ W) (hb : b ∈ˢ W)
    (hxa : BooleanLE zero meet neg x a) (hxb : BooleanLE zero meet neg x b) : a = b := by
  apply Classical.byContradiction
  intro hn
  have hh := hB.le_meet hx (hW.subset a ha) (hW.subset b hb) hxa hxb
  rw [hW.2 a ha b hb hn] at hh
  exact hxn ((hB.le_zero_iff hx).mp hh)

/-- **Source:** Jech, Chapter 7, traces of a partition by an antichain, Theorem 7.15, p.84.
**Definition:** The members of W that have nonzero meet with a.
**Rationale:** Counts the nonzero pieces into which W splits a while retaining the original member labels.
**Formalization:** An actual separated subfamily of W. -/
noncomputable def booleanAntichainTrace (meet : V → V → V) (zero W a : V) : V :=
  sep W (fun w => meet a w ≠ zero)

/-- **Source:** Jech, Chapter 7, relative pieces in the saturation proof, p.84.
**Statement:** A trace is equinumerous with an antichain in the relative algebra, via the actual map taking the meet with its positive part.
**Proof:** Common positive refinements force the original antichain members equal; all other properties follow from meet monotonicity.
**Formalization:** Constructs the image family and graph bijection with no Choice. -/
theorem booleanAntichainTrace_relative {W a : V} (hW : IsBooleanAntichain hB W)
    (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsBooleanAntichain (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne)
      (image (meet a) (booleanAntichainTrace meet zero W a)) ∧
    EquinumerousSets (booleanAntichainTrace meet zero W a)
      (image (meet a) (booleanAntichainTrace meet zero W a)) := by
  let D := booleanAntichainTrace meet zero W a
  have hv : ∀ w, w ∈ˢ D → w ∈ˢ W ∧ meet a w ≠ zero := fun _ hw => mem_sep.mp hw
  have hinj : ∀ w v, w ∈ˢ D → v ∈ˢ D → meet a w = meet a v → w = v := by
    intro w v hw hv' he
    apply hW.common_refinement_eq (hB.meet_closed ha (hW.subset w (hv w hw).1)) (hv w hw).2
      (hv w hw).1 (hv v hv').1 (hB.meet_le_right ha (hW.subset w (hv w hw).1))
    rw [he]
    exact hB.meet_le_right ha (hW.subset v (hv v hv').1)
  have hanti : IsBooleanAntichain hB (image (meet a) D) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      exact mem_booleanPositive.mpr ⟨hB.meet_closed ha (hW.subset w (hv w hw).1), (hv w hw).2⟩
    · intro x hx y hy hxy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv', rfl⟩ := mem_image.mp hy
      have hwv : w ≠ v := fun he => hxy (congrArg (meet a) he)
      exact hB.meet_zero_of_le_disjoint
        (hB.meet_closed ha (hW.subset w (hv w hw).1))
        (hB.meet_closed ha (hW.subset v (hv v hv').1))
        (hW.subset w (hv w hw).1) (hW.subset v (hv v hv').1)
        (hB.meet_le_right ha (hW.subset w (hv w hw).1))
        (hB.meet_le_right ha (hW.subset v (hv v hv').1))
        (hW.2 w (hv w hw).1 v (hv v hv').1 hwv)
  refine ⟨hanti.to_relative ha hne ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact hB.meet_le_left ha (hW.subset w (hv w hw).1)
  · refine ⟨graph D (meet a), graph_isBijectionFrom ?_ hinj ?_⟩
    · exact fun w hw => mem_image.mpr ⟨w, hw, rfl⟩
    · intro x hx
      obtain ⟨w, hw, he⟩ := mem_image.mp hx
      exact ⟨w, hw, he.symm⟩

/-- **Source:** Jech, Chapter 7, covering an antichain by its partition traces, p.84.
**Statement:** The union of all traces over a partition of one is the original antichain.
**Proof:** Every positive antichain member meets a partition member; the reverse inclusion holds because each trace was separated from the antichain.
**Formalization:** This is equality of the actual Replacement-image union, not an informal indexed cover. -/
theorem booleanAntichainTrace_cover {W T : V} (hW : IsBooleanAntichain hB W)
    (hT : IsBooleanPartition hB T one) :
    sUnion (image (booleanAntichainTrace meet zero W) T) = W := by
  apply ext
  intro w
  constructor
  · intro hw
    obtain ⟨D, hD, hwD⟩ := mem_sUnion.mp hw
    obtain ⟨t, _, rfl⟩ := mem_image.mp hD
    exact (mem_sep.mp hwD).1
  · intro hw
    obtain ⟨t, ht, hwt⟩ := (maximalBooleanAntichain_iff_meets hT.1).mp
      (maximalBooleanAntichain_iff_partition.mpr hT) w (hW.1 w hw)
    have htw : meet t w ≠ zero := by
      rw [hB.meet_comm (hT.1.subset t ht) (hW.subset w hw)]
      exact hwt
    exact mem_sUnion.mpr ⟨booleanAntichainTrace meet zero W t,
      mem_image.mpr ⟨t, ht, rfl⟩, mem_sep.mpr ⟨hw, htw⟩⟩

/-- **Source:** Jech, Chapter 7, regular-cardinal counting in Theorem 7.15, p.84.
**Statement:** A partition smaller than a regular cardinal whose relative pieces all satisfy that chain condition makes the entire algebra satisfy it.
**Proof:** Every antichain is the union of its traces; each trace is a smaller relative antichain, and a regular cardinal is closed under smaller unions of smaller sets.
**Formalization:** All trace carriers and cardinal bounds are actual internal sets.
**Axiom note:** AC is explicit in cardinal comparability and regular small-union closure. -/
theorem regular_partition_chainCondition (hAC : AxiomOfChoice V) {T k : V}
    (hT : IsBooleanPartition hB T one) (hk : IsRegularCardinal k) (hTk : CardinalLT T k)
    (hrel : ∀ t, (ht : t ∈ˢ T) →
      IsKappaChainCondition (relativeBooleanAlgebra_isBoolean (hB := hB)
        (hT.1.subset t ht) (hT.1.ne_zero ht)) k) : IsKappaChainCondition hB k := by
  intro W hW hkW
  let F := image (booleanAntichainTrace meet zero W) T
  have hTsmall : cardinality hAC T ∈ˢ k := by
    have hh := (cardinality_lt_iff hAC).mpr hTk
    rwa [cardinality_of_cardinal hAC hk.1] at hh
  have hFsmall : cardinality hAC F ∈ˢ k := by
    by_cases he : cardinality hAC F = cardinality hAC T
    · exact he.symm ▸ hTsmall
    · exact hk.1.ordinal.transitive _ _ hTsmall
        ((cardinality_isCardinal hAC F).ordinal.mem_of_subset_of_ne
          (cardinality_isCardinal hAC T).ordinal (cardinality_image_le hAC T _) he)
  have hm : ∀ D, D ∈ˢ F → cardinality hAC D ∈ˢ k := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hD
    have hr := booleanAntichainTrace_relative hW (hT.1.subset t ht) (hT.1.ne_zero ht)
    have hs := (kappaChainCondition_iff_small_antichains hAC k).mp (hrel t ht) _ hr.1
    have hh := (cardinality_lt_iff hAC).mpr hs
    rw [cardinality_of_cardinal hAC hk.1, ← cardinality_congr hAC hr.2] at hh
    exact hh
  have hu := regular_smallUnion_closed hAC hk hFsmall hm
  change cardinality hAC (sUnion (image (booleanAntichainTrace meet zero W) T)) ∈ˢ k at hu
  rw [booleanAntichainTrace_cover hW hT] at hu
  have hle := (cardinality_le_iff hAC).mpr hkW
  rw [cardinality_of_cardinal hAC hk.1] at hle
  exact (cardinality_isCardinal hAC W).ordinal.not_mem_self (hle _ hu)

/-- **Source:** Jech, Chapter 7, unions of refinements below disjoint parts, Theorem 7.15, pp.84–85.
**Statement:** Indexed antichains below pairwise disjoint parent elements have an antichain union and pairwise disjoint set carriers.
**Proof:** Meets between different fibres lie below zero parent meets; a shared positive member would have zero self-meet.
**Formalization:** The parent assignment is an actual graph and the union is the established internal indexed union. -/
theorem booleanAntichain_union_refinements {I U F : V} (hU : IsFunctionFrom U I B)
    (hparents : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j → meet (value U i) (value U j) = zero)
    (hF : ∀ i, i ∈ˢ I → IsBooleanAntichain hB (value F i))
    (hbelow : ∀ i, i ∈ˢ I → ∀ x, x ∈ˢ value F i → BooleanLE zero meet neg x (value U i)) :
    IsBooleanAntichain hB (indexedUnion I F) ∧
      ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j → DisjointSets (value F i) (value F j) := by
  have hcross : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j →
      ∀ x, x ∈ˢ value F i → ∀ y, y ∈ˢ value F j → meet x y = zero := by
    intro i hi j hj hn x hx y hy
    exact hB.meet_zero_of_le_disjoint ((hF i hi).subset x hx) ((hF j hj).subset y hy)
      (function_value_mem hU hi) (function_value_mem hU hj)
      (hbelow i hi x hx) (hbelow j hj y hy) (hparents i hi j hj hn)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_indexedUnion.mp hx
    exact (hF i hi).1 x hxi
  · intro x hx y hy hn
    obtain ⟨i, hi, hxi⟩ := mem_indexedUnion.mp hx
    obtain ⟨j, hj, hyj⟩ := mem_indexedUnion.mp hy
    by_cases hij : i = j
    · subst j
      exact (hF i hi).2 x hxi y hyj hn
    · exact hcross i hi j hj hij x hxi y hyj
  · intro i hi j hj hn x hx hy
    have hh := hcross i hi j hj hn x hx x hy
    rw [hB.meet_self ((hF i hi).subset x hx)] at hh
    exact (hF i hi).ne_zero hx hh

/-- **Source:** Jech, Chapter 7, cardinal sum of disjoint refinements in Theorem 7.15, pp.84–85.
**Statement:** Pointwise lower cardinal bounds for refinements of disjoint parents combine into a lower bound for their antichain union.
**Proof:** Combine fibre injections into tagged sums, then use the actual tag-forgetting bijection supplied by pairwise set disjointness.
**Formalization:** Gives an actual internal injection from the tagged sum into the ordinary antichain union.
**Axiom note:** AC selects the supplied fibre injections simultaneously. -/
theorem booleanAntichain_refinement_sum_le (hAC : AxiomOfChoice V) {I U F G : V}
    (hU : IsFunctionFrom U I B)
    (hparents : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j → meet (value U i) (value U j) = zero)
    (hF : ∀ i, i ∈ˢ I → IsBooleanAntichain hB (value F i))
    (hbelow : ∀ i, i ∈ˢ I → ∀ x, x ∈ˢ value F i → BooleanLE zero meet neg x (value U i))
    (hcard : ∀ i, i ∈ˢ I → CardinalLE (value G i) (value F i)) :
    CardinalLE (indexedSum I G) (indexedUnion I F) :=
  (indexedSum_cardinalLE hAC hcard).trans
    (indexedSum_disjoint_union (booleanAntichain_union_refinements hU hparents hF hbelow).2).cardinalLE

end Jech.Chapter07
