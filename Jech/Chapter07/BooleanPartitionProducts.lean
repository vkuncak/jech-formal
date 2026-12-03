import Jech.Chapter07.BooleanPartitions
import Jech.Chapter07.RelativeBooleanAlgebras
import Jech.Chapter05.IndexedCardinalLaws

/-!
# A Boolean algebra as a product of its parts

## Coordinates along a partition

Let $W$ be a partition of the unit in a complete Boolean algebra.
Every element $x$ has one coordinate in each relative algebra:
its coordinate at $w\in W$ is $w\cdot x$. These coordinates
determine $x$, because distributing the meet with $x$ through
$\sum W=1$ reconstructs $x$ as their sum.

Conversely, any family $(x_w:w\in W)$ with $x_w\le w$ comes
from its sum. Distinct partition pieces are disjoint, so meeting
that sum with $w$ removes every other summand and leaves exactly
$x_w$. The resulting bijection proves the product identity used
in Exercise 7.32:

$$|B|=\prod_{w\in W}|B\mathbin{\upharpoonright}w|.$$

The product here is the actual set of function graphs with domain
$W$ and the specified relative-algebra fibres. Its inverse takes
the actual supremum of the coordinate graph's range. This part
of the argument makes no arbitrary selections and requires no
internal Choice axiom.

<details class="proof" markdown="1">
<summary>The coordinate graph and its inverse</summary>

For a product member $g$, its range is contained in $B$ because
each coordinate belongs to the corresponding relative carrier.
Completeness supplies $s=\sum\operatorname{ran}(g)$. The selected
coordinate $g(w)$ lies below both $w$ and $s$. For the reverse
comparison, distribute $w\cdot s$ over the range. The summand
from $w$ is $g(w)$, while a summand from a different index $v$
is zero because $g(v)\le v$ and $w\cdot v=0$.

Thus the coordinate graph of $s$ equals $g$ by function
extensionality. If two original elements have the same coordinate
graph, every coordinate meet is equal. Each element is the sum
of those meets, so the two elements are equal. These calculations
prove surjectivity and injectivity of the explicitly constructed
internal map.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, the product in the hint to Exercise 7.32, p.88.
**Definition:** The actual indexed family whose fibre at a partition member is its relative carrier.
**Rationale:** Makes the source's product of relative algebras an internal indexed product.
**Formalization:** Replacement forms the family graph on the actual index set. -/
noncomputable def booleanRelativeFamily
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (W : V) : V :=
  graph W (relativeBooleanAlgebra hB)

/-- **Source:** Jech, Chapter 7, coordinate values in Exercise 7.32, p.88.
**Definition:** The graph on the partition assigning the meet with the given element.
**Rationale:** A coordinate is precisely the part of the element below that partition piece.
**Formalization:** This is an internal function graph even before any partition hypothesis is imposed. -/
noncomputable def booleanPartitionCoordinates
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (W x : V) : V :=
  graph W (fun w => meet w x)

/-- **Source:** Jech, Chapter 7, projection into the product in Exercise 7.32, p.88.
**Statement:** Every carrier member has a coordinate graph in the internal product of the relative carriers.
**Proof:** Each meet belongs to the carrier and lies below its partition index.
**Formalization:** Uses actual graph membership in the previously constructed indexed product. -/
theorem booleanPartitionCoordinates_mem {W x : V} (hW : W ⊆ˢ B) (hx : x ∈ˢ B) :
    booleanPartitionCoordinates hB W x ∈ˢ indexedProduct W (booleanRelativeFamily hB W) := by
  apply graph_mem_indexedProduct
  intro w hw
  change meet w x ∈ˢ value (graph W (relativeBooleanAlgebra hB)) w
  rw [value_graph_on _ _ hw]
  exact mem_relativeBooleanAlgebra.mpr ⟨hB.meet_closed (hW w hw) hx, hB.meet_le_left (hW w hw) hx⟩

/-- **Source:** Jech, Chapter 7, reconstruction of product coordinates in Exercise 7.32, p.88.
**Statement:** The sum of a coordinate graph's range is in the carrier and has exactly its prescribed coordinates along an antichain.
**Proof:** Distribute each meet through the range sum; all other coordinates vanish by antichain incompatibility.
**Formalization:** Completeness constructs the actual sum, with no representative or coordinate choices. -/
theorem booleanPartitionCoordinates_sum {W g : V}
    (hc : IsCompleteBooleanAlgebra hB) (hW : IsBooleanAntichain hB W)
    (hg : g ∈ˢ indexedProduct W (booleanRelativeFamily hB W)) :
    booleanSum hB (ran g) ∈ˢ B ∧ ∀ w, w ∈ˢ W →
      meet w (booleanSum hB (ran g)) = value g w := by
  have hgf := mem_indexedProduct.mp hg
  have hval : ∀ w, w ∈ˢ W → value g w ∈ˢ B ∧ BooleanLE zero meet neg (value g w) w := by
    intro w hw
    have hh := hgf.2.2 w hw
    change value g w ∈ˢ value (graph W (relativeBooleanAlgebra hB)) w at hh
    rw [value_graph_on _ _ hw] at hh
    exact mem_relativeBooleanAlgebra.mp hh
  have hran : ran g ⊆ˢ B := by
    intro y hy
    obtain ⟨w, hwy⟩ := mem_ran.mp hy
    have hw : w ∈ˢ W := hgf.2.1 ▸ mem_dom.mpr ⟨y, hwy⟩
    exact value_eq_of_pair hgf.1 hwy ▸ (hval w hw).1
  have hs := booleanSum_spec (hc _ hran).1
  refine ⟨hs.2.1, ?_⟩
  intro w hw
  have hwB := hW.subset w hw
  have hgw := hval w hw
  apply hB.le_antisymm (hB.meet_closed hwB hs.2.1) hgw.1
  · apply (hs.meet_left hwB).2.2.2 _ hgw.1
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨v, hvy⟩ := mem_ran.mp hy
    have hv : v ∈ˢ W := hgf.2.1 ▸ mem_dom.mpr ⟨y, hvy⟩
    have hgv := hval v hv
    rw [← value_eq_of_pair hgf.1 hvy]
    by_cases he : w = v
    · subst v
      rw [hB.meet_comm hwB hgw.1, (hB.le_iff_meet_eq hgw.1 hwB).mp hgw.2]
      exact hB.le_refl hgw.1
    · have hdis := hW.2 w hw v hv he
      have hh := hB.meet_mono hwB hgv.1 hwB (hW.subset v hv) (hB.le_refl hwB) hgv.2
      have hz := (hB.le_zero_iff (hB.meet_closed hwB hgv.1)).mp (hdis ▸ hh)
      rw [hz]
      exact hB.zero_le hgw.1
  · exact hB.le_meet hgw.1 hwB hs.2.1 hgw.2
      (hs.2.2.1 _ (value_mem_ran hgf.1 (hgf.2.1.symm ▸ hw)))

/-- **Source:** Jech, Chapter 7, the product representation graph in Exercise 7.32, p.88.
**Definition:** Send each Boolean element to its actual graph of partition coordinates.
**Rationale:** This is the map witnessing the displayed product cardinality identity.
**Formalization:** Replacement forms one graph whose values are themselves internal graphs. -/
noncomputable def booleanPartitionMap
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (W : V) : V :=
  graph B (booleanPartitionCoordinates hB W)

/-- **Source:** Jech, Chapter 7, the product identity in Exercise 7.32, p.88.
**Statement:** The specified coordinate map is a bijection from a complete algebra to the product of its relative carriers along a partition.
**Proof:** The sum-of-coordinates calculation gives surjectivity, and distribution over the partition of one gives injectivity.
**Formalization:** Establishes a bijection between actual internal carriers; no Choice premise is needed. -/
theorem booleanPartitionMap_bijective {W : V} (hc : IsCompleteBooleanAlgebra hB)
    (hW : IsBooleanPartition hB W one) :
    IsBijectionFrom (booleanPartitionMap hB W) B (indexedProduct W (booleanRelativeFamily hB W)) := by
  apply graph_isBijectionFrom
  · intro x hx
    exact booleanPartitionCoordinates_mem hW.1.subset hx
  · intro x y hx hy he
    have hcoord : ∀ w, w ∈ˢ W → meet w x = meet w y := by
      intro w hw
      have hh := congrArg (fun g : V => value g w) he
      change value (graph W _) w = value (graph W _) w at hh
      simpa only [value_graph_on _ _ hw] using hh
    have hsx := hW.2.meet_left hx
    have hsy := hW.2.meet_left hy
    rw [hB.meet_one hx] at hsx
    rw [hB.meet_one hy] at hsy
    apply hB.le_antisymm hx hy
    · apply hsx.2.2.2 y hy
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      rw [hB.meet_comm hx (hW.1.subset w hw), hcoord w hw]
      exact hB.meet_le_right (hW.1.subset w hw) hy
    · apply hsy.2.2.2 x hx
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      rw [hB.meet_comm hy (hW.1.subset w hw), ← hcoord w hw]
      exact hB.meet_le_right (hW.1.subset w hw) hx
  · intro g hg
    have hh := booleanPartitionCoordinates_sum hc hW.1 hg
    refine ⟨booleanSum hB (ran g), hh.1, ?_⟩
    have hgf := mem_indexedProduct.mp hg
    apply function_ext (graph_isFunction _ _) hgf.1 ((dom_graph _ _).trans hgf.2.1.symm)
    intro w hw
    have hwW : w ∈ˢ W := (dom_graph W (fun t => meet t (booleanSum hB (ran g)))) ▸ hw
    rw [value_graph_on _ _ hwW]
    exact hh.2 w hwW

/-- **Source:** Jech, Chapter 7, product cardinality in the hint to Exercise 7.32, p.88.
**Statement:** A complete Boolean algebra is equinumerous with the internal product of its relative carriers along any partition.
**Proof:** Use the fully verified coordinate-map bijection.
**Formalization:** Exposes the actual product carrier for subsequent cardinal calculations. -/
theorem booleanPartition_product_equinumerous {W : V}
    (hc : IsCompleteBooleanAlgebra hB) (hW : IsBooleanPartition hB W one) :
    EquinumerousSets B (indexedProduct W (booleanRelativeFamily hB W)) :=
  ⟨booleanPartitionMap hB W, booleanPartitionMap_bijective hc hW⟩

end Jech.Chapter07
