import Jech.Chapter09.SingularRegularScales
import Jech.Chapter09.PairColorTransport
import Jech.Chapter09.SmallSetRemoval
import Jech.Chapter09.StationaryAlmostDisjoint

/-!
# Uniform bounds inside the singular-case blocks

Assume that $S\subseteq\kappa$ has size $\kappa$, that every
forward color-one neighborhood in $S$ is smaller than $\kappa$,
and that there is no increasing color-one copy of $\omega$.
Let $\kappa_i=\mu_i^+$ be the cofinal regular sequence already
constructed, with $\lambda=\operatorname{cf}\kappa\leq\mu_i$.
The regular theorem gives a color-zero set $K_i\subseteq S$ of
size $\kappa_i$ for every index.

We need a uniform bound within each chosen set. If each point $x$
has some associated set $D_x$ of size below $\kappa$, cofinality
gives an index $a(x)<\lambda$ with $|D_x|<\kappa_{a(x)}$.
There are at most $\mu_i$ such labels but $\mu_i^+$ points.
The successor-sized pigeonhole theorem therefore supplies a full-sized
fibre $Z_i\subseteq K_i$ with one common bound $a_i$.

For the later gluing step we use

$$D_x=(x+1)\cup\{y\in S:x<y\text{ and }f(\{x,y\})=1\}.$$

Adding $x+1$ to the source's forward neighborhood keeps its size below
$\kappa$. It ensures that every later retained point lies above every
earlier selected point as well as having the required color with it.
This makes the orientation of pairs explicit even when the initial
carrier pieces are not intervals of ordinals.

<details class="proof" markdown="1">
<summary>Actual labels, fibres, and simultaneous selections</summary>

For each point, take the least bound index whose successor-cardinal
value exceeds the cardinality of its forbidden set. The label graph
has exact domain $K_i$ and codomain $\lambda$. A full-sized fibre
is an actual separated subset, so the common label proves the uniform
bound at every one of its points.

One bounded application of the stated Axiom of Choice selects the
sets $Z_i$ from the power set of $S$. A second arbitrary choice is
unnecessary: the least successful bound index for each selected set
forms its bound graph. The initial carriers can be arbitrary subsets
of $S$ of the required sizes. Disjointness is imposed by the later
forbidden-set removal, so this implementation does not require a
separate initial partition of $S$.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

private theorem block_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem block_small_iff (hAC : AxiomOfChoice V) {X k : V} (hk : IsCardinal k) :
    CardinalLT X k ↔ cardinality hAC X ∈ˢ k := by
  rw [← cardinality_lt_iff hAC, cardinality_of_cardinal hAC hk]

/-- **Source:** Jech, Chapter 9, augmented forbidden neighborhoods in the singular case of Theorem 9.7, pp.112–113.
**Statement:** At a singular cardinal, adjoining the ordinal segment through a point to its small forward color-one neighborhood keeps the forbidden block small.
**Proof:** An infinite cardinal is a limit ordinal, so the point's successor segment is smaller; singularity also implies uncountability, and the verified small finite-union bound applies.
**Formalization:** This explicit augmentation will enforce the increasing orientation of cross-block pairs without assuming that the initial blocks are ordered intervals. -/
theorem singular_pairAvoidanceBlock_small (hAC : AxiomOfChoice V) {k S f x : V}
    (hk : IsSingularCardinal k) (hS : S ⊆ˢ k) (hx : x ∈ˢ S)
    (hsmall : CardinalLT (forwardOneNeighbours S f x) k) :
    CardinalLT (pairAvoidanceBlock S f x) k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hl := cofinality_regular hlim (ne_empty_of_mem (hk.2.1 _ empty_mem_omega))
  have hωk := block_le_lt ordinal_omega hl.1.ordinal hk.1.ordinal hl.2.1 hk.2.2
  exact uncountable_cardinal_small_binUnion hAC hk.1 hωk
    ((block_small_iff hAC hk.1).mpr
      (cardinality_ordinal_lt hAC hk.1.ordinal (hlim.succ_mem (hS x hx)))) hsmall

/-- **Source:** Jech, Chapter 9, the common-bound thinning of K-xi to Z-xi in Theorem 9.7, p.112.
**Statement:** A successor-sized set of points carrying individually small sets has a full-sized subset on which one coordinate of a cofinal successor-cardinal scale bounds all those sets.
**Proof:** Label each point by its least successful scale index and apply the successor-sized large-fibre theorem, since the index cardinal injects into the predecessor cardinal.
**Formalization:** The associated sets, least-label graph, and selected fibre are internal; AC is explicit in the cardinal normalization and union estimate. -/
theorem uniform_small_set_bound (hAC : AxiomOfChoice V) {M l k X i : V}
    (hM : IsSuccessorCardinalScale M l k) (hk : IsCardinal k)
    (hl : IsRegularCardinal l) (hi : i ∈ˢ l)
    (hX : EquinumerousSets X (cardinalSuccessor (value M i)))
    (D : V → V) (hD : ∀ x, x ∈ˢ X → CardinalLT (D x) k) :
    ∃ a, a ∈ˢ l ∧ ∃ Z, Z ⊆ˢ X ∧ EquinumerousSets Z (cardinalSuccessor (value M i)) ∧
      ∀ x, x ∈ˢ Z → CardinalLT (D x) (cardinalSuccessor (value M a)) := by
  let P := fun x a => CardinalLT (D x) (cardinalSuccessor (value M a))
  have hex : ∀ x, x ∈ˢ X → ∃ a, a ∈ˢ l ∧ P x a := by
    intro x hx
    have hc := (block_small_iff hAC hk).mp (hD x hx)
    have hS := hM.successor_cofinal hk.ordinal
    obtain ⟨a, ha, hca⟩ := (cofinalMap_iff_above hk.ordinal hS.1.1).mp hS.1
      (cardinality hAC (D x)) hc
    rw [successorCardinalSequence_value ha] at hca
    exact ⟨a, ha, (block_small_iff hAC (cardinalSuccessor_isCardinal (value M a))).mpr hca⟩
  let t := graph X (fun x => ordinalLeast l (P x))
  have hleast : ∀ x, x ∈ˢ X → ordinalLeast l (P x) ∈ˢ l ∧ P x (ordinalLeast l (P x)) :=
    fun x hx => (ordinalLeast_spec hl.1.ordinal (P x) (hex x hx)).imp_right And.left
  have ht : IsFunctionFrom t X l := graph_isFunctionFrom (fun x hx => (hleast x hx).1)
  obtain ⟨a, ha, hsize⟩ := successor_function_large_fiber hAC (hM.cardinal i hi)
    (Subset.trans hl.2.1 (hM.aboveIndex i hi)) hX ht
    (cardinalLE_of_subset (hM.aboveIndex i hi))
  refine ⟨a, ha, stationaryFiber t X a, sep_subset, hsize, ?_⟩
  intro x hx
  obtain ⟨hxX, he⟩ := mem_stationaryFiber.mp hx
  have hv : value t x = ordinalLeast l (P x) := value_graph_on X _ hxX
  exact (hv.symm.trans he) ▸ (hleast x hxX).2

/-- **Source:** Jech, Chapter 9, the full-sized uniformly bounded sets Z-xi in Theorem 9.7, pp.112–113.
**Definition:** A uniform pair-block family consists of internal subset and bound graphs, with full successor-cardinal size, color zero, and a common forbidden-set bound at every coordinate.
**Rationale:** These are the exact inputs to the subsequent cofinal subsequence and gluing construction.
**Formalization:** Each coordinate subset lies in the actual power set of S, and each bound is an index in the actual ordinal l. -/
structure IsUniformPairBlockFamily (M l S f Z b : V) : Prop where
  sets : IsFunctionFrom Z l (power S)
  bounds : IsFunctionFrom b l l
  size : ∀ i, i ∈ˢ l → EquinumerousSets (value Z i) (cardinalSuccessor (value M i))
  monochromatic : ∀ i, i ∈ˢ l → IsMonochromaticOn f (value Z i) (vsucc (vsucc empty)) empty
  small : ∀ i, i ∈ˢ l → ∀ x, x ∈ˢ value Z i →
    CardinalLT (pairAvoidanceBlock S f x) (cardinalSuccessor (value M (value b i)))

/-- **Source:** Jech, Chapter 9, the simultaneous choice of uniformly bounded blocks in Theorem 9.7, p.112.
**Statement:** In the small-neighborhood singular case with no color-one omega-suborder, every cofinal successor-cardinal scale admits an actual uniform pair-block family.
**Proof:** Choose a carrier of each scale size, apply the regular block theorem to obtain color zero, thin to a common forbidden-set bound, select those subsets by bounded AC, and select their bound indices by ordinal leastness.
**Formalization:** The simultaneous selection is bounded by power S; the resulting two graphs witness the full family and its pointwise bound conditions. -/
theorem singular_uniform_pair_blocks (hAC : AxiomOfChoice V) {k S f M : V}
    (hk : IsSingularCardinal k) (hS : S ⊆ˢ k) (hsize : EquinumerousSets S k)
    (hf : IsColoring f k (vsucc (vsucc empty)) (vsucc (vsucc empty)))
    (hsmall : ∀ x, x ∈ˢ S → CardinalLT (forwardOneNeighbours S f x) k)
    (hno : ¬ ∃ H, H ⊆ˢ k ∧ OrderIsomorphic Mem Mem H omega ∧
      IsMonochromaticOn f H (vsucc (vsucc empty)) (vsucc empty))
    (hM : IsSuccessorCardinalScale M (cofinality k) k) :
    ∃ Z b, IsUniformPairBlockFamily M (cofinality k) S f Z b := by
  let l := cofinality k
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hl : IsRegularCardinal l := cofinality_regular hlim
    (ne_empty_of_mem (hk.2.1 _ empty_mem_omega))
  let P := fun Z a => ∀ x, x ∈ˢ Z →
    CardinalLT (pairAvoidanceBlock S f x) (cardinalSuccessor (value M a))
  let R := fun i Z => EquinumerousSets Z (cardinalSuccessor (value M i)) ∧
    IsMonochromaticOn f Z (vsucc (vsucc empty)) empty ∧ ∃ a, a ∈ˢ l ∧ P Z a
  have hex : ∀ i, i ∈ˢ l → ∃ Z, Z ∈ˢ power S ∧ R i Z := by
    intro i hi
    have hreg := (hM.successor_regular hAC hl.1.ordinal hl.2.1 hi).1
    rw [successorCardinalSequence_value hi] at hreg
    have hcardLE : CardinalLE (cardinalSuccessor (value M i)) S :=
      (cardinalLE_of_subset (hk.1.ordinal.subset_of_mem (hM.successorBelow i hi))).trans
        hsize.symm.cardinalLE
    obtain ⟨A, hAS, hAsize⟩ := subset_equinumerous_of_cardinalLE hcardLE
    obtain ⟨K, hKA, hKsize, hKzero⟩ := regular_block_zero_of_no_omega hAC hreg
      hk.1.ordinal (Subset.trans hAS hS) hAsize hf hno
    have hKS : K ⊆ˢ S := Subset.trans hKA hAS
    obtain ⟨a, ha, Z, hZK, hZsize, hZbound⟩ := uniform_small_set_bound hAC hM hk.1 hl hi
      hKsize (pairAvoidanceBlock S f) (fun x hx =>
        singular_pairAvoidanceBlock_small hAC hk hS (hKS x hx) (hsmall x (hKS x hx)))
    exact ⟨Z, mem_power.mpr (Subset.trans hZK hKS), hZsize, hKzero.mono hZK, a, ha, hZbound⟩
  obtain ⟨Z, hZ, hZspec⟩ := hAC.select l (power S) R hex
  let b := graph l (fun i => ordinalLeast l (P (value Z i)))
  have hb : ∀ i, i ∈ˢ l → ordinalLeast l (P (value Z i)) ∈ˢ l ∧
      P (value Z i) (ordinalLeast l (P (value Z i))) := by
    intro i hi
    exact (ordinalLeast_spec hl.1.ordinal (P (value Z i)) (hZspec i hi).2.2).imp_right And.left
  refine ⟨Z, b, ⟨hZ, graph_isFunctionFrom (fun i hi => (hb i hi).1),
    fun i hi => (hZspec i hi).1, fun i hi => (hZspec i hi).2.1, ?_⟩⟩
  intro i hi x hx
  rw [show value b i = ordinalLeast l (P (value Z i)) from value_graph_on l _ hi]
  exact (hb i hi).2 x hx

end Jech.Chapter09
