import Jech.Chapter07.BooleanIndexedBounds

/-!
# Distributivity, dense intersections, and common refinements

## Three ways to state simultaneous compatibility

A complete Boolean algebra is **$\kappa$-distributive** when
the two sides of (7.28) agree for every family of rows indexed
by $\kappa$. We state the definitions for any internal index
set $I$; taking $I=\kappa$ gives the source convention.

The second condition in Lemma 7.16 says that the intersection
of an $I$-indexed family of open dense positive subsets is
still open dense. The intersection is bounded by the positive
carrier, so an empty family gives the whole positive carrier.
The third condition says that every $I$-indexed family of
partitions has a common refining partition.

These conditions describe the same ability to meet many
requirements at once. A branch through the distributive
equation makes one selection in every row. An element of the
dense intersection has survived every refinement requirement.
A common partition separates the simultaneous requirements
into mutually incompatible pieces that still exhaust one.

## From distributivity to a dense intersection

Take a positive element $u$ and replace each dense row $D_i$
by $\{u\cdot d:d\in D_i\}$. Every new row has sum $u$.
For nonempty $I$, the product of these sums is therefore $u$.
Distributivity makes the sum of all branch products equal to
this nonzero value, so some branch product is nonzero. That
product lies below $u$ and below a member of every $D_i$.
Downward closure places it in every $D_i$, proving density of
the intersection. When $I$ is empty, the intersection is the
positive carrier and the original $u$ itself is a refinement.

<details class="proof" markdown="1">
<summary>Proof of Lemma 7.16, distributivity implies dense intersections</summary>

The transformed rows form an actual graph into the power set
of the algebra. Their sums are $u$ by the checked dense-family
meet theorem. One index witnesses that the infimum of this
constant nonempty family is $u$. The distributive identity
then gives a nonzero supremum of branch products, which has a
nonzero member. Its witnessing branch is an actual internal
function. The product of its range lies below each selected
meet, hence below its corresponding dense-family member.
The verified downward-closure clauses give membership in the
bounded intersection. No additional Choice is used in this
implication.

</details>

## From dense intersections to a common partition

Below each partition, take the open dense family of positive
refinements of its pieces. Intersect these families. Under the
second condition this remains dense, so the explicit Axiom of
Choice supplies a partition inside the intersection by Zorn's
lemma. Each of its pieces lies below a piece of every original
partition. It is therefore their common refinement.

<details class="proof" markdown="1">
<summary>Proof of Lemma 7.16, dense intersections imply common refinements</summary>

The downward families are formed by an internal index graph;
their open density was already proved from the maximality
criterion for partitions. A partition inside their dense
intersection exists by the verified maximal-antichain theorem.
Membership in each downward family supplies exactly the
witness required for refinement. This is the sole use of
Choice in this implication.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, kappa-distributivity, equation (7.28), p.85.
**Definition:** Every internal row family on the index set satisfies the product-of-sums equals sum-of-products identity.
**Rationale:** Makes the full infinite distributive law an additional property of the algebra.
**Formalization:** Families are actual functions into power B and branches are actual indexed choice graphs; I may be a cardinal or any set. -/
def IsKappaDistributiveBooleanAlgebra
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I : V) : Prop :=
  ∀ F, IsFunctionFrom F I (power B) →
    booleanProductOfSums hB I F = booleanSumOfProducts hB I F

/-- **Source:** Jech, Chapter 7, Lemma 7.16(ii), p.85.
**Definition:** Every internal indexed family of open dense subsets has open dense bounded intersection.
**Rationale:** Simultaneous refinement remains possible through all the indexed requirements.
**Formalization:** The empty intersection is explicitly bounded by the positive carrier. -/
def HasBooleanDenseIntersections
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I : V) : Prop :=
  ∀ F, IsFunctionFrom F I (power B) →
    (∀ i, i ∈ˢ I → IsOpenDenseBooleanSubset hB (value F i)) →
    IsOpenDenseBooleanSubset hB (familyInter (booleanPositive B zero) (image (value F) I))

/-- **Source:** Jech, Chapter 7, Lemma 7.16(iii), p.85.
**Definition:** Every internal indexed family of partitions has a partition refining each one.
**Rationale:** All the partitions admit a simultaneous compatible division of the unit.
**Formalization:** Both the input family and the resulting partition are actual internal sets and graphs. -/
def HasBooleanCommonRefinements
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I : V) : Prop :=
  ∀ F, IsFunctionFrom F I (power B) →
    (∀ i, i ∈ˢ I → IsBooleanPartition hB (value F i) one) →
    ∃ W, IsBooleanPartition hB W one ∧ ∀ i, i ∈ˢ I → BooleanRefines hB W (value F i)

/-- **Source:** Jech, Chapter 7, openness of the dense intersection, Lemma 7.16(i–ii), p.85.
**Statement:** The bounded intersection of any indexed family of positive downward cuts is a cut.
**Proof:** Apply the verified arbitrary cut-intersection theorem to the actual image family.
**Formalization:** Does not assert density until a distributivity hypothesis is used. -/
theorem boolean_indexed_intersection_isCut {I F : V}
    (hF : ∀ i, i ∈ˢ I → IsBooleanCut hB (value F i)) :
    IsBooleanCut hB (familyInter (booleanPositive B zero) (image (value F) I)) := by
  apply booleanCut_familyInter
  intro D hD
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
  exact hF i hi

/-- **Source:** Jech, Chapter 7, Lemma 7.16(i) implies (ii), p.85.
**Statement:** Indexed Boolean distributivity implies that every indexed intersection of open dense subsets remains open dense.
**Proof:** Meet all rows with a given positive element, use distributivity to extract a nonzero branch product, and use downward closure in every row.
**Formalization:** The proof treats the empty index set separately and constructs an actual branch graph.
**Axiom note:** This implication needs no additional internal Choice premise. -/
theorem IsKappaDistributiveBooleanAlgebra.denseIntersections
    (hc : IsCompleteBooleanAlgebra hB) {I : V} (hdis : IsKappaDistributiveBooleanAlgebra hB I) :
    HasBooleanDenseIntersections hB I := by
  classical
  intro F hF hD
  refine ⟨boolean_indexed_intersection_isCut (fun i hi => (hD i hi).1), ?_, ?_⟩
  · intro x hx
    exact (mem_booleanPositive.mp (mem_familyInter.mp hx).1).1
  · intro u hu hune
    by_cases hIe : I = empty
    · refine ⟨u, mem_familyInter.mpr ⟨mem_booleanPositive.mpr ⟨hu, hune⟩, ?_⟩,
        hune, hB.le_refl hu⟩
      intro D hDm
      obtain ⟨i, hi, _⟩ := mem_image.mp hDm
      exact (not_mem_empty i (hIe ▸ hi)).elim
    obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hIe
    let G := graph I (fun i => image (fun x => meet u x) (value F i))
    have hG : IsFunctionFrom G I (power B) := by
      apply graph_isFunctionFrom
      intro i hi
      apply mem_power.mpr
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact hB.meet_closed hu (booleanRow_subset hF hi x hx)
    have hGval : ∀ i, i ∈ˢ I → value G i = image (fun x => meet u x) (value F i) :=
      fun i hi => value_graph_on _ _ hi
    have hsums : ∀ i, i ∈ˢ I → booleanSum hB (value G i) = u := by
      intro i hi
      rw [hGval i hi]
      exact ((hD i hi).2.meet_supremum hu).sum_eq
    have hL : booleanProductOfSums hB I G = u := by
      apply (booleanProductOfSums_spec hc hG).unique
      refine ⟨booleanRowSums_subset hc hG, hu, ?_, ?_⟩
      · intro s hs
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
        rw [hsums i hi]
        exact hB.le_refl hu
      · intro b _hb hbound
        have hh := hbound (booleanSum hB (value G i₀)) (mem_image.mpr ⟨i₀, hi₀, rfl⟩)
        simpa only [hsums i₀ hi₀] using hh
    have hR := booleanSumOfProducts_spec hc hG
    have hRu : booleanSumOfProducts hB I G = u := (hdis G hG).symm.trans hL
    obtain ⟨p, hp, hpne⟩ := hR.exists_ne_zero (fun he => hune (hRu.symm.trans he))
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hp
    have hfun := booleanSelection_function hG hf
    have hprod := booleanProduct_spec (hc _ hfun.2.2).2
    have hpU : BooleanLE zero meet neg (booleanProduct hB (ran f)) u := by
      have hh := hR.2.2.1 _ (mem_image.mpr ⟨f, hf, rfl⟩)
      simpa only [hRu] using hh
    refine ⟨booleanProduct hB (ran f), ?_, hpne, hpU⟩
    refine mem_familyInter.mpr ⟨mem_booleanPositive.mpr ⟨hprod.2.1, hpne⟩, ?_⟩
    intro D hDm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hDm
    have hfi := (mem_indexedProduct.mp hf).2.2 i hi
    rw [hGval i hi] at hfi
    obtain ⟨d, hd, he⟩ := mem_image.mp hfi
    have hdB := (hD i hi).2.1 d hd
    have hpf := hprod.2.2.1 _ (value_mem_ran hfun.1 (hfun.2.1.symm ▸ hi))
    have hpd : BooleanLE zero meet neg (booleanProduct hB (ran f)) d := by
      rw [he] at hpf
      exact hB.le_trans hprod.2.1 (hB.meet_closed hu hdB) hdB hpf (hB.meet_le_right hu hdB)
    exact (hD i hi).1.2 _ (mem_booleanPositive.mpr ⟨hprod.2.1, hpne⟩) d hd hpd

/-- **Source:** Jech, Chapter 7, Lemma 7.16(ii) implies (iii), p.85.
**Statement:** The dense-intersection property implies common refining partitions under AC.
**Proof:** Intersect the open dense families below the input partitions and take a partition inside that dense intersection.
**Formalization:** Builds the indexed downward-family graph and the actual common partition.
**Axiom note:** AC is explicit and used for the maximal antichain inside the dense intersection. -/
theorem HasBooleanDenseIntersections.commonRefinements (hAC : AxiomOfChoice V)
    {I : V} (hdense : HasBooleanDenseIntersections hB I) : HasBooleanCommonRefinements hB I := by
  intro F hF hparts
  let G := graph I (fun i => booleanFamilyDownward hB (value F i))
  have hG : IsFunctionFrom G I (power B) := by
    apply graph_isFunctionFrom
    intro i _hi
    apply mem_power.mpr
    intro x hx
    exact (mem_booleanPositive.mp (mem_sep.mp hx).1).1
  have hGval : ∀ i, i ∈ˢ I → value G i = booleanFamilyDownward hB (value F i) :=
    fun i hi => value_graph_on _ _ hi
  have hGD : ∀ i, i ∈ˢ I → IsOpenDenseBooleanSubset hB (value G i) := by
    intro i hi
    rw [hGval i hi]
    exact (hparts i hi).downward_openDense
  have hD := hdense G hG hGD
  obtain ⟨W, hW, hWD⟩ := denseBooleanSubset_contains_partition hAC hD.2
  refine ⟨W, hW, ?_⟩
  intro i hi w hw
  have hh := (mem_familyInter.mp (hWD w hw)).2 (value G i) (mem_image.mpr ⟨i, hi, rfl⟩)
  rw [hGval i hi] at hh
  exact (mem_sep.mp hh).2

end Jech.Chapter07
