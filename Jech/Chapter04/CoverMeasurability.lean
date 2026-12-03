import Jech.Chapter04.Caratheodory

/-!
# Measurability from splitting the cover generators

The abstract extension theorem has produced a complete measure from
each constructed outer measure. To identify its measurable sets, it
is enough to understand what a proposed measurable set does to the
cover generators.

Suppose splitting any coded generator into its part in $A$ and its
part outside $A$ gives two outer values whose sum is at most the
generator's assigned cost. Apply that assertion to each term of any
cover of a test set. The inside and outside intersections are covered
by the corresponding split generators. Countable subadditivity bounds
their outer values by the two resulting series. Add those series and
use the termwise splitting-cost bound. The sum of the two test-piece
values is therefore at most the cost of every cover of the test set,
and hence at most its outer value. This is exactly the missing half
of the Carathéodory splitting equality.

<details class="proof" markdown="1">
<summary>Proof of the generator criterion</summary>

Fix a carrier test set and one of its code covers. Form two actual
omega-sequences of subsets by intersecting each coded set with the
proposed measurable set and by taking its difference. Their unions
cover the two test pieces. Monotonicity and countable subadditivity
give bounds by their measure-value series. The sum of those series
is the series of their termwise sums. Each summand is at most its
original code cost by hypothesis, so the total is bounded by the
original cover cost. Infimum greatestness now gives the splitting
inequality for the test set, and the general criterion proves
measurability. All transformations of covers are explicitly given;
this step makes no further countable selections.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, one-generator upper bounds for
Lebesgue intervals and product cylinders, pp. 42, 44.
**Statement:** In the presence of a zero-cost padding code, the outer
value of a coded generator is at most its assigned cost.
**Proof:** Put that generator at index zero and the padding code at
every later index; its cost sequence has exactly one nonzero position.
**Formalization:** Constructs and checks the actual infinite cover graph. -/
theorem coverOuterValue_le_generator {U c C z z0 : V}
    (hc : IsFunctionFrom c C ennrealSet) (hz : z ∈ˢ C)
    (hz0 : z0 ∈ˢ C) (hzero : value c z0 = realZero) :
    coverOuterValue U c C (value U z) ⊆ˢ value c z := by
  classical
  let f : V := graph omega (fun n => if n = empty then z else z0)
  have hf : IsFunctionFrom f omega C := by
    apply graph_isFunctionFrom
    intro n _
    split
    · exact hz
    · exact hz0
  have hcover : f ∈ˢ outerCovers U C (value U z) := by
    apply mem_outerCovers.mpr
    refine ⟨hf, ?_⟩
    intro x hx
    apply mem_coverUnion.mpr
    refine ⟨empty, empty_mem_omega, ?_⟩
    have hv : value f empty = z := by
      change value (graph omega (fun n => if n = empty then z else z0)) empty = z
      rw [value_graph_on _ _ empty_mem_omega, ite_eq_left rfl]
    rw [hv]
    exact hx
  have hcost : coverCost c f = value c z := by
    have hval := function_value_mem hc hz
    have he : coverCost c f = ennSum (ennSpike empty (value c z)) := by
      apply ennSum_congr (graph_isFunctionFrom (fun _ hn => function_value_mem hc (function_value_mem hf hn)))
        (ennSpike_function hval empty)
      intro n hn
      rw [value_graph_on _ _ hn]
      have hvf : value f n = (if n = empty then z else z0) := value_graph_on _ _ hn
      have hvs : value (ennSpike empty (value c z)) n =
          (if n = empty then value c z else realZero) := value_graph_on _ _ hn
      rw [hvf, hvs]
      by_cases he : n = empty
      · rw [ite_eq_left he, ite_eq_left he]
      · rw [ite_eq_right he, ite_eq_right he, hzero]
    rw [he, ennSum_spike hval empty_mem_omega]
  have h := coverOuterValue_le_cover hc hcover
  rw [hcost] at h
  exact h

/-- **Source:** Jech, Chapter 4, measurability of the generators in
Lebesgue and product probability, pp. 42, 44.
**Statement:** For the actual cover outer measure, a carrier subset
is measurable if splitting each coded generator gives inside and
outside outer values whose sum is at most the assigned code cost.
**Proof:** Split every member of any cover, apply countable subadditivity
to the two resulting actual sequences, add the series, and take the
infimum over all original covers.
**Formalization:** This is a proved sufficient criterion, with the
example-specific splitting estimate left as an explicit premise.
**Axiom note:** No further Choice is used beyond whatever explicit
hypothesis supplied the constructed outer-measure theorem. -/
theorem cover_measurable_of_generator_split {U c C X A : V}
    (hU : IsFunctionFrom U C (power X)) (hc : IsFunctionFrom c C ennrealSet)
    (hm : IsOuterMeasure (coverOuterMeasure U c C X) X) (hA : A ⊆ˢ X)
    (hsplit : ∀ z, z ∈ˢ C →
      ennAdd (value (coverOuterMeasure U c C X) (inter (value U z) A))
        (value (coverOuterMeasure U c C X) (diff (value U z) A)) ⊆ˢ value c z) :
    IsCaratheodoryMeasurable (coverOuterMeasure U c C X) X A := by
  let m := coverOuterMeasure U c C X
  apply hm.measurable_of_split_le hA
  intro E hE
  have hinside : inter E A ⊆ˢ X := Subset.trans (inter_subset_left _ _) hE
  have houtside : diff E A ⊆ˢ X := Subset.trans sep_subset hE
  have hv : value (coverOuterMeasure U c C X) E = coverOuterValue U c C E :=
    value_graph_on _ _ (mem_power.mpr hE)
  rw [hv]
  change ennAdd (value m (inter E A)) (value m (diff E A)) ⊆ˢ
    ennInf (image (coverCost c) (outerCovers U C E))
  apply subset_ennInf (ennAdd_mem (hm.value_mem hinside) (hm.value_mem houtside))
  intro b hb
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
  have hcover := mem_outerCovers.mp hf
  let L : V := graph omega (fun n => inter (value U (value f n)) A)
  let R : V := graph omega (fun n => diff (value U (value f n)) A)
  have hbase : ∀ n, n ∈ˢ (omega : V) → value U (value f n) ⊆ˢ X :=
    fun n hn => mem_power.mp (function_value_mem hU (function_value_mem hcover.1 hn))
  have hL : IsFunctionFrom L omega (power X) := graph_isFunctionFrom
    (fun n hn => mem_power.mpr (Subset.trans (inter_subset_left _ _) (hbase n hn)))
  have hR : IsFunctionFrom R omega (power X) := graph_isFunctionFrom
    (fun n hn => mem_power.mpr (Subset.trans sep_subset (hbase n hn)))
  have hLin : inter E A ⊆ˢ sUnion (ran L) := by
    intro x hx
    have hx' := mem_inter.mp hx
    obtain ⟨n, hn, hxU⟩ := mem_coverUnion.mp (hcover.2 x hx'.1)
    have hvL : value L n = inter (value U (value f n)) A := value_graph_on _ _ hn
    exact mem_sUnion.mpr ⟨value L n, value_mem_ran hL.1 (hL.2.1.symm ▸ hn),
      hvL.symm ▸ mem_inter.mpr ⟨hxU, hx'.2⟩⟩
  have hRout : diff E A ⊆ˢ sUnion (ran R) := by
    intro x hx
    have hx' := mem_diff.mp hx
    obtain ⟨n, hn, hxU⟩ := mem_coverUnion.mp (hcover.2 x hx'.1)
    have hvR : value R n = diff (value U (value f n)) A := value_graph_on _ _ hn
    exact mem_sUnion.mpr ⟨value R n, value_mem_ran hR.1 (hR.2.1.symm ▸ hn),
      hvR.symm ▸ mem_diff.mpr ⟨hxU, hx'.2⟩⟩
  have hLB := Subset.trans
    (hm.monotone _ _ hinside (setSequenceUnion_subset hL) hLin) (hm.countable_subadd L hL)
  have hRB := Subset.trans
    (hm.monotone _ _ houtside (setSequenceUnion_subset hR) hRout) (hm.countable_subadd R hR)
  let l : V := graph omega (fun n => value m (value L n))
  let r : V := graph omega (fun n => value m (value R n))
  have hl : IsFunctionFrom l omega ennrealSet := hm.sequence_function hL
  have hr : IsFunctionFrom r omega ennrealSet := hm.sequence_function hR
  have hpair := ennAdd_mono hLB hRB
  change ennAdd (value m (inter E A)) (value m (diff E A)) ⊆ˢ ennAdd (ennSum l) (ennSum r) at hpair
  rw [← ennSum_add hl hr] at hpair
  have hcost : ennSum (ennSequenceAdd l r) ⊆ˢ coverCost c f := by
    apply ennSum_mono (graph_isFunctionFrom (fun _ hn =>
      function_value_mem hc (function_value_mem hcover.1 hn)))
    intro n hn
    have hvS : value (ennSequenceAdd l r) n = ennAdd (value l n) (value r n) := value_graph_on _ _ hn
    have hvl : value l n = value m (value L n) := value_graph_on _ _ hn
    have hvr : value r n = value m (value R n) := value_graph_on _ _ hn
    have hvL : value L n = inter (value U (value f n)) A := value_graph_on _ _ hn
    have hvR : value R n = diff (value U (value f n)) A := value_graph_on _ _ hn
    rw [hvS, hvl, hvr, hvL, hvR, value_graph_on _ _ hn]
    exact hsplit _ (function_value_mem hcover.1 hn)
  exact Subset.trans hpair hcost

/-!
A countable basis gives the final bridge from basic measurable sets
to all open sets. Each open set is the union of the basis members
contained in it. That subfamily is still at most countable, so the
already proved sigma-algebra closure applies. This observation will
be used for rational real intervals and binary cylinders alike.
-/

/-- **Source:** Jech, Chapter 4, Borel measurability from countable
interval and cylinder bases, pp. 40–44.
**Statement:** A sigma-algebra containing an at most countable basis
contains every open set of the corresponding topology.
**Proof:** Express an open set as the union of the basis members
included in it, and apply countable-family union closure.
**Formalization:** The basis subfamily is an actual separated set;
no family of pointwise neighborhood choices is selected. -/
theorem IsSigmaAlgebra.contains_opens_of_countable_basis {M X T B : V}
    (hM : IsSigmaAlgebra M X) (hB : IsBasisOn B T X)
    (hcount : AtMostCountable B) (hBM : B ⊆ˢ M) : T ⊆ˢ M := by
  intro U hU
  let C := sep B (fun W => W ⊆ˢ U)
  have hC : C ⊆ˢ M := fun W hW => hBM W (mem_sep.mp hW).1
  have h := hM.atMostCountable_union_mem (atMostCountable_subset hcount (show C ⊆ˢ B from sep_subset)) hC
  have he : sUnion C = U := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hx
      exact (mem_sep.mp hW).2 x hxW
    · intro hx
      obtain ⟨W, hW, hxW, hWU⟩ := hB.2.2 U hU x hx
      exact mem_sUnion.mpr ⟨W, mem_sep.mpr ⟨hW, hWU⟩, hxW⟩
  exact he ▸ h

end Jech.Chapter04
