import Jech.Chapter04.MeasureOperations
import Jech.Chapter04.CoverMeasurability
import Jech.Chapter04.CantorCoverWeights

/-!
# The fair binary probability measure

## From cylinder costs to an actual measure

A binary prefix of length $n$ specifies $n$ independent binary
decisions, so its cylinder should have probability $2^{-n}$.
The preceding covering theorem proves that this number is already
forced by the cover-infimum construction: no countable cylinder
cover can have smaller total cost, and the cylinder covers itself.

We now form the actual outer-measure graph from those covers. The
empty-set padding code has cost zero, whereas the empty prefix has
cost one and describes the whole space. This distinction makes both
zero padding and probability normalization precise.

CountableChoice is used exactly in the earlier countable
subadditivity theorem, to select near-optimal covers simultaneously.
The cylinder calibration, finite splitting, and subsequent measure
transfer require no additional choice principle.

<details class="proof" markdown="1">
<summary>Exact cylinder values</summary>

The one-generator cover bounds a cylinder's outer value above by
its weight. Conversely, any countable cover has a finite prefix
cover by compactness of that cylinder. The finite covering estimate
bounds this prefix's cost below by the cylinder weight; the full
nonnegative series is at least its prefix sum. Every cover therefore
costs at least the assigned weight, so the infimum of the costs does
as well. The two bounds prove equality, including the empty prefix.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, probability construction underlying
equation (4.10), p.44. **Definition:** The interpretation graph sends
each tagged cover code to its binary cylinder or to the empty set.
**Rationale:** The outer-cover construction consumes actual graphs.
**Formalization:** Its exact domain is the bounded cover-code carrier. -/
noncomputable def cantorCoverSets : V := graph cantorCoverCodes cantorCoverSet

/-- **Source:** Jech, Chapter 4, probability construction, p.44.
**Definition:** The cost graph assigns each permitted cover code its
fair binary weight, with zero at the empty-set code.
**Rationale:** These are the costs summed by the actual cover graphs.
**Formalization:** The range consists of internal extended nonnegative cuts. -/
noncomputable def cantorCoverCosts : V := graph cantorCoverCodes cantorCoverCost

/-- **Source:** Jech, Chapter 4, coded covers of binary paths, p.44.
**Statement:** The interpretation graph takes cover codes to subsets
of Cantor space.
**Proof:** Use the established typing of each code interpretation.
**Formalization:** Proves the exact domain and power-set range bound. -/
theorem cantorCoverSets_function :
    IsFunctionFrom (cantorCoverSets : V) cantorCoverCodes (power cantorSpace) :=
  graph_isFunctionFrom (fun _ hz => mem_power.mpr (cantorCover_typed hz).1)

/-- **Source:** Jech, Chapter 4, coded probability costs, p.44.
**Statement:** The cost graph is a function into the extended
nonnegative value carrier.
**Proof:** Apply the code-cost typing theorem at every domain member.
**Formalization:** Includes the separate zero-cost padding code. -/
theorem cantorCoverCosts_function :
    IsFunctionFrom (cantorCoverCosts : V) cantorCoverCodes ennrealSet :=
  graph_isFunctionFrom (fun _ hz => (cantorCover_typed hz).2)

/-- **Source:** Jech, Chapter 4, constructing product probability,
p.44. **Definition:** Take the infimum of the costs of countable
binary-cylinder covers of each Cantor-space subset.
**Rationale:** Defines values on every subset before imposing measurability.
**Formalization:** This is an actual power-set-domain graph. -/
noncomputable def cantorOuterMeasure : V :=
  coverOuterMeasure cantorCoverSets cantorCoverCosts cantorCoverCodes cantorSpace

/-- **Source:** Jech, Chapter 4, product outer measure, p.44.
**Statement:** The constructed graph is an outer measure under the
explicit countable-choice premise.
**Proof:** Apply the general cover-infimum theorem with the verified
interpretation graph, cost graph, and zero padding code.
**Formalization:** No measure law is postulated for the binary weights.
**Axiom note:** CountableChoice is used for selecting near-optimal covers. -/
theorem cantorOuter_isOuterMeasure (hCC : CountableChoice V) :
    IsOuterMeasure (cantorOuterMeasure : V) cantorSpace := by
  apply coverOuterMeasure_isOuterMeasure cantorCoverSets_function
    cantorCoverCosts_function hCC cantorCover_empty.1
  rw [cantorCoverCosts, value_graph_on _ _ cantorCover_empty.1, cantorCover_empty.2.2]

private theorem cantorCoverUnion_eq {F : V}
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) :
    coverUnion (cantorCoverSets : V) F =
      sUnion (ran (graph omega (fun i => cantorCoverSet (value F i)))) := by
  rw [coverUnion, ran_graph_eq_image]
  apply congrArg sUnion
  apply image_congr
  intro n hn
  exact value_graph_on _ _ (function_value_mem hF hn)

private theorem cantorCoverCost_eq {F : V}
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) :
    coverCost (cantorCoverCosts : V) F =
      ennSum (graph omega (fun i => cantorCoverCost (value F i))) := by
  apply congrArg ennSum
  apply graph_congr_on
  intro n hn
  exact value_graph_on _ _ (function_value_mem hF hn)

/-- **Source:** Jech, Chapter 4, calibration of the binary product
probability, p.44. **Statement:** The actual cover outer measure of
every binary cylinder is exactly its fair weight.
**Proof:** The one-cylinder cover gives the upper bound; the proved
countable-cover cost inequality gives a lower bound for every cost,
and hence for their infimum.
**Formalization:** The equality holds before the CountableChoice
premise is needed to establish the outer-measure laws. -/
theorem cantorOuter_cylinder {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    value (cantorOuterMeasure : V) (cantorCylinder s) = cantorCylinderWeight s := by
  have hC : cantorCylinder s ⊆ˢ (cantorSpace : V) := sep_subset
  change value (coverOuterMeasure cantorCoverSets cantorCoverCosts cantorCoverCodes cantorSpace)
    (cantorCylinder s) = _
  rw [show value (coverOuterMeasure (cantorCoverSets : V) cantorCoverCosts cantorCoverCodes cantorSpace)
      (cantorCylinder s) = coverOuterValue cantorCoverSets cantorCoverCosts cantorCoverCodes
        (cantorCylinder s) from value_graph_on _ _ (mem_power.mpr hC)]
  apply Subset.antisymm
  · have hz := cantorCover_tag hs
    have hzero : value (cantorCoverCosts : V) empty = realZero := by
      rw [cantorCoverCosts, value_graph_on _ _ cantorCover_empty.1, cantorCover_empty.2.2]
    have h := coverOuterValue_le_generator (U := cantorCoverSets)
      cantorCoverCosts_function hz.1 cantorCover_empty.1 hzero
    rw [show value (cantorCoverSets : V) (kpair (vsucc empty) s) = cantorCylinder s from
      (value_graph_on _ _ hz.1).trans hz.2.1,
      show value (cantorCoverCosts : V) (kpair (vsucc empty) s) = cantorCylinderWeight s from
      (value_graph_on _ _ hz.1).trans hz.2.2] at h
    exact h
  · apply subset_ennInf (cantorCylinderWeight_mem s)
    intro c hc
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hc
    obtain ⟨hFfun, hcover⟩ := mem_outerCovers.mp hF
    rw [cantorCoverUnion_eq hFfun] at hcover
    rw [cantorCoverCost_eq hFfun]
    exact cantor_countable_cover_weight hs hFfun hcover

/-!
## Why every cylinder is measurable

Two finite prefixes that can occur on one path are comparable.
Consequently two cylinders are nested or disjoint. To split a
covering cylinder by a fixed prefix, there are two immediate cases:
the covering cylinder is wholly inside, or it is disjoint. The only
remaining case is that the fixed cylinder lies inside the covering
one.

In that case remove the fixed prefix's final bit. The parent cylinder
splits into the chosen child and its sibling, and their weights add
to the parent's weight. Induction on the prefix length accounts for
the outside part one sibling at a time. Thus splitting any cover
generator costs at most its assigned weight. The general generator
criterion then proves Caratheodory measurability of the fixed
cylinder. A countable cylinder basis gives measurability of every
open set and hence of every Borel set.

<details class="proof" markdown="1">
<summary>Induction through the binary prefix</summary>

The empty prefix is the whole space, so splitting by it loses no
mass. Suppose the splitting bound holds for a parent prefix, and
consider one of its children. A covering cylinder that contains
this child either equals it, or already contains the parent. In the
second case, its part outside the child is contained in the sibling
together with its part outside the parent. Outer subadditivity and
the exact child-weight identity reduce the desired estimate to the
parent estimate. Incomparable prefixes give disjoint cylinders.
The induction is on actual finite sequence graphs: restriction
removes the final coordinate and appending its original value
recovers the graph.

</details>
-/

private theorem binaryPrefix_induction (P : V → Prop) (h0 : P empty)
    (hstep : ∀ s, s ∈ˢ finiteSequences (vnat 2 : V) → P s →
      ∀ a, a ∈ˢ (vnat 2 : V) → P (sequenceAppend s (dom s) a))
    {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) : P s := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hs
  have h : ∀ n, n ∈ˢ (omega : V) → ∀ s, IsFunctionFrom s n (vnat 2 : V) → P s := by
    intro n hn
    apply natural_induction (fun n => ∀ s, IsFunctionFrom s n (vnat 2 : V) → P s) ?_ ?_ hn
    · intro s hsf
      have he : s = empty := eq_empty_iff.mpr (by
        intro z hz
        obtain ⟨i, j, rfl⟩ := hsf.1.1 z hz
        have hi : i ∈ˢ dom s := mem_dom.mpr ⟨j, hz⟩
        rw [hsf.2.1] at hi
        exact not_mem_empty _ hi)
      exact he.symm ▸ h0
    · intro n hn ih s hsf
      let p := restrict s n
      have hnD : n ⊆ˢ dom s := hsf.2.1.symm ▸
        (show n ⊆ˢ vsucc n from fun _ hx => mem_vsucc.mpr (Or.inl hx))
      have hp : IsFunctionFrom p n (vnat 2 : V) :=
        ⟨restrict_isFunction hsf.1 n, dom_restrict_eq_of_subset hnD,
          Subset.trans (ran_mono (restrict_subset s n)) hsf.2.2⟩
      have hpfin : p ∈ˢ finiteSequences (vnat 2 : V) := mem_finiteSequences.mpr ⟨n, hn, hp⟩
      have ha : value s n ∈ˢ (vnat 2 : V) := function_value_mem hsf (self_mem_vsucc n)
      have he : sequenceAppend p (dom p) (value s n) = s := by
        rw [hp.2.1]
        apply ext
        intro z
        constructor
        · intro hz
          rcases mem_binUnion.mp hz with hz | hz
          · exact restrict_subset s n z hz
          · rw [mem_sing.mp hz]
            exact pair_value_mem hsf.1 (hsf.2.1.symm ▸ self_mem_vsucc n)
        · intro hz
          obtain ⟨i, j, rfl⟩ := hsf.1.1 z hz
          have hi : i ∈ˢ vsucc n := hsf.2.1 ▸ mem_dom.mpr ⟨j, hz⟩
          rcases mem_vsucc.mp hi with hi | hi
          · exact mem_binUnion.mpr (Or.inl (kpair_mem_restrict.mpr ⟨hz, hi⟩))
          · subst i
            have hj := value_eq_of_pair hsf.1 hz
            exact mem_binUnion.mpr (Or.inr (mem_sing.mpr (congrArg (kpair n) hj.symm)))
      exact he ▸ hstep p hpfin (ih p hp) (value s n) ha
  exact h n hn s hf

private theorem cylinder_inter_of_prefix {s t : V} (hst : s ⊆ˢ t) :
    inter (cantorCylinder s) (cantorCylinder t) = cantorCylinder t := by
  apply ext
  intro f
  exact ⟨fun h => (mem_inter.mp h).2,
    fun h => mem_inter.mpr ⟨cantorCylinder_antitone hst f h, h⟩⟩

private theorem outer_split_of_subset {m X A B : V} (hm : IsOuterMeasure m X)
    (hA : A ⊆ˢ X) (hAB : A ⊆ˢ B) :
    ennAdd (value m (inter A B)) (value m (diff A B)) = value m A := by
  have hi : inter A B = A := ext (fun _ =>
    ⟨fun h => (mem_inter.mp h).1, fun h => mem_inter.mpr ⟨h, hAB _ h⟩⟩)
  have hd : diff A B = empty := eq_empty_iff.mpr (fun x hx =>
    (mem_diff.mp hx).2 (hAB x (mem_diff.mp hx).1))
  rw [hi, hd, hm.empty_eq, ennAdd_zero (hm.value_mem hA)]

private theorem outer_split_of_disjoint {m X A B : V} (hm : IsOuterMeasure m X)
    (hA : A ⊆ˢ X) (hAB : DisjointSets A B) :
    ennAdd (value m (inter A B)) (value m (diff A B)) = value m A := by
  have hi : inter A B = empty := eq_empty_iff.mpr (fun x hx =>
    hAB x (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  have hd : diff A B = A := ext (fun x =>
    ⟨fun h => (mem_diff.mp h).1, fun h => mem_diff.mpr ⟨h, hAB x h⟩⟩)
  rw [hi, hd, hm.empty_eq, ennZero_add (hm.value_mem hA)]

private theorem binaryPrefix_below_append_parent {t p a : V}
    (ht : t ∈ˢ finiteSequences (vnat 2 : V)) (hp : p ∈ˢ finiteSequences (vnat 2 : V))
    (ha : a ∈ˢ (vnat 2 : V)) (htc : t ⊆ˢ sequenceAppend p (dom p) a)
    (hct : ¬ sequenceAppend p (dom p) a ⊆ˢ t) : t ⊆ˢ p := by
  have hc := binarySequence_append hp ha
  obtain ⟨_, _, hcf⟩ := mem_finiteSequences.mp hc
  have hpc : p ⊆ˢ sequenceAppend p (dom p) a :=
    fun _ hx => mem_binUnion.mpr (Or.inl hx)
  rcases finiteSequences_comparable_in_extension
    (binarySequences_subset_natural _ ht) (binarySequences_subset_natural _ hp)
    hcf.1 htc hpc with htp | hpt
  · exact htp
  · intro z hz
    rcases mem_binUnion.mp (htc z hz) with hzp | hznew
    · exact hzp
    · apply False.elim
      apply hct
      intro w hw
      rcases mem_binUnion.mp hw with hwp | hwnew
      · exact hpt w hwp
      · have he : w = z := (mem_sing.mp hwnew).trans (mem_sing.mp hznew).symm
        exact he.symm ▸ hz

private def CylinderSplitBound (m s : V) : Prop :=
  ∀ t, t ∈ˢ finiteSequences (vnat 2 : V) →
    ennAdd (value m (inter (cantorCylinder t) (cantorCylinder s)))
      (value m (diff (cantorCylinder t) (cantorCylinder s))) ⊆ˢ cantorCylinderWeight t

private theorem cylinder_child_split {m p a b : V}
    (hm : IsOuterMeasure m cantorSpace)
    (hexact : ∀ s, s ∈ˢ finiteSequences (vnat 2 : V) →
      value m (cantorCylinder s) = cantorCylinderWeight s)
    (hp : p ∈ˢ finiteSequences (vnat 2 : V))
    (ha : a ∈ˢ (vnat 2 : V)) (hb : b ∈ˢ (vnat 2 : V))
    (hpartition : cantorCylinder p =
      binUnion (cantorCylinder (sequenceAppend p (dom p) a))
        (cantorCylinder (sequenceAppend p (dom p) b)))
    (hweight : ennAdd (cantorCylinderWeight (sequenceAppend p (dom p) a))
      (cantorCylinderWeight (sequenceAppend p (dom p) b)) = cantorCylinderWeight p)
    (hparent : CylinderSplitBound m p) :
    CylinderSplitBound m (sequenceAppend p (dom p) a) := by
  classical
  have hca := binarySequence_append hp ha
  have hcb := binarySequence_append hp hb
  intro t ht
  have hTX : cantorCylinder t ⊆ˢ (cantorSpace : V) := sep_subset
  by_cases hct : sequenceAppend p (dom p) a ⊆ˢ t
  · rw [outer_split_of_subset hm hTX (cantorCylinder_antitone hct), hexact t ht]
    exact Subset.refl _
  by_cases htc : t ⊆ˢ sequenceAppend p (dom p) a
  · have htp := binaryPrefix_below_append_parent ht hp ha htc hct
    have hBX : cantorCylinder (sequenceAppend p (dom p) b) ⊆ˢ (cantorSpace : V) := sep_subset
    have hDX : diff (cantorCylinder t) (cantorCylinder p) ⊆ˢ (cantorSpace : V) :=
      fun _ hx => hTX _ (mem_diff.mp hx).1
    have hDX' : diff (cantorCylinder t) (cantorCylinder (sequenceAppend p (dom p) a))
        ⊆ˢ (cantorSpace : V) := fun _ hx => hTX _ (mem_diff.mp hx).1
    have hdiff : diff (cantorCylinder t) (cantorCylinder (sequenceAppend p (dom p) a))
        ⊆ˢ binUnion (cantorCylinder (sequenceAppend p (dom p) b))
          (diff (cantorCylinder t) (cantorCylinder p)) := by
      intro f hf
      obtain ⟨hfT, hfA⟩ := mem_diff.mp hf
      by_cases hfP : f ∈ˢ cantorCylinder p
      · rw [hpartition] at hfP
        rcases mem_binUnion.mp hfP with hfP | hfP
        · exact (hfA hfP).elim
        · exact mem_binUnion.mpr (Or.inl hfP)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hfT, hfP⟩))
    have hUnionX : binUnion (cantorCylinder (sequenceAppend p (dom p) b))
        (diff (cantorCylinder t) (cantorCylinder p)) ⊆ˢ (cantorSpace : V) :=
      fun f hf => (mem_binUnion.mp hf).elim (hBX f) (hDX f)
    have hbound := Subset.trans (hm.monotone _ _ hDX' hUnionX hdiff)
      (hm.binary_subadd hBX hDX)
    have hsum := ennAdd_mono
      (Subset.refl (value m (cantorCylinder (sequenceAppend p (dom p) a)))) hbound
    have hweights :
        ennAdd (value m (cantorCylinder (sequenceAppend p (dom p) a)))
          (value m (cantorCylinder (sequenceAppend p (dom p) b))) =
            value m (cantorCylinder p) := by
      rw [hexact _ hca, hexact _ hcb, hexact _ hp]
      exact hweight
    rw [← ennAdd_assoc, hweights] at hsum
    have hpar := hparent t ht
    rw [cylinder_inter_of_prefix htp] at hpar
    rw [cylinder_inter_of_prefix htc]
    exact Subset.trans hsum hpar
  · have hdis : DisjointSets (cantorCylinder t)
        (cantorCylinder (sequenceAppend p (dom p) a)) := by
      intro f hfT hfA
      have htF := (mem_cantorCylinder.mp hfT).2
      have haF := (mem_cantorCylinder.mp hfA).2
      have hf := (mem_cantorSpace.mp (mem_cantorCylinder.mp hfT).1).1
      rcases finiteSequences_comparable_in_extension
        (binarySequences_subset_natural _ ht) (binarySequences_subset_natural _ hca)
        hf htF haF with h | h
      · exact htc h
      · exact hct h
    rw [outer_split_of_disjoint hm hTX hdis, hexact t ht]
    exact Subset.refl _

private theorem cylinder_split_bound {m s : V}
    (hm : IsOuterMeasure m cantorSpace)
    (hexact : ∀ s, s ∈ˢ finiteSequences (vnat 2 : V) →
      value m (cantorCylinder s) = cantorCylinderWeight s)
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) : CylinderSplitBound m s := by
  apply binaryPrefix_induction (CylinderSplitBound m) ?_ ?_ hs
  · intro t ht
    have hTX : cantorCylinder t ⊆ˢ (cantorSpace : V) := sep_subset
    rw [cantorCylinder_empty, outer_split_of_subset hm hTX hTX, hexact t ht]
    exact Subset.refl _
  · intro p hp ih a ha
    rcases mem_two_iff.mp ha with rfl | rfl
    · exact cylinder_child_split hm hexact hp (mem_two_iff.mpr (Or.inl rfl))
        (mem_two_iff.mpr (Or.inr rfl)) (cantorCylinder_children hp)
        (cantorCylinderWeight_children hp) ih
    · have hpart : cantorCylinder p =
          binUnion (cantorCylinder (sequenceAppend p (dom p) (vsucc empty)))
            (cantorCylinder (sequenceAppend p (dom p) empty)) := by
        rw [cantorCylinder_children hp]
        apply ext
        intro f
        simp only [mem_binUnion, or_comm]
      have hw : ennAdd (cantorCylinderWeight (sequenceAppend p (dom p) (vsucc empty)))
          (cantorCylinderWeight (sequenceAppend p (dom p) empty)) = cantorCylinderWeight p := by
        rw [ennAdd_comm]
        exact cantorCylinderWeight_children hp
      exact cylinder_child_split hm hexact hp (mem_two_iff.mpr (Or.inr rfl))
        (mem_two_iff.mpr (Or.inl rfl)) hpart hw ih

/-- **Source:** Jech, Chapter 4, measurable cylinders in the product
probability, p.44. **Statement:** Every finite binary cylinder is
Caratheodory measurable for the constructed outer measure.
**Proof:** Induct on the fixed prefix to split every covering cylinder
within its exact weight, then apply the cover-generator criterion.
**Formalization:** The proof supplies the splitting estimate; neither
measurability nor additivity of cylinder weights is assumed as an axiom. -/
theorem cantor_cylinder_measurable (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    IsCaratheodoryMeasurable (cantorOuterMeasure : V) cantorSpace (cantorCylinder s) := by
  have hm := cantorOuter_isOuterMeasure hCC
  apply cover_measurable_of_generator_split cantorCoverSets_function cantorCoverCosts_function
    hm (show cantorCylinder s ⊆ˢ (cantorSpace : V) from sep_subset)
  intro z hz
  rw [cantorCoverSets, value_graph_on _ _ hz, cantorCoverCosts, value_graph_on _ _ hz]
  change ennAdd (value (cantorOuterMeasure : V) (inter (cantorCoverSet z) (cantorCylinder s)))
    (value cantorOuterMeasure (diff (cantorCoverSet z) (cantorCylinder s))) ⊆ˢ cantorCoverCost z
  rcases mem_cantorCoverCodes.mp hz with rfl | ⟨t, ht, rfl⟩
  · have hi : inter (empty : V) (cantorCylinder s) = empty :=
      eq_empty_iff.mpr (fun _ hx => not_mem_empty _ (mem_inter.mp hx).1)
    have hd : diff (empty : V) (cantorCylinder s) = empty :=
      eq_empty_iff.mpr (fun _ hx => not_mem_empty _ (mem_diff.mp hx).1)
    rw [cantorCover_empty.2.1, cantorCover_empty.2.2, hi, hd, hm.empty_eq,
      ennAdd_zero realZero_mem_ennrealSet]
    exact Subset.refl _
  · rw [(cantorCover_tag ht).2.1, (cantorCover_tag ht).2.2]
    exact cylinder_split_bound hm (fun _ h => cantorOuter_cylinder h) hs t ht

/-!
## The measurable family and normalization

The measure now has a concrete domain: all subsets of Cantor space
that pass the Caratheodory splitting test. This family is a
sigma-algebra and contains every cylinder. Because the cylinder
basis is countable, every open set is a countable union of members
of this family. It follows that every Borel set is measurable.

Restricting the outer-measure graph to this family produces a
countably additive **complete probability measure**. Completeness
means that every subset of a zero-measure set is measurable. The
whole space has measure one because it is the cylinder of the
empty prefix. These conclusions include the actual family and
function graph; the construction has not merely assigned masses
to a collection of basic neighborhoods.
-/

/-- **Source:** Jech, Chapter 4, measurable sets for product probability,
p.44. **Definition:** The measurable family consists of all Cantor-space
subsets passing the outer-measure splitting test.
**Rationale:** This is the complete domain naturally supplied by the
cover construction. **Formalization:** It is a separated subset of the
actual power set. -/
noncomputable def cantorMeasurableSets : V :=
  caratheodorySets cantorOuterMeasure cantorSpace

/-- **Source:** Jech, Chapter 4, the binary probability underlying
equation (4.10), p.44. **Definition:** Restrict the constructed outer
graph to its Caratheodory measurable family.
**Rationale:** On this domain the established splitting test yields
countable additivity. **Formalization:** The result is an internal
function graph, not an external real-valued assignment. -/
noncomputable def cantorMeasure : V :=
  caratheodoryMeasure cantorOuterMeasure cantorSpace

/-- **Source:** Jech, Chapter 4, product-measurable sigma-algebra,
p.44. **Statement:** The defined measurable family is a sigma-algebra.
**Proof:** Apply the Caratheodory theorem to the proved outer measure.
**Formalization:** Countable unions are internal omega-sequence unions.
**Axiom note:** The cover outer-measure laws use CountableChoice. -/
theorem cantor_measurable_sigmaAlgebra (hCC : CountableChoice V) :
    IsSigmaAlgebra (cantorMeasurableSets : V) cantorSpace :=
  caratheodory_sigmaAlgebra (cantorOuter_isOuterMeasure hCC)

/-- **Source:** Jech, Chapter 4, open-set measurability for binary
probability, p.44. **Statement:** Every open Cantor-space set belongs
to the constructed measurable family.
**Proof:** Every cylinder passes the splitting test, and the cylinder
basis is at most countable. **Formalization:** The union of all basis
members contained in an open set avoids selecting neighborhoods. -/
theorem cantor_open_measurable (hCC : CountableChoice V) :
    (cantorTopology : V) ⊆ˢ cantorMeasurableSets := by
  apply (cantor_measurable_sigmaAlgebra hCC).contains_opens_of_countable_basis
    cantor_isBasis (atMostCountable_image binarySequences_atMostCountable cantorCylinder)
  intro U hU
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hU
  exact mem_caratheodorySets.mpr (cantor_cylinder_measurable hCC hs)

/-- **Source:** Jech, Chapter 4, Borel product probability, p.44.
**Statement:** Every Borel subset of Cantor space is measurable.
**Proof:** The constructed sigma-algebra contains all open sets, so
Borel minimality applies. **Formalization:** The inclusion is between
the actual internal Borel and measurable families. -/
theorem cantor_borel_measurable (hCC : CountableChoice V) :
    borelSets (cantorTopology : V) cantorSpace ⊆ˢ cantorMeasurableSets :=
  borel_minimal (cantor_measurable_sigmaAlgebra hCC) (cantor_open_measurable hCC)

/-- **Source:** Jech, Chapter 4, complete binary probability, p.44.
**Statement:** The defined graph is a complete measure on the defined
measurable family. **Proof:** Apply the complete Caratheodory measure
theorem to the constructed outer measure.
**Formalization:** Completeness quantifies over all internal subsets
of null measurable sets. **Axiom note:** CountableChoice is explicit. -/
theorem cantor_complete_measure (hCC : CountableChoice V) :
    IsCompleteMeasureOn (cantorMeasure : V) cantorMeasurableSets cantorSpace :=
  caratheodoryMeasure_complete (cantorOuter_isOuterMeasure hCC)

/-- **Source:** Jech, Chapter 4, exact binary cylinder probabilities,
p.44. **Statement:** Each finite-prefix cylinder has its prescribed
fair binary weight in the constructed measure.
**Proof:** It is measurable, restriction preserves its outer value,
and the cover calibration gives the exact value.
**Formalization:** Applies to every actual finite binary sequence. -/
theorem cantor_cylinder_measure (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    value (cantorMeasure : V) (cantorCylinder s) = cantorCylinderWeight s := by
  rw [cantorMeasure, caratheodoryMeasure_value (cantorOuter_isOuterMeasure hCC)
    (mem_caratheodorySets.mpr (cantor_cylinder_measurable hCC hs))]
  exact cantorOuter_cylinder hs

/-- **Source:** Jech, Chapter 4, normalization of product probability,
p.44. **Statement:** The constructed complete measure is a probability
measure. **Proof:** The empty-prefix cylinder is the whole space and
has weight one. **Formalization:** The normalization is an evaluated
equation for the actual measure graph. -/
theorem cantor_probability_measure (hCC : CountableChoice V) :
    IsProbabilityMeasureOn (cantorMeasure : V) cantorMeasurableSets cantorSpace := by
  refine ⟨(cantor_complete_measure hCC).1, ?_⟩
  have h := cantor_cylinder_measure hCC (V := V) empty_mem_finiteSequences_two
  rw [cantorCylinder_empty, cantorCylinderWeight_empty] at h
  exact h

/-!
## Countable exceptions have probability zero

A single binary path lies in its prefix cylinders of every length.
Their probabilities tend to zero, so a singleton has outer measure
zero. Countable subadditivity then gives the same conclusion for
every at most countable subset of Cantor space.

This observation is needed for unary coding. The binary paths with
only finitely many separators form a countable exceptional set.
Their total probability is zero, so assigning arbitrary decoder
values there will not alter any of the cylinder probabilities.
Completeness ensures that all subsets of this exception are
measurable as well.

<details class="proof" markdown="1">
<summary>Proof that points and countable sets are null</summary>

Given a positive error, choose a dyadic radius smaller than it.
The prefix whose length is one more than that radius's index has
exactly that radius as its cylinder weight. Monotonicity bounds
the singleton's outer value by this weight. A nonnegative extended
value bounded by every positive error is zero. For an at most
countable set, use its injection into omega to form a sequence of
singletons, with empty sets at unused indices. This sequence
covers the set and every term has outer value zero.

</details>
-/

/-- **Source:** Jech, Chapter 4, null exceptions in product probability,
p.44. **Statement:** Every binary singleton has outer measure zero.
**Proof:** Bound it by arbitrarily small prefix-cylinder weights.
**Formalization:** The estimate uses internal natural prefixes and
the existing dyadic real-cut approximation theorem. -/
theorem cantor_singleton_outer_null (hCC : CountableChoice V) {f : V}
    (hf : f ∈ˢ (cantorSpace : V)) :
    value (cantorOuterMeasure : V) (sing f) = realZero := by
  have hm := cantorOuter_isOuterMeasure hCC
  have hsub : sing f ⊆ˢ (cantorSpace : V) := fun x hx => (mem_sing.mp hx).symm ▸ hf
  have hv := hm.value_mem hsub
  apply Subset.antisymm
  · apply enn_subset_of_forall_pos_add hv real_zero_one_mem.1
    intro e he hep
    obtain ⟨n, hn, hsmall⟩ := dyadicRadius_small he hep
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    have hprefix := cantorPrefix_mem hf (vnat_mem_omega (k + 1))
    have hsing : sing f ⊆ˢ cantorCylinder (bairePrefix f (vnat (k + 1))) := by
      intro x hx
      rw [mem_sing.mp hx]
      exact cantorPrefix_self_mem hf
    have hbound := hm.monotone _ _ hsub
      (show cantorCylinder (bairePrefix f (vnat (k + 1))) ⊆ˢ (cantorSpace : V) from sep_subset)
      hsing
    rw [cantorOuter_cylinder hprefix, cantorCylinderWeight,
      (cantorPrefix_function hf (vnat_mem_omega (k + 1))).2.1, naturalValue_vnat] at hbound
    have hw : (realOfRat (1 / (2 ^ (k + 1))) : V) = dyadicRadius (vnat k) := by
      rw [dyadicRadius_vnat]
      rfl
    rw [hw] at hbound
    rw [ennAdd, realZero_add he]
    exact Subset.trans hbound hsmall.1
  · exact enn_nonnegative hv

/-- **Source:** Jech, Chapter 4, countable null sets for binary
probability, p.44. **Statement:** Every at most countable subset of
Cantor space has outer measure zero.
**Proof:** Enumerate singletons through its supplied injection into
omega and apply countable subadditivity.
**Formalization:** No enumeration or additional Choice principle is
postulated for the set. -/
theorem cantor_countable_outer_null (hCC : CountableChoice V) {A : V}
    (hA : A ⊆ˢ (cantorSpace : V)) (hcount : AtMostCountable A) :
    value (cantorOuterMeasure : V) A = realZero :=
  (cantorOuter_isOuterMeasure hCC).countable_null hA hcount
    (fun _ hx => cantor_singleton_outer_null hCC (hA _ hx))

end Jech.Chapter04
