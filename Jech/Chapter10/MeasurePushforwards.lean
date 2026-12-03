import Jech.Chapter10.MeasureRestrictions

/-!
# Moving a measure along a function

## Measure is assigned through inverse images

Suppose a function $f:S\to T$ gives each point of a measured set
a label in a new carrier. The **pushforward measure** assigns a set
of labels the mass of the points bearing those labels:

$$\nu(B)=\mu(f^{-1}[B])\qquad(B\subseteq T).$$

This is the construction used after the null partition in Lemma 10.9.
The earlier construction (10.9) first restricts to a positive set and
normalizes its mass, then uses the same inverse-image operation.
No surjectivity assumption is necessary: unused labels simply carry
zero mass. The total mass is unchanged, since the inverse image of
the whole target is the whole source.

The crucial condition for **nontriviality** is exact and easy to see.
The new singleton $\{t\}$ is null precisely when the old fibre
$f^{-1}[\{t\}]$ is null. Thus a probability measure pushes forward
to a nontrivial measure exactly when every point fibre is null.
This is why the partition constructed later must consist of null
sets. Countable additivity by itself would not prevent a function
from collapsing the whole mass to one point.

## Why countable additivity survives

Inverse images preserve unions and disjointness. For pairwise disjoint
sets $B_n\subseteq T$, their inverse images are pairwise disjoint
subsets of $S$, and

$$f^{-1}\!\left[\bigcup_{n<\omega}B_n\right]
  =\bigcup_{n<\omega}f^{-1}[B_n].$$

Applying the original measure law therefore gives
$\nu(\bigcup_n B_n)=\sum_n\nu(B_n)$ with the same actual sequence
of values. This argument works for every total measure, including
ones whose total mass is zero or infinite. Probability is invoked
only when we assert preservation of normalization.

<details class="proof" markdown="1">
<summary>Proof of the pushforward laws</summary>

Construct the graph on $\mathcal P(T)$ whose value at $B$ is
$\mu(f^{-1}[B])$. Every inverse image is a subset of $S$, so it
lies in the original measure's domain. The inverse image of the empty
set is empty, proving the zero value. Given a disjoint sequence, form
the actual graph of its inverse images on $\omega$. An element in
two of its terms would have an image in two distinct original terms,
contradicting disjointness. Unpacking range and union membership
identifies its union with the inverse image of the original union.
The old countable-additivity equality now applies, and pointwise
equality of the two value sequences identifies their series.

Finally evaluate the new graph at $T$ and at each singleton. The
first inverse image is $S$; the second is exactly the corresponding
fibre. These evaluations establish normalization and the necessary
and sufficient condition for null singletons. No selection principle
or additional Choice is involved.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, induced measure in Lemma 10.9(i), p.130.
**Definition:** The pushforward graph assigns each target subset the measure of its inverse image.
**Rationale:** A collection of labels carries the mass of the source points with those labels.
**Formalization:** Constructs an actual internal graph with domain the target power set. -/
noncomputable def measurePushforward (m f T : V) : V :=
  graph (power T) (fun B => value m (inverseImage f B))

/-- **Source:** Jech, Chapter 10, inverse-image formula in Lemma 10.9(i), p.130.
**Statement:** The pushforward value at a target subset is its inverse-image measure.
**Proof:** Evaluate the graph on its exact power-set domain.
**Formalization:** Requires only the advertised target inclusion for evaluation. -/
theorem measurePushforward_value {m f T B : V} (hB : B ⊆ˢ T) :
    value (measurePushforward m f T) B = value m (inverseImage f B) :=
  value_graph_on _ _ (mem_power.mpr hB)

/-- **Source:** Jech, Chapter 10, domain and codomain of the induced measure, p.130.
**Statement:** The pushforward of a total measure is an internal nonnegative-value function on the target power set.
**Proof:** Inverse images lie in the original power-set domain.
**Formalization:** Does not assume that the transporting function is surjective. -/
theorem measurePushforward_function {m f S T : V}
    (hm : IsMeasureOn m (power S) S) (hf : IsFunctionFrom f S T) :
    IsFunctionFrom (measurePushforward m f T) (power T) ennrealSet :=
  graph_isFunctionFrom (fun B _ => function_value_mem hm.function
    (mem_power.mpr (preimage_subset hf B)))

/-- **Source:** Jech, Chapter 10, countable-additivity proof for the induced measure, p.130.
**Statement:** Inverse image commutes with the union of the range of an actual set sequence.
**Proof:** Carry the natural index witnessing union membership through the two graphs.
**Formalization:** Identifies the exact internal inverse-image sequence and its union. -/
theorem preimage_sequenceUnion {f S T F : V} (hf : IsFunctionFrom f S T)
    (hF : IsFunctionFrom F omega (power T)) :
    inverseImage f (sUnion (ran F)) =
      sUnion (ran (graph omega (fun n => inverseImage f (value F n)))) := by
  let G := graph omega (fun n => inverseImage f (value F n))
  have hG : IsFunctionFrom G omega (power S) :=
    graph_isFunctionFrom (fun n _ => mem_power.mpr (preimage_subset hf (value F n)))
  apply ext
  intro x
  constructor
  · intro hx
    have hxF := (preimage_mem_iff hf).mp hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hxF.2
    obtain ⟨n, hp⟩ := mem_ran.mp hB
    have hnW : n ∈ˢ omega := hF.2.1 ▸ mem_dom.mpr ⟨B, hp⟩
    have he : value F n = B := value_eq_of_pair hF.1 hp
    have hvG : value G n = inverseImage f (value F n) := value_graph_on _ _ hnW
    apply mem_sUnion.mpr
    refine ⟨value G n, value_mem_ran hG.1 (hG.2.1.symm ▸ hnW), ?_⟩
    rw [hvG]
    apply (preimage_mem_iff hf).mpr
    exact ⟨hxF.1, he.symm ▸ hxB⟩
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨n, hp⟩ := mem_ran.mp hB
    have hnW : n ∈ˢ omega := hG.2.1 ▸ mem_dom.mpr ⟨B, hp⟩
    have he : value G n = B := value_eq_of_pair hG.1 hp
    have hvG : value G n = inverseImage f (value F n) := value_graph_on _ _ hnW
    have hxpre : x ∈ˢ inverseImage f (value F n) := hvG ▸ (he.symm ▸ hxB)
    have hxp := (preimage_mem_iff hf).mp hxpre
    apply (preimage_mem_iff hf).mpr
    exact ⟨hxp.1, mem_sUnion.mpr
      ⟨value F n, value_mem_ran hF.1 (hF.2.1.symm ▸ hnW), hxp.2⟩⟩

/-- **Source:** Jech, Chapter 10, countable additivity of the induced measure, p.130.
**Statement:** The actual pushforward of a total measure is a total measure on the target.
**Proof:** Inverse images preserve the empty set, disjointness and sequence unions; the original value series is unchanged.
**Formalization:** Proves the complete measure interface for the constructed graph without surjectivity or additional Choice. -/
theorem measurePushforward_isMeasure {m f S T : V}
    (hm : IsMeasureOn m (power S) S) (hf : IsFunctionFrom f S T) :
    IsMeasureOn (measurePushforward m f T) (power T) T := by
  have hp := measurePushforward_function hm hf
  refine ⟨power_isSigmaAlgebra T, hp, ?_, ?_⟩
  · rw [measurePushforward_value (empty_subset T)]
    have he : inverseImage f empty = empty := by
      apply Subset.antisymm
      · intro x hx
        exact (not_mem_empty _ ((preimage_mem_iff hf).mp hx).2).elim
      · exact empty_subset _
    rw [he, hm.empty_eq]
  · intro F hF hdis
    let G := graph omega (fun n => inverseImage f (value F n))
    have hG : IsFunctionFrom G omega (power S) :=
      graph_isFunctionFrom (fun n _ => mem_power.mpr (preimage_subset hf (value F n)))
    have hvG : ∀ n, n ∈ˢ omega → value G n = inverseImage f (value F n) :=
      fun n hn => value_graph_on _ _ hn
    have hdG : IsDisjointSetSequence G := by
      intro i hi j hj hij x hxi hxj
      rw [hvG i hi] at hxi
      rw [hvG j hj] at hxj
      exact hdis i hi j hj hij _ ((preimage_mem_iff hf).mp hxi).2
        ((preimage_mem_iff hf).mp hxj).2
    rw [measurePushforward_value (setSequenceUnion_subset hF), preimage_sequenceUnion hf hF]
    change value m (sUnion (ran G)) = _
    rw [hm.countable_add G hG hdG]
    apply ennSum_congr
      (graph_isFunctionFrom (fun _ hn => function_value_mem hm.function (function_value_mem hG hn)))
      (graph_isFunctionFrom (fun _ hn => function_value_mem hp (function_value_mem hF hn)))
    intro n hn
    calc
      value (graph omega (fun i => value m (value G i))) n = value m (value G n) :=
        value_graph_on _ _ hn
      _ = value m (inverseImage f (value F n)) := congrArg (value m) (hvG n hn)
      _ = value (measurePushforward m f T) (value F n) :=
        (measurePushforward_value (mem_power.mp (function_value_mem hF hn))).symm
      _ = value (graph omega (fun i => value (measurePushforward m f T) (value F i))) n :=
        (value_graph_on omega (fun i => value (measurePushforward m f T) (value F i)) hn).symm

/-- **Source:** Jech, Chapter 10, normalization of the induced measure, p.130.
**Statement:** Pushforward retains the original total mass.
**Proof:** The inverse image of the target is the source.
**Formalization:** The identity concerns the exact whole-carrier values. -/
theorem measurePushforward_whole {m f S T : V} (hf : IsFunctionFrom f S T) :
    value (measurePushforward m f T) T = value m S := by
  rw [measurePushforward_value (Subset.refl T), preimage_whole hf]

/-- **Source:** Jech, Chapter 10, the probability measure induced in Lemma 10.9(i), p.130.
**Statement:** The pushforward of a total probability measure is a total probability measure.
**Proof:** Combine the measure laws with preservation of total mass.
**Formalization:** Keeps the constructed graph and requires no surjectivity. -/
theorem measurePushforward_probability {m f S T : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hf : IsFunctionFrom f S T) :
    IsProbabilityMeasureOn (measurePushforward m f T) (power T) T :=
  ⟨measurePushforward_isMeasure hm.1 hf, (measurePushforward_whole hf).trans hm.2⟩

/-- **Source:** Jech, Chapter 10, nontriviality of the induced measure in Lemma 10.9(i), p.130.
**Statement:** A total probability pushes forward to a nontrivial measure exactly when every point fibre is null.
**Proof:** Evaluate the pushforward at every target singleton in each direction.
**Formalization:** Gives the exact necessary and sufficient condition rather than assuming transport preserves nontriviality. -/
theorem measurePushforward_nontrivial_iff {m f S T : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hf : IsFunctionFrom f S T) :
    IsNontrivialMeasure (measurePushforward m f T) T ↔
      ∀ y, y ∈ˢ T → value m (inverseImage f (sing y)) = realZero := by
  constructor
  · intro h y hy
    have hs : sing y ⊆ˢ T := fun _ hx => (mem_sing.mp hx).symm ▸ hy
    exact (measurePushforward_value hs).symm.trans (h.singleton_eq y hy)
  · intro h
    refine { (measurePushforward_isMeasure hm.1 hf) with
      whole_eq := (measurePushforward_whole hf).trans hm.2
      singleton_eq := ?_ }
    intro y hy
    have hs : sing y ⊆ˢ T := fun _ hx => (mem_sing.mp hx).symm ▸ hy
    exact (measurePushforward_value hs).trans (h y hy)

end Jech.Chapter10
