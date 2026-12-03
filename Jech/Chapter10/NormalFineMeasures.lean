import Jech.Chapter10.FineMeasures

/-!
# A normal fine measure from a measurable cardinal

## Exercise 10.7

**Statement.** If $\kappa$ is measurable, there is a normal
fine measure on $P_\kappa(\kappa)$.

An ordinal $\alpha<\kappa$ is itself a small subset of
$\kappa$: it consists of all earlier ordinals and has
cardinality below the initial cardinal $\kappa$. Thus the
map $j(\alpha)=\alpha$ is an actual function

$$j:\kappa\longrightarrow P_\kappa(\kappa).$$

Start with the normal measure on $\kappa$ supplied by
Theorem 10.20 and push it forward along this map. The new
measure concentrates on the ordinal points of the much
larger small-subset space. Concentration on that family is
compatible with fineness, since each fixed $\xi<\kappa$
belongs to every sufficiently large ordinal point.

<details class="proof" markdown="1">
<summary>Solution of Exercise 10.7</summary>

The pushforward is a $\kappa$-complete ultrafilter by the
transport lemmas already proved. For each $\xi<\kappa$,
the inverse image of its singleton cone contains the strict
final segment above $\xi$, which belongs to the original
normal measure. This proves fineness.

To prove normality, pull a $\kappa$-indexed family of large
small-subset families back along $j$. It becomes a family of
large subsets of $\kappa$. Its ordinary diagonal is large.
If $\alpha$ belongs to that diagonal, then for every
$\xi\in\alpha$ the point $j(\alpha)=\alpha$ belongs to the
original family at coordinate $\xi$. This is precisely the
generalized diagonal condition on $P_\kappa(\kappa)$.
Upward closure therefore makes the inverse image of that
generalized diagonal large.

The argument constructs the fine measure itself. It does not
assume an embedding of universes or a fine-measure witness.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, ordinal-point construction for Exercise 10.7, p.137.
**Definition:** The ordinal-point map is the actual identity graph on kappa.
**Rationale:** Every smaller ordinal is a small subset of the cardinal.
**Formalization:** The small-subset codomain is proved separately, rather than encoded as an assumed map. -/
noncomputable def ordinalSmallSubsetMap (k : V) : V := graph k (fun a => a)

/-- **Source:** Jech, Chapter 10, the carrier map in Exercise 10.7, p.137.
**Statement:** The ordinal-point graph maps a cardinal into its own small-subset space.
**Proof:** Each smaller ordinal has cardinality below the cardinal by initiality.
**Formalization:** Reuses the established actual small-subset membership theorem. -/
theorem ordinalSmallSubsetMap_function (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) :
    IsFunctionFrom (ordinalSmallSubsetMap k) k (smallCardinalSubsets hAC k k) :=
  graph_isFunctionFrom (fun _ ha => ordinal_mem_smallSubsets_self hAC hk ha)

/-- **Source:** Jech, Chapter 10, construction behind Exercise 10.7, p.137.
**Statement:** The pushforward of a normal measure along the ordinal-point graph is a normal fine measure.
**Proof:** Final segments establish fineness; pulling back the indexed family identifies the generalized diagonal condition with ordinary diagonal membership on ordinal points.
**Formalization:** The pushforward, the pulled-back family, and the target diagonal are actual internal sets; no universe embedding is used. -/
theorem normalMeasure_pushforward_fine (hAC : AxiomOfChoice V) {U k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hU : IsNormalMeasure U k) :
    IsNormalFineMeasure hAC
      (pushforwardFilter (ordinalSmallSubsetMap k) U (smallCardinalSubsets hAC k k)) k k := by
  let P := smallCardinalSubsets hAC k k
  let j := ordinalSmallSubsetMap k
  let W := pushforwardFilter j U P
  have hj : IsFunctionFrom j k P := ordinalSmallSubsetMap_function hAC hk
  have hje : ∀ a, a ∈ˢ k → value j a = a := fun _ ha => value_graph_on k (fun x => x) ha
  have hWultra : IsUltrafilterOn W P := exercise_7_5 hU.toIsUltrafilterOn hj
  have hWcomplete : IsKappaCompleteFilterOn W P k :=
    kappaCompleteFilter_pushforward hk hU.toIsKappaCompleteFilterOn hj
  have hfine : IsFineSmallSubsetFilter hAC W k k := by
    intro a ha
    apply mem_pushforwardFilter.mpr
    refine ⟨sep_subset, ?_⟩
    apply hU.upwards (hU.toIsCardinalMeasure.finalSegment_mem hk hω ha) (preimage_subset hj _)
    intro b hb
    have hb' := mem_finalSegment.mp hb
    apply (preimage_mem_iff hj).mpr
    refine ⟨hb'.1, ?_⟩
    rw [hje b hb'.1]
    refine (mem_smallSubsetCone hAC).mpr ⟨ordinal_mem_smallSubsets_self hAC hk hb'.1, ?_⟩
    intro x hx
    exact (mem_sing.mp hx).symm ▸ hb'.2
  refine ⟨⟨hWultra, hWcomplete.small_inter_mem, hfine⟩, ⟨hWcomplete, hfine, ?_⟩⟩
  intro t ht
  apply mem_pushforwardFilter.mpr
  refine ⟨sep_subset, ?_⟩
  let F := graph k (fun a => inverseImage j (value t a))
  have hF : IsFunctionFrom F k U :=
    graph_isFunctionFrom (fun a ha => (mem_pushforwardFilter.mp (function_value_mem ht ha)).2)
  apply hU.upwards (hU.normal.diagonal_mem hF) (preimage_subset hj _)
  intro a ha
  have hd := mem_diagonalInter.mp ha
  apply (preimage_mem_iff hj).mpr
  refine ⟨hd.1, ?_⟩
  rw [hje a hd.1]
  refine (mem_smallSubsetDiagonal hAC).mpr ⟨ordinal_mem_smallSubsets_self hAC hk hd.1, ?_⟩
  intro i hi
  have hik : i ∈ˢ k := hk.ordinal.transitive _ _ hd.1 hi
  have hval := hd.2 i hi
  rw [show value F i = inverseImage j (value t i) from value_graph_on k _ hik] at hval
  have hm := ((preimage_mem_iff hj).mp hval).2
  rwa [hje a hd.1] at hm

/-- **Source:** Jech, Chapter 10, Exercise 10.7, p.137.
**Statement:** Every measurable cardinal carries a normal fine measure on P_kappa(kappa).
**Proof:** Construct a normal measure by Theorem 10.20 and push it forward along the actual ordinal-point graph.
**Formalization:** Produces the internal fine ultrafilter, its full completeness, fineness, and generalized diagonal normality.
**Axiom note:** Choice is explicit for the normal-measure construction and the canonical small-subset carrier. -/
theorem exercise_10_7 (hAC : AxiomOfChoice V) {k : V} (hk : IsMeasurableCardinal k) :
    ∃ W, IsNormalFineMeasure hAC W k k := by
  obtain ⟨U, hU⟩ := theorem_10_20 hAC hk
  exact ⟨_, normalMeasure_pushforward_fine hAC hk.1 (hk.1.ordinal.subset_of_mem hk.2.1) hU⟩

end Jech.Chapter10
