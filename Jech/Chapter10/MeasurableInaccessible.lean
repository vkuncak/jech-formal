import Jech.Chapter10.CardinalMeasures
import Jech.Chapter07.IndexedCompleteness
import Jech.Chapter05.StrongLimits

/-!
# A measurable cardinal is inaccessible

## Lemma 10.4

**Statement.** Every measurable cardinal is inaccessible.

Regularity was proved from small unions in the preceding module.
It remains to prove the strong-limit property: if $\lambda<\kappa$,
then $2^\lambda<\kappa$. Suppose instead that $\kappa$ distinct
subsets of $\lambda$ could be indexed by $\kappa$. At each coordinate
$\alpha<\lambda$, the ultrafilter chooses whether that coordinate
belongs to the indexed subset. Completeness makes all those coordinate
decisions hold simultaneously on one large set of indices.

But all indices in that large set now describe exactly the same subset
of $\lambda$. The indexing was injective, so the large set has at most
one member. This contradicts nonprincipality.

<details class="proof" markdown="1">
<summary>The coordinate decisions and their common intersection</summary>

Let $e:\kappa\to\mathcal P(\lambda)$ be an injection. For each
$\alpha<\lambda$, put
$$C_\alpha=\{\xi<\kappa:\alpha\in e(\xi)\}.$$
Retain $C_\alpha$ if it is large, and its carrier complement otherwise.
This is a definite rule, so it gives an actual internal sequence of
large sets. The range has cardinality at most $|\lambda|<\kappa$;
its relative intersection $X$ is large.

For $\xi,\eta\in X$, each $\alpha<\lambda$ belongs to $e(\xi)$
exactly when it belongs to $e(\eta)$. Neither set has points outside
$\lambda$. Extensionality and injectivity of $e$ give $\xi=\eta$.
Properness makes $X$ nonempty, so it is a singleton, which cannot
belong to a nonprincipal ultrafilter.

The obstruction to this injection needs no additional Choice. To state
the positive power-cardinal inequality and combine it with Chapter 5's
canonical strong-limit notation, we use its explicit AC parameter.
Together with regularity and the uncountability in Definition 10.3,
this proves the exact inaccessible-cardinal conclusion.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, coordinate argument in Lemma 10.4, p.128.
**Statement:** A cardinal carrying a cardinal measure cannot inject into the power set of any smaller ordinal.
**Proof:** Intersect the ultrafilter's coordinate decisions; the large intersection has at most one index because the original code is injective.
**Formalization:** Uses actual power-set codes and an internal decision graph, with a least-preimage bound on its range. No additional Choice is used. -/
theorem IsCardinalMeasure.not_injects_power_smaller {U k a : V}
    (hU : IsCardinalMeasure U k) (hk : IsCardinal k) (ha : a ∈ˢ k) :
    ¬ CardinalLE k (power a) := by
  classical
  rintro ⟨e,he⟩
  let C := fun α => sep k (fun ξ => α ∈ˢ value e ξ)
  let B := fun α => if C α ∈ˢ U then C α else diff k (C α)
  have hBU : ∀ α, B α ∈ˢ U := by
    intro α
    by_cases h : C α ∈ˢ U
    · simpa only [B,ite_eq_left h] using h
    · simpa only [B,ite_eq_right h] using
        (hU.toIsUltrafilterOn.not_mem_iff_complement (show C α ⊆ˢ k from sep_subset)).mp h
  let b := graph a B
  have hb : IsFunctionFrom b a U := graph_isFunctionFrom (fun α _ => hBU α)
  have hsmall : CardinalLT (ran b) k := by
    have hr := ordinal_function_range_cardinalLE (hk.ordinal.mem ha) hb
    exact cardinalLT_iff.mpr ⟨hr.trans (cardinalLE_of_subset (hk.ordinal.subset_of_mem ha)),
      fun h => hk.not_cardinalLE_smaller ha (h.trans hr)⟩
  let X := familyInter k (ran b)
  have hX : X ∈ˢ U := hU.small_inter_mem hb.2.2 hsmall
  have hXA : ∀ ξ, ξ ∈ˢ X → ∀ α, α ∈ˢ a → ξ ∈ˢ B α := by
    intro ξ hξ α hα
    exact (mem_familyInter.mp hξ).2 (B α)
      (mem_ran.mpr ⟨α,kpair_mem_graph.mpr ⟨hα,rfl⟩⟩)
  have hthin : ∀ ξ η, ξ ∈ˢ X → η ∈ˢ X → ξ = η := by
    intro ξ η hξ hη
    have hξk := (mem_familyInter.mp hξ).1
    have hηk := (mem_familyInter.mp hη).1
    apply he.value_injective hξk hηk
    apply ext
    intro α
    by_cases hα : α ∈ˢ a
    · have hξB := hXA ξ hξ α hα
      have hηB := hXA η hη α hα
      by_cases hC : C α ∈ˢ U
      · have hξC : ξ ∈ˢ C α := by simpa only [B,ite_eq_left hC] using hξB
        have hηC : η ∈ˢ C α := by simpa only [B,ite_eq_left hC] using hηB
        exact ⟨fun _ => (mem_sep.mp hηC).2,fun _ => (mem_sep.mp hξC).2⟩
      · have hξDiff : ξ ∈ˢ diff k (C α) := by simpa only [B,ite_eq_right hC] using hξB
        have hηDiff : η ∈ˢ diff k (C α) := by simpa only [B,ite_eq_right hC] using hηB
        have hξC := (mem_diff.mp hξDiff).2
        have hηC := (mem_diff.mp hηDiff).2
        exact ⟨fun h => (hξC (mem_sep.mpr ⟨hξk,h⟩)).elim,
          fun h => (hηC (mem_sep.mpr ⟨hηk,h⟩)).elim⟩
    · exact ⟨fun h => (hα (mem_power.mp (function_value_mem he.1 hξk) α h)).elim,
        fun h => (hα (mem_power.mp (function_value_mem he.1 hηk) α h)).elim⟩
  obtain ⟨ξ,hξ⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hX)
  have hξk := hU.mem_subset hX ξ hξ
  have hsing : sing ξ ∈ˢ U := hU.upwards hX
    (fun η hη => (mem_sing.mp hη).symm ▸ hξk)
    (fun η hη => mem_sing.mpr (hthin η ξ hη hξ))
  exact hU.nonprincipal (hU.toIsUltrafilterOn.principal_iff_point.mpr
    ⟨ξ,hξk,hU.toIsUltrafilterOn.eq_pointFilter_of_singleton hsing⟩)

/-- **Source:** Jech, Chapter 10, power bound in Lemma 10.4, p.128.
**Statement:** The power set of every smaller ordinal has cardinality strictly below a cardinal carrying a cardinal measure.
**Proof:** Cardinal comparison supplies one injection direction, and the coordinate argument excludes the reverse direction.
**Formalization:** The conclusion is an internal CardinalLT comparison; AC is explicit for comparison of the arbitrary power-set carrier. -/
theorem IsCardinalMeasure.power_smaller (hAC : AxiomOfChoice V) {U k a : V}
    (hU : IsCardinalMeasure U k) (hk : IsCardinal k) (ha : a ∈ˢ k) :
    CardinalLT (power a) k := by
  have hn := hU.not_injects_power_smaller hk ha
  exact cardinalLT_iff.mpr ⟨(cardinalLE_total hAC (power a) k).resolve_right hn,hn⟩

/-- **Source:** Jech, Chapter 10, strong-limit part of Lemma 10.4, p.128.
**Statement:** Every measurable cardinal is strong limit.
**Proof:** Convert the actual power-set bound at every smaller cardinal to the established canonical continuum notation.
**Formalization:** Reuses Chapter 5's exact strong-limit predicate and explicit AC parameter. -/
theorem IsMeasurableCardinal.strongLimit (hAC : AxiomOfChoice V) {k : V}
    (hk : IsMeasurableCardinal k) : IsStrongLimitCardinal hAC k := by
  obtain ⟨U,hU⟩ := hk.2.2
  refine ⟨hk.1,hk.1.ordinal.subset_of_mem hk.2.1,?_⟩
  intro a _hcard ha
  rw [continuum_eq_cardinality_power]
  have h := (cardinality_lt_iff hAC).mpr (hU.power_smaller hAC hk.1 ha)
  rwa [cardinality_of_cardinal hAC hk.1] at h

/-- **Source:** Jech, Chapter 10, Lemma 10.4, pp.127–128.
**Statement:** Every measurable cardinal is inaccessible.
**Proof:** Combine the proved regularity and strong-limit results with the uncountability in the definition of measurability.
**Formalization:** This is the exact existing inaccessible-cardinal predicate; no large-cardinal existence is asserted. -/
theorem lemma_10_4 (hAC : AxiomOfChoice V) {k : V} (hk : IsMeasurableCardinal k) :
    IsInaccessibleCardinal hAC k := ⟨hk.regular,hk.2.1,hk.strongLimit hAC⟩

end Jech.Chapter10
