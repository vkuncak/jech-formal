import Jech.Chapter07.SelectiveTowers
import Jech.Chapter07.AlmostTowerFilters
import Jech.Chapter04.ContinuumHypothesis

/-!
# Theorem 7.8: a Ramsey ultrafilter under CH

## Why the continuum hypothesis supplies exactly enough stages

**Theorem 7.8.** Assuming Choice and the continuum hypothesis, there is
a nonprincipal Ramsey ultrafilter on $\omega$.

The difficult requirement is simultaneous: a Ramsey ultrafilter must
select a transversal for every countable partition whose pieces are
small for that ultrafilter. We already proved an equivalent function
criterion. For each function $f:\omega\to\omega$, it is enough to have a
large set on which $f$ is constant or injective. A constant value selects
one fibre; injectivity permits at most one point in each fibre. The
previous partition argument completes the latter set to an exact
transversal when every piece is small.

There are continuum many functions $\omega\to\omega$. Under CH we can
therefore list all of them in $\omega_1$ stages. Every proper initial
segment of this list is countable. The almost decreasing construction
can meet the next requirement while preserving all previous ones up to
finite error. This is precisely where CH enters the proof.

<details class="proof" markdown="1">
<summary>Proof of Theorem 7.8</summary>

Compose the established bijection between natural sequences and the
reals with the CH bijection between the reals and $\omega_1$. Invert it
to obtain a list $E$ of all natural-valued functions, with no omissions.

The transfinite construction gives infinite natural subsets $X_\alpha$
such that later sets are almost contained in earlier ones and the
function $E(\alpha)$ is constant or injective on $X_\alpha$. Their
almost-upward closure is a proper filter containing every cofinite set.
Extend this filter to an ultrafilter $D$ using the proved ultrafilter
extension theorem. Cofinite containment makes $D$ nonprincipal.

Given any function $f$, take its index $\alpha$ in the list. The stage
$X_\alpha$ belongs to the original filter and hence to $D$, and meets
the required constant-or-injective condition. Thus $D$ satisfies the
function criterion and is Ramsey. In particular, it is a p-point.

This proof uses the function formulation already proved in Exercise 7.9
instead of enumerating partitions directly. Both the list and the
transfinite sequence are actual internal function graphs. Choice is an
explicit hypothesis for selecting the recursion rule and extending the
proper filter; CH is an explicit cardinality hypothesis, not an axiom
added to the development.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, retention of every enumerated requirement in Theorem 7.8, p.77.
**Statement:** A family containing all stages of a function-selecting tower satisfies the selective-function condition when the list is onto.
**Proof:** Take the preimage index of the requested function and use that stage.
**Formalization:** Surjectivity concerns the actual internal function-space carrier; no Choice is needed for this individual witness. -/
theorem selective_functions_of_listed_tower {D T E a : V}
    (hE : IsFunctionOnto E a (functionSet omega omega))
    (hT : IsAlmostDecreasingSequence T a)
    (hthin : ∀ i, i ∈ˢ a → ConstantOrInjectiveOn (value E i) (value T i))
    (hTD : almostTowerFilter T a ⊆ˢ D) : HasSelectiveFunctions D := by
  intro f hf
  obtain ⟨i,hi,he⟩ := surjection_value_surjective hE (mem_functionSet.mpr hf)
  have ht := hthin i hi
  rw [he] at ht
  exact ⟨value T i,hTD _ (hT.stage_mem_filter hi),ht⟩

/-- **Source:** Jech, Chapter 7, Theorem 7.8, pp.76–77.
**Statement:** CH implies the existence of a nonprincipal Ramsey ultrafilter on omega, under the chapter's explicit Choice hypothesis.
**Proof:** Enumerate all natural functions by omega one, build a selective almost decreasing tower, extend its proper cofinite-containing filter, and apply the proved function criterion.
**Formalization:** This proves the exact one-point-per-piece partition property, not merely a partial transversal.
**Axiom note:** AC and CH are explicit premises. The constructed family and ultrafilter are actual sets in the internal universe. -/
theorem ch_ramsey_ultrafilter_exists (hAC : AxiomOfChoice V)
    (hCH : ContinuumHypothesis (V := V)) :
    ∃ D, IsRamseyUltrafilterOn D (omega : V) := by
  obtain ⟨E,hE⟩ := (natural_sequences_equinumerous_reals.trans hCH).symm
  obtain ⟨T,hT,hthin⟩ := selective_tower_exists hAC E
  have hne : ∃ i, i ∈ˢ hartogs (omega : V) := ⟨empty,empty_mem_hartogs omega⟩
  have hF := hT.isFilter (hartogs_ordinal omega) hne
  obtain ⟨D,hD,hFD⟩ := ultrafilter_extension hAC hF
  have hnon := hD.nonprincipal_of_frechet (Subset.trans (hT.frechet_subset hne) hFD)
  have hselect := selective_functions_of_listed_tower ⟨hE.1,hE.2.2⟩ hT hthin hFD
  exact ⟨D,ramsey_of_selective_functions hD hnon hselect⟩

/-- **Source:** Jech, Chapter 7, p-point existence consequence preceding Theorem 7.8, p.76.
**Statement:** CH and Choice imply that a nonprincipal p-point on omega exists.
**Proof:** Use the Ramsey ultrafilter just constructed and the proved implication from Ramsey to p-point.
**Formalization:** The p-point predicate includes nonprincipality and the full countable-partition property.
**Axiom note:** Both AC and CH remain explicit hypotheses. -/
theorem ch_pPoint_exists (hAC : AxiomOfChoice V)
    (hCH : ContinuumHypothesis (V := V)) :
    ∃ D, IsPPointOn D (omega : V) := by
  obtain ⟨D,hD⟩ := ch_ramsey_ultrafilter_exists hAC hCH
  exact ⟨D,hD.toIsPPointOn⟩

end Jech.Chapter07
