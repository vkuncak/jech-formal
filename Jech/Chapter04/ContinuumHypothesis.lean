import Jech.Chapter04.Continuum

/-!
# The continuum hypothesis

## A precise question about the size just constructed

Cantor's theorem places the continuum strictly above the countable
cardinality. It does not determine which larger cardinal it is. The
**continuum hypothesis**, abbreviated **CH**, says
$$2^{\aleph_0}=\aleph_1.$$
Here the first uncountable ordinal is the Hartogs ordinal of omega,
already constructed in Chapter 3. Thus CH is the assertion that the
actual real carrier is equinumerous with that particular ordinal.
Equivalently, it is equinumerous with the first successor aleph.

Another familiar formulation says that every real subset is either
at most countable or has the full size of the real line. For infinite
subsets this reads: every infinite set of reals is either countable
or equinumerous with the continuum. Finite subsets are included in
the at-most-countable alternative.

The distinction between these formulations matters when keeping
Choice dependencies explicit. CH itself supplies a well-ordering of
the reals through its bijection with an ordinal. The converse from
the subset-size formulation is proved here under the explicit
assumption that the real carrier is well-orderable. The later Choice
chapter explains how the usual Choice axiom supplies that assumption.
No truth value for CH is assumed in any theorem of this chapter.

<details class="proof" markdown="1">
<summary>Proof of the equivalence with the subset formulation</summary>

Assume CH and let $S\subseteq\mathbb R$. Its injection into the first
uncountable ordinal makes it well-orderable, so it has a least ordinal
cardinality $\kappa$. If $S$ is not at most countable, then $\kappa$
does not inject into omega. Hartogs minimality puts the first
uncountable ordinal below $\kappa$. The inclusion $S\subseteq\mathbb R$
and CH give the reverse cardinal comparison, so Cantor–Bernstein makes
$S$ equinumerous with the first uncountable ordinal and hence with
the real line.

Conversely suppose the real carrier is well-orderable. Its least
ordinal cardinality is uncountable, so Hartogs minimality supplies
an injection of the first uncountable ordinal into the real carrier.
The image is an uncountable real subset. The subset-size formulation
makes that image equinumerous with the whole real line. Composing the
bijections gives CH.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, continuum hypothesis, p.37.
**Definition:** CH asserts that the real carrier is equinumerous with the Hartogs ordinal of omega.
**Rationale:** This ordinal is the constructed first uncountable cardinal.
**Formalization:** The assertion asks for an internal bijection and is not a new axiom. -/
def ContinuumHypothesis : Prop := EquinumerousSets (realSet : V) (hartogs omega)

/-- **Source:** Jech, Chapter 4, subset formulation of CH, p.37.
**Definition:** Every real subset is at most countable or equinumerous with the real line.
**Rationale:** For infinite subsets this is the source's countable-or-continuum alternative.
**Formalization:** Includes finite and empty subsets without an implicit infinitude premise. -/
def ContinuumSubsetDichotomy : Prop :=
  ∀ S : V, S ⊆ˢ realSet → AtMostCountable S ∨ EquinumerousSets S realSet

/-- **Source:** Jech, Chapter 4, aleph notation for CH, p.37.
**Statement:** The Hartogs definition of CH is equivalent to the equality with the first successor aleph.
**Proof:** Evaluate the aleph recursion at the successor of zero.
**Formalization:** The displayed cardinal equality is an equinumerosity of actual carriers. -/
theorem continuumHypothesis_iff_aleph_one :
    ContinuumHypothesis (V := V) ↔ EquinumerousSets realSet (aleph (vsucc (empty : V))) := by
  rw [aleph_succ ordinal_empty, aleph_zero]
  rfl

/-- **Source:** Jech, Chapter 4, ordinal size implicit in CH, p.37.
**Statement:** CH makes the real carrier well-orderable.
**Proof:** Its stated bijection is an ordinal-cardinality witness.
**Formalization:** No general well-ordering principle is used. -/
theorem ContinuumHypothesis.wellOrderable (hCH : ContinuumHypothesis (V := V)) :
    IsWellOrderable (realSet : V) :=
  (show HasOrdinalCardinality (realSet : V) from ⟨hartogs omega, hartogs_ordinal omega, hCH⟩).wellOrderable

/-- **Source:** Jech, Chapter 4, CH implies the real-subset dichotomy, p.37.
**Statement:** Under CH every real subset is at most countable or equinumerous with the reals.
**Proof:** The subset inherits ordinal cardinality; if uncountable, Hartogs
minimality and its upper bound force equality with the first uncountable size.
**Formalization:** This implication needs no extra Choice or well-orderability premise. -/
theorem ContinuumHypothesis.subsetDichotomy (hCH : ContinuumHypothesis (V := V)) :
    ContinuumSubsetDichotomy (V := V) := by
  classical
  intro S hS
  by_cases hc : CardinalLE S (omega : V)
  · exact Or.inl (atMostCountable_iff_cardinalLE_omega.mpr hc)
  · apply Or.inr
    have hbound : CardinalLE S (hartogs (omega : V)) := (cardinalLE_of_subset hS).trans hCH.cardinalLE
    obtain ⟨f, hf⟩ := hbound
    have hSO := (HasOrdinalCardinality.of_ordinal (hartogs_ordinal (omega : V))).of_injection hf
    let k := cardinalOf S hSO
    have hk : IsOrdinal k := cardinalOf_ordinal hSO
    have hSk : EquinumerousSets S k := cardinalOf_equinumerous hSO
    have hnot : ¬ CardinalLE k (omega : V) := fun h => hc (hSk.cardinalLE.trans h)
    have hlow : hartogs (omega : V) ⊆ˢ k := hartogs_minimal hk hnot
    have hupp : CardinalLE k (hartogs (omega : V)) := hSk.symm.cardinalLE.trans ⟨f, hf⟩
    exact (hSk.trans (cantor_bernstein hupp (cardinalLE_of_subset hlow))).trans hCH.symm

/-- **Source:** Jech, Chapter 4, first uncountable size inside a well-orderable continuum,
p.37. **Statement:** If the real carrier is well-orderable, the first uncountable
ordinal injects into it. **Proof:** Its least ordinal cardinality cannot inject
into omega; apply Hartogs minimality and transport back to the real carrier.
**Formalization:** The well-orderability premise makes the dependency explicit. -/
theorem first_uncountable_cardinalLE_reals (hR : IsWellOrderable (realSet : V)) :
    CardinalLE (hartogs (omega : V)) realSet := by
  let hO := hR.hasOrdinalCardinality
  have hk := cardinalOf_ordinal hO
  have he := cardinalOf_equinumerous hO
  have hn : ¬ CardinalLE (cardinalOf realSet hO) (omega : V) := by
    intro h
    exact (uncountable_iff_not_atMostCountable.mp (real_uncountable (V := V)))
      (atMostCountable_iff_cardinalLE_omega.mpr (he.cardinalLE.trans h))
  exact (cardinalLE_of_subset (hartogs_minimal hk hn)).trans he.symm.cardinalLE

/-- **Source:** Jech, Chapter 4, converse subset formulation of CH, p.37.
**Statement:** For a well-orderable real carrier, the subset-size dichotomy implies CH.
**Proof:** Embed the first uncountable ordinal into the reals. Its image cannot
be at most countable, so the dichotomy gives the required continuum-size bijection.
**Formalization:** Retains the exact well-orderability assumption needed by this converse. -/
theorem continuumHypothesis_of_subsetDichotomy (hR : IsWellOrderable (realSet : V))
    (hD : ContinuumSubsetDichotomy (V := V)) : ContinuumHypothesis (V := V) := by
  obtain ⟨f, hf⟩ := first_uncountable_cardinalLE_reals hR
  have he : EquinumerousSets (hartogs (omega : V)) (ran f) := ⟨f, hf.toRange⟩
  rcases hD (ran f) hf.1.2.2 with hc | hfull
  · exact (hartogs_not_cardinalLE (omega : V) (he.cardinalLE.trans hc.cardinalLE)).elim
  · exact (he.trans hfull).symm

/-- **Source:** Jech, Chapter 4, equivalent CH formulations with dependencies explicit,
p.37. **Statement:** If the real carrier is well-orderable, CH is equivalent to
the countable-or-continuum subset alternative.
**Proof:** Combine the two proved implications.
**Formalization:** This is an equivalence of propositions, not a proof of either proposition. -/
theorem continuumHypothesis_iff_subsetDichotomy (hR : IsWellOrderable (realSet : V)) :
    ContinuumHypothesis (V := V) ↔ ContinuumSubsetDichotomy (V := V) :=
  ⟨ContinuumHypothesis.subsetDichotomy, continuumHypothesis_of_subsetDichotomy hR⟩

end Jech.Chapter04
