import Jech.Chapter05.CountableChoiceConsequences
import Jech.Chapter04.Borel

/-!
# Choosing closed-set decompositions

## A countable union of F sigma sets

An **$F_\sigma$ set** is a countable union of closed sets. If
$A_0,A_1,\ldots$ are each $F_\sigma$, their union should again
be $F_\sigma$: write each $A_n$ as $\bigcup_m C_{n,m}$ and
enumerate the pairs $(n,m)$. The indexing step is already available
without Choice. The step that deserves attention is obtaining
**one sequence of closed-set decompositions** from the separate
existence of a decomposition for each $A_n$.

CC supplies those witnesses simultaneously. Every candidate witness
is an actual function from $\omega$ into the one set of closed
subsets of the ambient space, so bounded relational CC applies.
After this selection, one fixed bijection between $\omega$ and
$\omega\times\omega$ flattens all the chosen decompositions.

<details class="proof" markdown="1">
<summary>Proof of countable-union closure for F sigma</summary>

For each $n$, select an internal graph $G_n$ with closed values
and $A_n=\bigcup\operatorname{ran}G_n$. Let a fixed bijection
$p:\omega\to\omega\times\omega$ send $k$ to $(i_k,j_k)$.
Define $H(k)=G_{i_k}(j_k)$. This is an actual sequence of closed
sets. Membership in its union means membership in a closed set
from one of the decompositions, hence membership in $\bigcup_n A_n$.
Conversely, a point of that union has some two indices $(n,m)$;
surjectivity of $p$ places it in the flattened sequence. Thus the
two unions are equal.

If the decompositions themselves had been provided as data, this
flattening would require no CC. The theorem below makes the missing
simultaneous selection visible in its hypothesis and proof.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Countable Choice and F_sigma unions, p. 50.
**Statement:** Under CC the union of an internal omega-sequence of
F_sigma sets is F_sigma.
**Proof:** Select closed-set decomposition graphs in the bounded function
carrier and flatten their pair indices with the established omega-square bijection.
**Formalization:** The resulting closed-set sequence and both union identities
are internal; no previously selected decompositions are assumed.
**Axiom note:** CC is used exactly for the decomposition selection. -/
theorem countableChoice_fSigma_union (hCC : CountableChoice V) {T X F : V}
    (hF : IsFunction F) (hd : dom F = omega)
    (hm : ∀ n, n ∈ˢ (omega : V) → IsFSigma T X (value F n)) :
    IsFSigma T X (sUnion (ran F)) := by
  obtain ⟨G, _, hG⟩ := hCC.select (functionSet omega (closedSets T X))
    (fun n g => IsFunctionFrom g omega (closedSets T X) ∧ value F n = sUnion (ran g)) (by
      intro n hn
      obtain ⟨g, hg, he⟩ := hm n hn
      exact ⟨g, mem_functionSet.mpr hg, hg, he⟩)
  obtain ⟨p, hp⟩ := (omega_square_equinumerous (V := V)).symm
  let H := graph omega (fun k =>
    value (value G (pairFirst (value p k))) (pairSecond (value p k)))
  have hcoords : ∀ k, k ∈ˢ (omega : V) →
      pairFirst (value p k) ∈ˢ (omega : V) ∧ pairSecond (value p k) ∈ˢ (omega : V) := by
    intro k hk
    obtain ⟨i, hi, j, hj, he⟩ := mem_prod.mp (function_value_mem hp.1 hk)
    rw [he, pairFirst_kpair, pairSecond_kpair]
    exact ⟨hi, hj⟩
  have hH : IsFunctionFrom H omega (closedSets T X) := by
    apply graph_isFunctionFrom
    intro k hk
    exact function_value_mem (hG _ (hcoords k hk).1).1 (hcoords k hk).2
  refine ⟨H, hH, ?_⟩
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨i, hi⟩ := mem_ran.mp hA
    have hiω : i ∈ˢ (omega : V) := hd ▸ mem_dom.mpr ⟨A, hi⟩
    have hix : x ∈ˢ value F i := (value_eq_of_pair hF hi).symm ▸ hxA
    rw [(hG i hiω).2] at hix
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hix
    obtain ⟨j, hj⟩ := mem_ran.mp hC
    have hjω := (hG i hiω).1.2.1 ▸ mem_dom.mpr ⟨C, hj⟩
    obtain ⟨k, hk, hpk⟩ := surjection_value_surjective ⟨hp.1, hp.2.2⟩
      (kpair_mem_prod.mpr ⟨hiω, hjω⟩)
    have hval : value H k = C := by
      rw [show value H k = value (value G (pairFirst (value p k)))
        (pairSecond (value p k)) from value_graph_on _ _ hk,
        hpk, pairFirst_kpair, pairSecond_kpair]
      exact value_eq_of_pair (hG i hiω).1.1 hj
    exact mem_sUnion.mpr ⟨value H k, value_mem_ran hH.1 (hH.2.1.symm ▸ hk),
      hval.symm ▸ hxC⟩
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    obtain ⟨k, hk⟩ := mem_ran.mp hC
    have hkω := hH.2.1 ▸ mem_dom.mpr ⟨C, hk⟩
    have hval := value_eq_of_pair hH.1 hk
    rw [show value H k = value (value G (pairFirst (value p k)))
      (pairSecond (value p k)) from value_graph_on _ _ hkω] at hval
    let i := pairFirst (value p k)
    let j := pairSecond (value p k)
    have hi := (hcoords k hkω).1
    have hj := (hcoords k hkω).2
    have hxFi : x ∈ˢ value F i := by
      rw [(hG i hi).2]
      exact mem_sUnion.mpr ⟨value (value G i) j,
        value_mem_ran (hG i hi).1.1 ((hG i hi).1.2.1.symm ▸ hj), hval.symm ▸ hxC⟩
    exact mem_sUnion.mpr ⟨value F i, value_mem_ran hF (hd.symm ▸ hi), hxFi⟩

/-- **Source:** Jech, Chapter 5, countable families of F_sigma sets, p. 50.
**Statement:** Under CC the union of any at most countable family of
F_sigma subsets of a topological space is F_sigma.
**Proof:** Enumerate a nonempty family and apply the sequence theorem;
the empty family has empty closed union.
**Formalization:** Finite families and repetitions are included explicitly. -/
theorem countableChoice_fSigma_family_union (hCC : CountableChoice V) {T X S : V}
    (hT : IsTopologyOn T X) (hS : AtMostCountable S)
    (hm : ∀ A, A ∈ˢ S → IsFSigma T X A) : IsFSigma T X (sUnion S) := by
  classical
  by_cases he : S = empty
  · have hzero : sUnion (empty : V) = empty := eq_empty (fun _ hx => by
      obtain ⟨A, hA, _⟩ := mem_sUnion.mp hx
      exact not_mem_empty A hA)
    rw [he, hzero]
    exact closed_isFSigma hT.closed_empty
  obtain ⟨F, hF⟩ := projectsOnto_of_cardinalLE hS.cardinalLE
    (nonempty_iff_ne_empty.mpr he)
  have h := countableChoice_fSigma_union hCC hF.1.1 hF.1.2.1
    (fun n hn => hm _ (function_value_mem hF.1 hn))
  exact hF.2 ▸ h

end Jech.Chapter05
