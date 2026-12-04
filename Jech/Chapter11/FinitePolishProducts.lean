import Jech.Chapter11.PolishProducts
import Jech.Chapter04.BaireMetric

/-!
# Finite products of Polish spaces

The empty product has one element. Appending a factor forms the Cartesian
product with its rectangle topology. An internal natural recursion retains
the exact topology and carrier of every finite initial product.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def unitCarrier : V := sing (baireExtend empty empty)

private noncomputable def unitTopology : V := subspaceTopology baireTopology (unitCarrier : V)

private theorem unitPolish : IsPolishSpace (unitTopology : V) unitCarrier := by
  have hp : (baireExtend empty empty : V) ∈ˢ baireSpace :=
    baireExtend_mem empty_mem_finiteSequences_omega empty_mem_omega
  have hc := metricTopology_t1 (baire_isMetric (V := V)) (baireExtend empty empty) hp
  rw [baireMetric_topology] at hc
  exact polish_closed_subspace baire_polish hc

private noncomputable def polishProductStep (F z : V) : V :=
  let n := pairFirst z
  let P := pairSecond z
  let Q := value F n
  kpair (vsucc n) (kpair (productTopology (pairFirst P) (pairSecond P) (pairFirst Q) (pairSecond Q))
    (prod (pairSecond P) (pairSecond Q)))

private noncomputable def polishProductStates (F : V) : V :=
  omegaIteration (polishProductStep F) (kpair empty (kpair unitTopology unitCarrier))

private theorem polishProductStates_index (F : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (value (polishProductStates F) n) = n := by
  apply natural_induction (fun n => pairFirst (value (polishProductStates F) n) = n) ?_ ?_ hn
  · rw [polishProductStates, omegaIteration_zero, pairFirst_kpair]
  · intro n hn ih
    change pairFirst (value (omegaIteration _ _) (vsucc n)) = _
    rw [omegaIteration_succ _ _ hn]
    change pairFirst (kpair (vsucc (pairFirst (value (polishProductStates F) n))) _) = _
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 11, finite products of Polish spaces, pp. 139–142.
**Definition:** The finite initial product of a graph of topology–carrier pairs, with the topology first.
**Rationale:** The product of zero factors is a singleton, and each successor appends one factor.
**Formalization:** The stage is an internal natural index of an omega recursion. -/
noncomputable def finitePolishProduct (F n : V) : V := pairSecond (value (polishProductStates F) n)

/-- **Source:** Jech, Chapter 11, finite products of Polish spaces, pp. 139–142.
**Statement:** The empty product has a Polish singleton carrier.
**Proof:** The initial state is the subspace of Baire space consisting of one point.
**Formalization:** The assertion refers to the actual carrier and topology read from stage zero. -/
theorem finitePolishProduct_zero (F : V) :
    pairSecond (finitePolishProduct F empty) = sing (baireExtend empty empty) ∧
      IsPolishSpace (pairFirst (finitePolishProduct F empty)) (pairSecond (finitePolishProduct F empty)) := by
  rw [finitePolishProduct, polishProductStates, omegaIteration_zero, pairSecond_kpair,
    pairFirst_kpair, pairSecond_kpair]
  exact ⟨rfl, unitPolish⟩

/-- **Source:** Jech, Chapter 11, finite products of Polish spaces, pp. 139–142.
**Statement:** The successor product has the Cartesian carrier and rectangle topology of the earlier product
and the next factor.
**Proof:** Evaluate the successor state and its stored-index invariant.
**Formalization:** This is an equality of actual topology–carrier pairs. -/
theorem finitePolishProduct_succ (F : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    finitePolishProduct F (vsucc n) =
      kpair (productTopology (pairFirst (finitePolishProduct F n)) (pairSecond (finitePolishProduct F n))
        (pairFirst (value F n)) (pairSecond (value F n)))
        (prod (pairSecond (finitePolishProduct F n)) (pairSecond (value F n))) := by
  change pairSecond (value (omegaIteration _ _) (vsucc n)) = _
  rw [omegaIteration_succ _ _ hn]
  change pairSecond (polishProductStep F (value (polishProductStates F) n)) = _
  rw [polishProductStep, pairSecond_kpair, polishProductStates_index F hn]
  rfl

/-- **Source:** Jech, Chapter 11, finite products of Polish spaces, pp. 139–142.
**Statement:** A finite graph of Polish factors has a Polish iterated product, including at length zero.
**Proof:** The unit is Polish, and the successor case applies the binary Polish product theorem.
**Formalization:** Induction uses the actual ordinal length and the factor at each member of that ordinal. -/
theorem polish_finite_product (F : V) {n : V} (hn : n ∈ˢ (omega : V))
    (hF : ∀ k, k ∈ˢ n → IsPolishSpace (pairFirst (value F k)) (pairSecond (value F k))) :
    IsPolishSpace (pairFirst (finitePolishProduct F n)) (pairSecond (finitePolishProduct F n)) := by
  apply natural_induction (fun n =>
    (∀ k, k ∈ˢ n → IsPolishSpace (pairFirst (value F k)) (pairSecond (value F k))) →
      IsPolishSpace (pairFirst (finitePolishProduct F n)) (pairSecond (finitePolishProduct F n))) ?_ ?_ hn hF
  · intro _
    exact (finitePolishProduct_zero F).2
  · intro n hn ih hF
    rw [finitePolishProduct_succ F hn, pairFirst_kpair, pairSecond_kpair]
    exact polish_product (ih (fun k hk => hF k (mem_vsucc.mpr (Or.inl hk)))) (hF n (self_mem_vsucc n))

end Jech.Chapter11
