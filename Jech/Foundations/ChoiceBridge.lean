import ConLeche.SetTheory.Derive.Choice
import Jech.Foundations.Core

/-!
## Where the simultaneous choices enter

Lean's classical metatheory supplies the upstream selector `schoice`:
when a set has a member, its selected value is a member of that set.
For every set $A$ of nonempty sets, these selected values have a set
graph with domain $A$, and the graph selects a member of each input.

<details class="proof" markdown="1">
<summary>Proof</summary>

For a set $A$ of nonempty sets, Replacement collects the pairs
$\langle x,\operatorname{schoice}(x)\rangle$ for $x\in A$.

Every collected entry is an ordered pair. Pair injectivity shows that
its first coordinate lies in $A$, and that there is exactly one output
for each such coordinate. The selector law then puts that output in
the input set. These four facts are the raw graph form of Choice.
The main chapter translates them into its function and evaluation
notation.

</details>

This bridge isolates a foundational use of classical selection. It is
not a proof that the Axiom of Choice follows from first-order ZF.
The named bridge and the accompanying strength notes distinguish this
use from ordinary classical reasoning in elementary proofs. The audit
records actual dependencies and kernel axioms; that syntactic record
alone does not classify the mathematical role of classical choice.
-/

universe u
namespace Jech.Foundations
open ConLeche ConLeche.SetTheory
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech p.3, item 1.9, Axiom of Choice.
**Statement:** A family of nonempty sets has a set-coded choice graph: every member is a pair, outputs are unique, its domain is exactly the family, and every output belongs to its input set.
**Proof idea:** Use the upstream global selector on each member, and collect its ordered pairs by Replacement. Pair injectivity verifies graph functionality and domain.
**Formalization:** Raw graph laws keep this foundational bridge independent of the chapter's derived function API.
**Axiom note:** Foundationally significant metalevel Choice and total-function Replacement occur here explicitly. -/
theorem choice_function_graph_exists (A : V)
    (hA : ∀ x, x ∈ˢ A → ∃ y, y ∈ˢ x) :
    ∃ f : V,
      (∀ p, p ∈ˢ f → ∃ x y, p = kpair x y) ∧
      (∀ x y z, kpair x y ∈ˢ f → kpair x z ∈ˢ f → y = z) ∧
      (∀ x, (∃ y, kpair x y ∈ˢ f) ↔ x ∈ˢ A) ∧
      (∀ x y, kpair x y ∈ˢ f → y ∈ˢ x) := by
  let f := image (fun x : V => kpair x (schoice x)) A
  have hp : ∀ x y, kpair x y ∈ˢ f ↔ x ∈ˢ A ∧ y = schoice x := by
    intro x y
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := mem_image.mp h
      obtain ⟨rfl, hy⟩ := kpair_inj he
      exact ⟨ha, hy⟩
    · rintro ⟨hx, rfl⟩
      exact mem_image.mpr ⟨x, hx, rfl⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro p hp'
    obtain ⟨x, _, hx⟩ := mem_image.mp hp'
    exact ⟨x, schoice x, hx⟩
  · intro x y z hy hz
    exact ((hp x y).mp hy).2.trans ((hp x z).mp hz).2.symm
  · intro x
    exact ⟨fun ⟨y, hy⟩ => ((hp x y).mp hy).1,
      fun hx => ⟨schoice x, (hp x _).mpr ⟨hx, rfl⟩⟩⟩
  · intro x y hy
    obtain ⟨hx, rfl⟩ := (hp x y).mp hy
    obtain ⟨z, hz⟩ := hA x hx
    exact schoice_mem hz

end Jech.Foundations
