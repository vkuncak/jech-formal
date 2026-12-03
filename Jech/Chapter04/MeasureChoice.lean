import Jech.Chapter03.Projections

/-!
# The countable-choice hypothesis used by measure construction

The source warns on page 42 that some basic Lebesgue-measure theorems
need the Countable Axiom of Choice. We make the precise hypothesis
available here without deriving or installing it automatically. Chapter 5
can later relate this predicate to the other forms of Choice.

For an actual internal sequence of nonempty sets, countable choice
asserts the existence of an actual internal sequence selecting one
member from each set. The chosen sequence has exactly omega as its
domain. It is not an external sequence replacing the set-coded one.

The near-optimal-cover step of an outer-measure proof will use this
hypothesis to select one approximating cover for each natural index.
Least-index decisions in the preceding topology constructions do not
need this hypothesis: their successful codes already have specified
least members. Here the possible covers are themselves infinite
sequences and need not come with a well-order from which a least cover
could be selected.

<details class="proof" markdown="1">
<summary>From family choice to bounded relational selection</summary>

Suppose a relation supplies at least one permitted output in a fixed
set for each natural input. Separate, for each input, its set of
permitted outputs and collect these sets in a graph on omega. Apply
the explicit countable-choice hypothesis to that graph. Each selected
value belongs to its separated output set, hence to the common bound
and to the required relation. This supplies one reusable bridge for
all later foundationally significant countable selections.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, countable-Choice warning in the Lebesgue
measure paragraph, p. 42; the principle is studied in Chapter 5.
**Definition:** Every internal omega-sequence of nonempty sets has an
internal selecting function with exact domain omega.
**Rationale:** Isolates the simultaneous countable selections needed for
near-optimal covers. **Formalization:** A proposition over the canonical
set universe, supplied explicitly to results that need it.
**Axiom note:** This is a hypothesis, not a new axiom, an automatic instance,
or an invocation of the ambient global selector. -/
def CountableChoice (V : Type u) [SetTheory V] : Prop :=
  ∀ F : V, IsFunction F → dom F = omega →
    (∀ n, n ∈ˢ (omega : V) → ∃ x, x ∈ˢ value F n) →
    ∃ g : V, IsFunction g ∧ dom g = omega ∧
      ∀ n, n ∈ˢ (omega : V) → value g n ∈ˢ value F n

/-- **Source:** Jech, Chapter 4, simultaneous approximating-cover
selection in basic measure theory, p. 42.
**Statement:** Under countable choice, a bounded relation with an output
at every natural input has an internal omega-indexed selecting graph.
**Proof:** Separate its output fibres, apply the family-choice hypothesis,
and read the resulting fibre memberships.
**Formalization:** The output bound and selected graph are actual sets.
**Axiom note:** The only simultaneous-selection premise is the explicit
CountableChoice argument. -/
theorem CountableChoice.select (hCC : CountableChoice V) (A : V) (R : V → V → Prop)
    (hne : ∀ n, n ∈ˢ (omega : V) → ∃ x, x ∈ˢ A ∧ R n x) :
    ∃ f, IsFunctionFrom f omega A ∧ ∀ n, n ∈ˢ (omega : V) → R n (value f n) := by
  let F := graph omega (fun n => sep A (R n))
  have hF : IsFunction F := graph_isFunction _ _
  have hdom : dom F = (omega : V) := dom_graph _ _
  have hFne : ∀ n, n ∈ˢ (omega : V) → ∃ x, x ∈ˢ value F n := by
    intro n hn
    obtain ⟨x, hx, hRx⟩ := hne n hn
    refine ⟨x, ?_⟩
    rw [show value F n = sep A (R n) from value_graph_on _ _ hn]
    exact mem_sep.mpr ⟨hx, hRx⟩
  obtain ⟨f, hf, hfdom, hselect⟩ := hCC F hF hdom hFne
  have hvalues : ∀ n, n ∈ˢ (omega : V) → value f n ∈ˢ A ∧ R n (value f n) := by
    intro n hn
    have h := hselect n hn
    rw [show value F n = sep A (R n) from value_graph_on _ _ hn] at h
    exact mem_sep.mp h
  refine ⟨f, ⟨hf, hfdom, ?_⟩, fun n hn => (hvalues n hn).2⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_ran.mp hx
  have hn := hfdom ▸ mem_dom.mpr ⟨x, hnx⟩
  exact (value_eq_of_pair hf hnx) ▸ (hvalues n hn).1

/-- **Source:** Jech, Chapter 4, choice from countably many bounded
fibres in measure construction, p. 42.
**Statement:** A nonempty-valued internal sequence of subsets of A has
an internal member selector with codomain A.
**Proof:** Apply bounded relational selection to membership in each fibre.
**Formalization:** This convenient form exposes the common set bound.
**Axiom note:** CountableChoice remains an explicit hypothesis. -/
theorem CountableChoice.select_members {A F : V} (hCC : CountableChoice V)
    (hF : IsFunctionFrom F omega (power A))
    (hne : ∀ n, n ∈ˢ (omega : V) → ∃ x, x ∈ˢ value F n) :
    ∃ f, IsFunctionFrom f omega A ∧
      ∀ n, n ∈ˢ (omega : V) → value f n ∈ˢ value F n := by
  apply hCC.select A (fun n x => x ∈ˢ value F n)
  intro n hn
  obtain ⟨x, hx⟩ := hne n hn
  exact ⟨x, (mem_power.mp (function_value_mem hF hn)) x hx, hx⟩

end Jech.Chapter04
