import Jech.Chapter10.MeasureFunctionQuotient
import Jech.Chapter10.CompleteUltrafilterUnions

/-!
# Functions above every constant

## The family in which the normalizing function is chosen

For a cardinal measure $U$ on an infinite cardinal $\kappa$,
call a function $f:\kappa\to\kappa$ **unbounded modulo $U$**
when

$$\{\alpha<\kappa:\gamma<f(\alpha)\}\in U
  \qquad\text{for every }\gamma<\kappa.$$

This condition concerns every constant bound separately. It
does not say that a single value is above all constants.
The diagonal function $d(\alpha)=\alpha$ satisfies it,
because every final segment belongs to a cardinal measure.
Thus the family of such functions is nonempty.

The function comparison from the preceding sections is well
founded. We may therefore take a minimal member of this
nonempty family. Every function strictly below it fails to be
unbounded modulo $U$. The useful strengthening is that every
such smaller function is **constant on a large set**.

<details class="proof" markdown="1">
<summary>Why failure of unboundedness gives a large constant fibre</summary>

If $g$ fails the displayed condition, choose $\gamma<\kappa$
such that the event $g>\gamma$ is not large. Its complement
is large, and every value of $g$ there lies in $\gamma+1$.
The family of fibres indexed by $\gamma+1$ has size below
$\kappa$, because $\kappa$ is an infinite cardinal.
Its union contains the large complement. Completeness of the
ultrafilter then forces one member of that small family to be
large. That member is a constant fibre of $g$.

For existence of a minimal unbounded function, separate the
unbounded functions from the actual function set. The diagonal
graph belongs to this separated family. Apply the proved
representative-level well-foundedness theorem to obtain a
minimal member. A strictly smaller function cannot remain in
the separated family, so the preceding argument makes one of
its fibres large.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the constant-bound events in Theorem 10.20, p.135.
**Definition:** The event that a function value is strictly above a specified ordinal is an actual subset of the carrier.
**Rationale:** These events express unboundedness modulo a measure.
**Formalization:** Uses bounded Separation and the established ordinal membership comparison. -/
noncomputable def measureAboveSet (k f g : V) : V := sep k (fun a => g ∈ˢ value f a)

/-- **Source:** Jech, Chapter 10, the property defining the least function in Theorem 10.20, p.135.
**Definition:** A function dominates all constants modulo U when every constant-bound event is large.
**Rationale:** Separates the order property from the function's domain and codomain typing.
**Formalization:** Each bound ranges over the actual cardinal carrier. -/
def MeasureDominatesConstants (U k f : V) : Prop :=
  ∀ g, g ∈ˢ k → measureAboveSet k f g ∈ˢ U

/-- **Source:** Jech, Chapter 10, the nonempty family minimized in Theorem 10.20, p.135.
**Definition:** The actual family of carrier functions that dominate every constant modulo the measure.
**Rationale:** This set is the domain of the minimal-member argument.
**Formalization:** Separation is bounded by the internal function set. -/
noncomputable def unboundedMeasureFunctions (U k : V) : V :=
  sep (functionSet k k) (MeasureDominatesConstants U k)

/-- **Source:** Jech, Chapter 10, diagonal witness in Theorem 10.20, p.135.
**Statement:** The actual identity graph on an infinite cardinal dominates every constant modulo a cardinal measure.
**Proof:** Its constant-bound events are exactly the strict final segments, already proved large.
**Formalization:** The witness is an internal full-domain graph. -/
theorem diagonal_dominates_constants {U k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hU : IsCardinalMeasure U k) :
    MeasureDominatesConstants U k (graph k (fun a => a)) := by
  intro g hg
  have he : measureAboveSet k (graph k (fun a => a)) g = finalSegment k g := by
    apply ext
    intro a
    constructor
    · intro ha
      have h := mem_sep.mp ha
      rw [value_graph_on k (fun a => a) h.1] at h
      exact mem_sep.mpr h
    · intro ha
      have h := mem_sep.mp ha
      exact mem_sep.mpr ⟨h.1, (value_graph_on k (fun a => a) h.1).symm ▸ h.2⟩
  rw [he]
  exact hU.finalSegment_mem hk hω hg

/-- **Source:** Jech, Chapter 10, bounded-function step in Theorem 10.20, p.135.
**Statement:** A carrier function under a cardinal measure either has a large constant fibre or dominates every constant.
**Proof:** If one upper-tail event is small, the large complementary bounded-value set is covered by fewer than kappa fibres, one of which must be large.
**Formalization:** Constructs the actual fibre image indexed by the successor of the failed bound and proves its cardinality bound.
**Axiom note:** No additional Choice is needed. -/
theorem cardinalMeasure_constant_or_unbounded {U k f : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hU : IsCardinalMeasure U k) (hf : IsFunctionFrom f k k) :
    (∃ c, c ∈ˢ k ∧ stationaryFiber f k c ∈ˢ U) ∨ MeasureDominatesConstants U k f := by
  by_cases hunb : MeasureDominatesConstants U k f
  · exact Or.inr hunb
  have hbad : ∃ g, g ∈ˢ k ∧ ¬ measureAboveSet k f g ∈ˢ U := by
    apply Classical.byContradiction
    intro hn
    apply hunb
    intro g hg
    exact Classical.byContradiction (fun h => hn ⟨g, hg, h⟩)
  obtain ⟨g, hg, hbad⟩ := hbad
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hsg := hlim.succ_mem hg
  have hsmall : CardinalLT (vsucc g) k := cardinalLT_iff.mpr
    ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem hsg), hk.not_cardinalLE_smaller hsg⟩
  let H := image (fun c => stationaryFiber f k c) (vsucc g)
  have hH : H ⊆ˢ power k := by
    intro A hA
    obtain ⟨c, _, rfl⟩ := mem_image.mp hA
    exact mem_power.mpr sep_subset
  have hB := (hU.toIsUltrafilterOn.not_mem_iff_complement sep_subset).mp hbad
  have hlarge : sUnion H ∈ˢ U := by
    apply hU.upwards hB
    · intro a ha
      obtain ⟨A, hA, ha⟩ := mem_sUnion.mp ha
      exact (mem_power.mp (hH A hA)) a ha
    · intro a ha
      have hd := mem_diff.mp ha
      have hav := function_value_mem hf hd.1
      have hvg : value f a ∈ˢ vsucc g := by
        rcases (hk.ordinal.mem hav).trichotomy (hk.ordinal.mem hg) with h | he | h
        · exact mem_vsucc.mpr (Or.inl h)
        · exact mem_vsucc.mpr (Or.inr he)
        · exact (hd.2 (mem_sep.mpr ⟨hd.1, h⟩)).elim
      exact mem_sUnion.mpr ⟨stationaryFiber f k (value f a),
        mem_image.mpr ⟨value f a, hvg, rfl⟩, mem_stationaryFiber.mpr ⟨hd.1, rfl⟩⟩
  obtain ⟨A, hA, hAU⟩ := completeUltrafilter_small_union_member hk hU.toIsUltrafilterOn
    hU.toIsKappaCompleteFilterOn hH (cardinalSmall_image hk hsmall _) hlarge
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hA
  exact Or.inl ⟨c, hk.ordinal.transitive _ _ hsg hc, hAU⟩

/-- **Source:** Jech, Chapter 10, existence of the least unbounded representative in Theorem 10.20, p.135.
**Statement:** A cardinal measure on an uncountable cardinal has a function dominating every constant such that every strictly smaller carrier function has a large constant fibre.
**Proof:** Minimize the actual nonempty family of unbounded functions and apply the proved bounded-function alternative to each predecessor.
**Formalization:** Supplies the actual normalizing graph; no least-function witness is assumed as a premise.
**Axiom note:** Dependent Choice is used explicitly for representative-level well-foundedness. -/
theorem exists_least_unbounded_measure_function (hDC : DependentChoice V) {U k : V}
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k) (hU : IsCardinalMeasure U k) :
    ∃ f, IsFunctionFrom f k k ∧ MeasureDominatesConstants U k f ∧
      ∀ g, IsFunctionFrom g k k → MeasureFunctionLT U k g f →
        ∃ c, c ∈ˢ k ∧ stationaryFiber g k c ∈ˢ U := by
  have hne : ∃ f, f ∈ˢ unboundedMeasureFunctions U k := by
    exact ⟨graph k (fun a => a), mem_sep.mpr
      ⟨mem_functionSet.mpr (graph_isFunctionFrom (fun _ ha => ha)),
        diagonal_dominates_constants hk (hk.ordinal.subset_of_mem hω) hU⟩⟩
  obtain ⟨f, hf, hmin⟩ := measureFunctionLT_wellFounded hDC hk.ordinal
    (hU.countablyComplete hk hω) (unboundedMeasureFunctions U k) sep_subset hne
  have hfd := mem_sep.mp hf
  refine ⟨f, mem_functionSet.mp hfd.1, hfd.2, ?_⟩
  intro g hg hgf
  rcases cardinalMeasure_constant_or_unbounded hk (hk.ordinal.subset_of_mem hω) hU hg with h | h
  · exact h
  · exact (hmin g (mem_sep.mpr ⟨mem_functionSet.mpr hg, h⟩) hgf).elim

end Jech.Chapter10
