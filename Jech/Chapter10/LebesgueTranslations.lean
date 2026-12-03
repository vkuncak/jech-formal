import Jech.Chapter10.RealTranslations
import Jech.Chapter04.LebesgueMeasure

/-!
# Translation invariance of the constructed Lebesgue measure

## Equation (10.2)

The Lebesgue measure already constructed from interval covers has
the geometric invariance needed in the measure problem:

$$\mu(A+t)=\mu(A).$$

Here $A$ is Lebesgue measurable and $t$ is real. The translated
set is measurable as well. We prove both claims for the existing
measure; translation invariance is not added to its assumptions.

The essential construction works before restricting to measurable
sets. Translate the two endpoints of every interval in a countable
cover. This produces another actual cover graph, with the same
natural-number domain and the same cost at every position. The
total costs are equal, including when they are infinite. Taking
the infimum over covers proves invariance of Lebesgue outer measure
for every real subset.

This result is stronger than merely saying that intervals retain
their lengths. It compares the infima of all possible countable
covers of an arbitrary set. The inverse translation gives the
reverse comparison, so neither inequality relies on an unattained
least-cost cover or a selection of approximate minimizers.

## Measurability is preserved too

The Caratheodory equation tests a set against every real subset.
Given a test set for $A+t$, translate that test set back by $-t$,
apply the equation for $A$, and then translate its two pieces
forward. The previously proved intersection and difference
identities identify the two required pieces exactly.

<details class="proof" markdown="1">
<summary>Proof of outer-measure invariance and measurable translation</summary>

For an endpoint code $(a,b)$, use $(a+t,b+t)$. The endpoint order
is preserved, so this is again a valid interval code. Its interval
is the image of $[a,b)$ under translation, and its assigned length
is $(b+t)-(a+t)=b-a$. Apply this formula at every natural position
of a cover. The two cost sequences agree pointwise, hence their
nonnegative sums agree.

Every cover of $A$ now gives an equal-cost cover of $A+t$.
Thus the outer value of $A+t$ is below every cover cost of $A$,
and is below their infimum. Repeat with $-t$ and cancel the two
set translations to obtain equality. This argument itself needs
no additional Choice.

For a measurable $A$ and test set $E$, apply its splitting
identity to $E-t$. Translation invariance replaces the outer
value of that set by the value of $E$. Translating its intersection
with $A$ gives $E\cap(A+t)$, and translating its difference
gives $E\setminus(A+t)$. Their outer values are unchanged.
This proves the splitting identity for $A+t$. Finally use the
proved equality of Lebesgue measure and outer measure on measurable
sets. The explicit Countable Choice premise in this last theorem
is the one already used to construct the measure interface.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, interval translation underlying (10.2), p.125.
**Definition:** Translate a cover code by adding the same real to both endpoints.
**Rationale:** Gives a canonical transformation of all countable interval covers.
**Formalization:** The transformed code remains a Kuratowski pair of existing real cuts. -/
noncomputable def translatedIntervalCode (t p : V) : V :=
  kpair (realAdd (pairFirst p) t) (realAdd (pairSecond p) t)

/-- **Source:** Jech, Chapter 10, validity of translated interval covers, p.125.
**Statement:** A real translation sends a valid Lebesgue interval code to another valid code.
**Proof:** Addition preserves real membership and the weak endpoint order.
**Formalization:** Establishes the code-carrier bound used by the actual cover graph. -/
theorem translatedIntervalCode_mem {t p : V} (ht : t ∈ˢ (realSet : V))
    (hp : p ∈ˢ lebesgueIntervalCodes) : translatedIntervalCode t p ∈ˢ lebesgueIntervalCodes := by
  have h := lebesgueIntervalCode_spec hp
  exact lebesgueIntervalCode_mem (realAdd_mem_realSet h.1 ht)
    (realAdd_mem_realSet h.2.1 ht) (realAdd_mono_right h.2.2.1)

/-- **Source:** Jech, Chapter 10, interval-cover interpretation of (10.2), p.125.
**Statement:** The interpreted translated code is the translation of its original interval.
**Proof:** Decode both endpoint pairs and use the exact half-open interval translation theorem.
**Formalization:** Equality of the actual interpreted sets. -/
theorem translatedIntervalCode_set {t p : V} (ht : t ∈ˢ (realSet : V))
    (hp : p ∈ˢ lebesgueIntervalCodes) :
    value (lebesgueCoverSets : V) (translatedIntervalCode t p) =
      realTranslate t (value lebesgueCoverSets p) := by
  have h := lebesgueIntervalCode_spec hp
  have hv : value (lebesgueCoverSets : V) p = halfOpenRealInterval (pairFirst p) (pairSecond p) :=
    value_graph_on _ _ hp
  rw [hv, realTranslate_halfOpen h.1 h.2.1 ht]
  exact lebesgueCoverSets_value (realAdd_mem_realSet h.1 ht)
    (realAdd_mem_realSet h.2.1 ht) (realAdd_mono_right h.2.2.1)

/-- **Source:** Jech, Chapter 10, interval-cost invariance in (10.2), p.125.
**Statement:** A translated interval code has exactly its original cost.
**Proof:** Evaluate the cost graphs and cancel the translated parameter in the endpoint difference.
**Formalization:** The assigned length is derived from the existing arithmetic, without a new measure assumption. -/
theorem translatedIntervalCode_cost {t p : V} (ht : t ∈ˢ (realSet : V))
    (hp : p ∈ˢ lebesgueIntervalCodes) :
    value (lebesgueCoverCosts : V) (translatedIntervalCode t p) = value lebesgueCoverCosts p := by
  have h := lebesgueIntervalCode_spec hp
  have hv : value (lebesgueCoverCosts : V) p = realSub (pairSecond p) (pairFirst p) :=
    value_graph_on _ _ hp
  rw [hv, translatedIntervalCode, lebesgueCoverCosts_value
    (realAdd_mem_realSet h.1 ht) (realAdd_mem_realSet h.2.1 ht) (realAdd_mono_right h.2.2.1)]
  exact realSub_add_both h.1 h.2.1 ht

/-- **Source:** Jech, Chapter 10, translation of countable covers for (10.2), p.125.
**Definition:** Translate every interval code of a supplied natural-indexed cover.
**Rationale:** The same explicit transformation works for all covers, with no simultaneous arbitrary choices.
**Formalization:** An actual graph on omega. -/
noncomputable def translatedLebesgueCover (t F : V) : V :=
  graph omega (fun n => translatedIntervalCode t (value F n))

/-- **Source:** Jech, Chapter 10, validity of translated countable covers, p.125.
**Statement:** The translated cover graph is a valid interval-code sequence.
**Proof:** Each translated code belongs to the original code carrier.
**Formalization:** Retains the exact internal omega domain. -/
theorem translatedLebesgueCover_function {t F : V} (ht : t ∈ˢ (realSet : V))
    (hF : IsFunctionFrom F omega lebesgueIntervalCodes) :
    IsFunctionFrom (translatedLebesgueCover t F) omega lebesgueIntervalCodes :=
  graph_isFunctionFrom (fun _ hn => translatedIntervalCode_mem ht (function_value_mem hF hn))

/-- **Source:** Jech, Chapter 10, total-cover cost invariance in (10.2), p.125.
**Statement:** Translating a countable interval cover preserves its entire extended nonnegative cost.
**Proof:** The two natural-indexed cost graphs agree pointwise, so their proved series sums are equal.
**Formalization:** Includes infinite costs. -/
theorem translatedLebesgueCover_cost {t F : V} (ht : t ∈ˢ (realSet : V))
    (hF : IsFunctionFrom F omega lebesgueIntervalCodes) :
    coverCost lebesgueCoverCosts (translatedLebesgueCover t F) = coverCost lebesgueCoverCosts F := by
  apply ennSum_congr
    (graph_isFunctionFrom (fun _ hn => function_value_mem lebesgueCoverCosts_function
      (function_value_mem (translatedLebesgueCover_function ht hF) hn)))
    (graph_isFunctionFrom (fun _ hn => function_value_mem lebesgueCoverCosts_function (function_value_mem hF hn)))
  intro n hn
  rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
  have hv : value (translatedLebesgueCover t F) n = translatedIntervalCode t (value F n) :=
    value_graph_on _ _ hn
  rw [hv]
  exact translatedIntervalCode_cost ht (function_value_mem hF hn)

/-- **Source:** Jech, Chapter 10, transported cover inclusion in (10.2), p.125.
**Statement:** A cover of A translates to a cover of the translated set.
**Proof:** Translate each point and its witnessing interval by the same parameter.
**Formalization:** Proves coverage for the actual transformed sequence graph. -/
theorem translatedLebesgueCover_covers {t F A : V} (ht : t ∈ˢ (realSet : V))
    (hF : IsFunctionFrom F omega lebesgueIntervalCodes)
    (hcover : A ⊆ˢ coverUnion lebesgueCoverSets F) :
    realTranslate t A ⊆ˢ coverUnion lebesgueCoverSets (translatedLebesgueCover t F) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨n, hn, hxI⟩ := mem_coverUnion.mp (hcover x hx)
  apply mem_coverUnion.mpr
  refine ⟨n, hn, ?_⟩
  have hv : value (translatedLebesgueCover t F) n = translatedIntervalCode t (value F n) :=
    value_graph_on _ _ hn
  rw [hv, translatedIntervalCode_set ht (function_value_mem hF hn)]
  exact mem_image.mpr ⟨x, hxI, rfl⟩

private theorem outer_translate_le {t A : V} (ht : t ∈ˢ (realSet : V))
    (hA : A ⊆ˢ realSet) :
    value (lebesgueOuterMeasure : V) (realTranslate t A) ⊆ˢ value lebesgueOuterMeasure A := by
  have hv (B : V) (hB : B ⊆ˢ realSet) : value (lebesgueOuterMeasure : V) B =
      coverOuterValue lebesgueCoverSets lebesgueCoverCosts lebesgueIntervalCodes B :=
    value_graph_on _ _ (mem_power.mpr hB)
  rw [hv _ (realTranslate_subset ht hA), hv _ hA]
  apply subset_ennInf (coverOuterValue_mem _ _ _ _)
  intro c hc
  obtain ⟨F, hF, rfl⟩ := mem_image.mp hc
  have h := mem_outerCovers.mp hF
  have hbound := coverOuterValue_le_cover lebesgueCoverCosts_function
    (mem_outerCovers.mpr ⟨translatedLebesgueCover_function ht h.1, translatedLebesgueCover_covers ht h.1 h.2⟩)
  rwa [translatedLebesgueCover_cost ht h.1] at hbound

/-- **Source:** Jech, Chapter 10, outer-measure form of translation invariance (10.2), p.125.
**Statement:** Every real subset and each of its translates have the same constructed Lebesgue outer value.
**Proof:** Translate every cover without changing cost to obtain one infimum inequality; translate back for the reverse inequality.
**Formalization:** Uses actual covers and exact costs; no attained infimum or minimizing selection is assumed.
**Axiom note:** No additional Choice is needed for this equality of the defined outer values. -/
theorem lebesgueOuter_translate {t A : V} (ht : t ∈ˢ (realSet : V))
    (hA : A ⊆ˢ realSet) :
    value (lebesgueOuterMeasure : V) (realTranslate t A) = value lebesgueOuterMeasure A := by
  apply Subset.antisymm (outer_translate_le ht hA)
  have h := outer_translate_le (realNeg_mem_realSet ht) (realTranslate_subset ht hA)
  rwa [realTranslate_inverse ht hA] at h

/-- **Source:** Jech, Chapter 10, measurable translations implicit in (10.2), p.125.
**Statement:** Translating a Lebesgue measurable set by a real preserves measurability.
**Proof:** Apply its Caratheodory equation to the inverse-translated test set and translate the intersection and difference back, preserving all three outer values.
**Formalization:** Verifies every test set for the original constructed outer measure.
**Axiom note:** The preservation argument itself requires no additional Choice. -/
theorem IsLebesgueMeasurable.translate {t A : V} (hA : IsLebesgueMeasurable A)
    (ht : t ∈ˢ (realSet : V)) : IsLebesgueMeasurable (realTranslate t A) := by
  have hmeas : IsCaratheodoryMeasurable lebesgueOuterMeasure realSet A := mem_caratheodorySets.mp hA
  apply mem_caratheodorySets.mpr
  refine ⟨realTranslate_subset ht hmeas.1, ?_⟩
  intro E hE
  let D := realTranslate (realNeg t) E
  have hD : D ⊆ˢ realSet := realTranslate_subset (realNeg_mem_realSet ht) hE
  have hEq : realTranslate t D = E := realTranslate_inverse_reverse ht hE
  have hsplit := hmeas.2 D hD
  have hI : inter D A ⊆ˢ realSet := Subset.trans (inter_subset_left D A) hD
  have hN : diff D A ⊆ˢ realSet := fun x hx => hD x (mem_diff.mp hx).1
  have hEvalue := lebesgueOuter_translate ht hD
  have hIvalue := lebesgueOuter_translate ht hI
  have hNvalue := lebesgueOuter_translate ht hN
  rw [hEq] at hEvalue
  rw [realTranslate_inter ht hD hmeas.1, hEq] at hIvalue
  rw [realTranslate_diff ht hD hmeas.1, hEq] at hNvalue
  rw [hEvalue, hIvalue, hNvalue]
  exact hsplit

/-- **Source:** Jech, Chapter 10, translation invariance (10.2), p.125.
**Statement:** Lebesgue measure of a measurable real set is invariant under every real translation.
**Proof:** Both sets are measurable, their measure values equal their outer values, and outer translation invariance has been proved.
**Formalization:** The result is for the already constructed internal Lebesgue measure graph.
**Axiom note:** CountableChoice is the explicit hypothesis supplying the established Lebesgue measure interface. -/
theorem lebesgueMeasure_translate (hCC : CountableChoice V) {t A : V}
    (hA : IsLebesgueMeasurable A) (ht : t ∈ˢ (realSet : V)) :
    value (lebesgueMeasure : V) (realTranslate t A) = value lebesgueMeasure A := by
  rw [lebesgueMeasure_value hCC (IsLebesgueMeasurable.translate hA ht), lebesgueMeasure_value hCC hA]
  exact lebesgueOuter_translate ht (mem_caratheodorySets.mp hA).1

end Jech.Chapter10
