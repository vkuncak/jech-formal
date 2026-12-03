import Jech.Chapter07.BooleanSaturation

/-!
# Stable positive parts of a Boolean algebra

## Measuring the algebra below an element

For $a>0$, write $\operatorname{sat}(a)$ for the saturation
cardinal of the relative algebra below $a$. Passing to a
smaller positive part cannot increase this cardinal: an
antichain below the smaller part is also an antichain below
the larger one. This comparison depends only on the inherited
carrier and meet, even though the relative complements differ.

A positive element is **stable** when every positive part
below it has the same relative saturation cardinal. Stability
means that restricting further cannot simplify the bound on
incompatible alternatives. It is inherited by positive parts.

## Stable parts are dense

Every positive element has a stable positive refinement. The
source argues that otherwise one could keep decreasing the
saturation cardinal, contradicting the well-foundedness of
ordinals. We prove the same well-founded argument by taking
the least relative saturation cardinal among positive parts
of the specified element. A part attaining that least value
is stable immediately.

This form avoids an unnecessary simultaneous sequence of
choices. It needs neither internal AC nor completeness. AC
enters later, when a maximal antichain of stable parts is
selected. The earlier dense-family theorem then shows that
this antichain is a partition of one.

<details class="proof" markdown="1">
<summary>Proof of density and the stable partition</summary>

Fix $a>0$. The relative saturation values of its positive
parts form a nonempty class of ordinals: $a$ itself supplies
a witness. Choose its least value, attained at $b\le a$.
For any positive $c\le b$, monotonicity gives
$\operatorname{sat}(c)\le\operatorname{sat}(b)$, while
minimality among the parts of $a$ gives the reverse inequality.
Thus $b$ is stable.

If $b$ is a positive part of a stable $a$, every positive
part of $b$ is also below $a$. All three relative saturation
values therefore agree, so $b$ is stable as well. The stable
family is consequently both downward closed among positive
elements and dense. Under AC, the established maximal-antichain
theorem supplies a partition contained in that family.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, relative antichains in Theorem 7.15, p.84.
**Statement:** An antichain in a positive relative algebra is an antichain in the ambient algebra.
**Proof:** Relative membership implies ambient membership, and zero and meet are unchanged.
**Formalization:** Does not compare the two complement operations or assume completeness. -/
theorem relativeBooleanAntichain_ambient {a W : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hW : IsBooleanAntichain (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) W) :
    IsBooleanAntichain hB W := by
  refine ⟨?_, hW.2⟩
  intro w hw
  have hh := mem_booleanPositive.mp (hW.1 w hw)
  exact mem_booleanPositive.mpr ⟨(mem_relativeBooleanAlgebra.mp hh.1).1, hh.2⟩

/-- **Source:** Jech, Chapter 7, antichains below a positive element, p.84.
**Statement:** An ambient antichain bounded by a positive element is an antichain in its relative algebra.
**Proof:** Add the common upper comparison to each carrier membership; incompatibility remains the same meet equation.
**Formalization:** Makes the exact relative carrier explicit. -/
theorem IsBooleanAntichain.to_relative {a W : V} (hW : IsBooleanAntichain hB W)
    (ha : a ∈ˢ B) (hne : a ≠ zero) (hWa : ∀ w, w ∈ˢ W → BooleanLE zero meet neg w a) :
    IsBooleanAntichain (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) W := by
  refine ⟨?_, hW.2⟩
  intro w hw
  exact mem_booleanPositive.mpr ⟨mem_relativeBooleanAlgebra.mpr ⟨hW.subset w hw, hWa w hw⟩,
    hW.ne_zero hw⟩

/-- **Source:** Jech, Chapter 7, notation sat(u) in Theorem 7.15, p.84.
**Definition:** For a positive carrier element, take the saturation cardinal of its relative algebra; use omega outside that domain.
**Rationale:** Supplies an ordinal-valued assignment suitable for actual images and function graphs.
**Formalization:** The outside-domain value is explicit and never used as a positive relative-algebra value. -/
noncomputable def booleanRelativeSaturation (hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) : V := by
  classical
  exact if h : a ∈ˢ B ∧ a ≠ zero then
    booleanSaturationCardinal (relativeBooleanAlgebra_isBoolean (hB := hB) h.1 h.2)
    else omega

/-- **Source:** Jech, Chapter 7, specification of relative saturation, p.84.
**Statement:** At every positive carrier element the assignment is exactly the saturation of the constructed relative algebra.
**Proof:** Evaluate the positive branch of the definition.
**Formalization:** Proof irrelevance identifies the supplied positivity witnesses with those in the branch. -/
theorem booleanRelativeSaturation_eq {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    booleanRelativeSaturation hB a =
      booleanSaturationCardinal (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) := by
  classical
  have hp : a ∈ˢ B ∧ a ≠ zero := ⟨ha, hne⟩
  simp only [booleanRelativeSaturation, dite_eq_left hp]

/-- **Source:** Jech, Chapter 7, cardinal values used in Theorem 7.15, p.84.
**Statement:** Every value of the total relative-saturation assignment is an infinite cardinal.
**Proof:** Use the saturation specification in the positive branch and the established cardinality of omega otherwise.
**Formalization:** This total typing property allows Replacement without a partially defined assignment. -/
theorem booleanRelativeSaturation_cardinal (hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) :
    IsCardinal (booleanRelativeSaturation hB a) ∧ omega ⊆ˢ booleanRelativeSaturation hB a := by
  classical
  by_cases h : a ∈ˢ B ∧ a ≠ zero
  · rw [booleanRelativeSaturation_eq h.1 h.2]
    exact ⟨(booleanSaturationCardinal_spec _).1, (booleanSaturationCardinal_spec _).2.1⟩
  · simp only [booleanRelativeSaturation, dite_eq_right h]
    exact ⟨omega_isCardinal, Subset.refl _⟩

/-- **Source:** Jech, Chapter 7, comparison sat(u) at positive parts, p.84.
**Statement:** A positive part has relative saturation no larger than the ambient algebra's saturation.
**Proof:** Apply the inherited chain-condition comparison for the relative algebra.
**Formalization:** Uses the exact total assignment only on its positive domain. -/
theorem booleanRelativeSaturation_le {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    booleanRelativeSaturation hB a ⊆ˢ booleanSaturationCardinal hB := by
  rw [booleanRelativeSaturation_eq ha hne]
  exact booleanSaturationCardinal_relative_le ha hne

/-- **Source:** Jech, Chapter 7, monotonicity of relative saturation in Theorem 7.15, p.84.
**Statement:** If one positive element lies below another, its relative saturation cardinal is no larger.
**Proof:** An antichain in the smaller relative carrier is an antichain in the larger one; apply leastness of the saturation bound.
**Formalization:** Compares the actual carriers directly, avoiding an unproved identification of iterated relative complements. -/
theorem booleanRelativeSaturation_mono {a b : V} (ha : a ∈ˢ B) (hna : a ≠ zero)
    (hb : b ∈ˢ B) (hnb : b ≠ zero) (hab : BooleanLE zero meet neg a b) :
    booleanRelativeSaturation hB a ⊆ˢ booleanRelativeSaturation hB b := by
  rw [booleanRelativeSaturation_eq ha hna, booleanRelativeSaturation_eq hb hnb]
  have hsb := booleanSaturationCardinal_spec (relativeBooleanAlgebra_isBoolean (hB := hB) hb hnb)
  apply (booleanSaturationCardinal_spec (relativeBooleanAlgebra_isBoolean (hB := hB) ha hna)).2.2.2
    _ hsb.1 hsb.2.1
  intro W hW
  apply hsb.2.2.1 W
  apply (relativeBooleanAntichain_ambient ha hna hW).to_relative hb hnb
  intro w hw
  have hh := mem_relativeBooleanAlgebra.mp (hW.subset w hw)
  exact hB.le_trans hh.1 ha hb hh.2 hab

/-- **Source:** Jech, Chapter 7, prescribed smaller partitions in Theorem 7.15, pp.84–85.
**Statement:** Every infinite cardinal below a positive part's saturation is the exact size of an ambient antichain lying below that part.
**Proof:** Obtain the exact antichain in the relative algebra from leastness, then expose its ambient carrier and upper comparisons.
**Formalization:** Returns the actual family and equinumerosity witness with no simultaneous selection assumption. -/
theorem booleanRelativeSaturation_below_antichain {a k : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hk : IsCardinal k) (hω : omega ⊆ˢ k) (hks : k ∈ˢ booleanRelativeSaturation hB a) :
    ∃ W, IsBooleanAntichain hB W ∧ (∀ w, w ∈ˢ W → BooleanLE zero meet neg w a) ∧
      EquinumerousSets W k := by
  rw [booleanRelativeSaturation_eq ha hne] at hks
  obtain ⟨W, hW, he⟩ := booleanSaturationCardinal_below_antichain hk hω hks
  exact ⟨W, relativeBooleanAntichain_ambient ha hne hW,
    fun w hw => (mem_relativeBooleanAlgebra.mp (hW.subset w hw)).2, he⟩

/-- **Source:** Jech, Chapter 7, smaller cardinal targets in the refinement argument, pp.84–85.
**Statement:** Below an uncountable relative saturation, every smaller cardinal injects into an antichain below the positive part.
**Proof:** Use the exact-size witness for an infinite target; for a target included in omega, use a countably infinite witness and compose the inclusion.
**Formalization:** Handles zero and finite cardinal fibres in subsequent actual indexed sums. -/
theorem booleanRelativeSaturation_below_antichain_bound {a k : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hk : IsCardinal k) (hω : omega ∈ˢ booleanRelativeSaturation hB a)
    (hks : k ∈ˢ booleanRelativeSaturation hB a) :
    ∃ W, IsBooleanAntichain hB W ∧ (∀ w, w ∈ˢ W → BooleanLE zero meet neg w a) ∧ CardinalLE k W := by
  rcases hk.ordinal.subset_total ordinal_omega with hkω | hωk
  · obtain ⟨W, hW, hWa, he⟩ := booleanRelativeSaturation_below_antichain ha hne omega_isCardinal
      (Subset.refl _) hω
    exact ⟨W, hW, hWa, (cardinalLE_of_subset hkω).trans he.symm.cardinalLE⟩
  · obtain ⟨W, hW, hWa, he⟩ := booleanRelativeSaturation_below_antichain ha hne hk hωk hks
    exact ⟨W, hW, hWa, he.symm.cardinalLE⟩

/-- **Source:** Jech, Chapter 7, stable elements in Theorem 7.15, p.84.
**Definition:** A positive element is stable when all of its positive parts have the same relative saturation cardinal.
**Rationale:** Such a part cannot lower saturation by further restriction.
**Formalization:** Every smaller part has explicit ambient membership, positivity, and Boolean comparison. -/
def IsStableBooleanElement (hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) : Prop :=
  a ∈ˢ B ∧ a ≠ zero ∧ ∀ b, b ∈ˢ B → b ≠ zero → BooleanLE zero meet neg b a →
    booleanRelativeSaturation hB b = booleanRelativeSaturation hB a

/-- **Source:** Jech, Chapter 7, the family S in Theorem 7.15, p.84.
**Definition:** The actual internal family of stable positive elements.
**Rationale:** This is the dense family in which the source selects its maximal antichain.
**Formalization:** Separation bounds the family by the original Boolean carrier. -/
noncomputable def booleanStableElements (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  sep B (IsStableBooleanElement hB)

/-- **Source:** Jech, Chapter 7, membership in the stable family, p.84.
**Statement:** Membership in the stable family is equivalent to the full stable-element predicate.
**Proof:** Unpack Separation, noting that stability already includes carrier membership.
**Formalization:** Retains positivity inside the predicate. -/
theorem mem_booleanStableElements {a : V} : a ∈ˢ booleanStableElements hB ↔ IsStableBooleanElement hB a :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨h.1, h⟩⟩

/-- **Source:** Jech, Chapter 7, positive refinements of stable elements, p.84.
**Statement:** Every positive part of a stable element is stable.
**Proof:** Transitivity puts all further positive parts below the original element; both saturation equalities then have the same endpoint.
**Formalization:** Does not use completeness or Choice. -/
theorem IsStableBooleanElement.below {a b : V} (ha : IsStableBooleanElement hB a)
    (hb : b ∈ˢ B) (hne : b ≠ zero) (hba : BooleanLE zero meet neg b a) :
    IsStableBooleanElement hB b := by
  refine ⟨hb, hne, ?_⟩
  intro c hc hcn hcb
  exact (ha.2.2 c hc hcn (hB.le_trans hc hb ha.1 hcb hba)).trans (ha.2.2 b hb hne hba).symm

/-- **Source:** Jech, Chapter 7, density of the stable elements in Theorem 7.15, p.84.
**Statement:** Every positive element has a stable positive part below it.
**Proof:** Choose the least relative saturation value among its positive parts. Monotonicity and leastness force equality on every further positive part.
**Formalization:** Implements the source's well-foundedness argument directly by ordinal class leastness; no infinite descent or internal Choice is assumed. -/
theorem stableBooleanElement_below {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    ∃ b, IsStableBooleanElement hB b ∧ BooleanLE zero meet neg b a := by
  let P := fun k => ∃ b, b ∈ˢ B ∧ b ≠ zero ∧ BooleanLE zero meet neg b a ∧
    k = booleanRelativeSaturation hB b
  obtain ⟨k, hk, hmin⟩ := ordinal_class_least P (by
    intro k hk
    obtain ⟨b, _, _, _, rfl⟩ := hk
    exact (booleanRelativeSaturation_cardinal hB b).1.ordinal)
    ⟨booleanRelativeSaturation hB a, a, ha, hne, hB.le_refl ha, rfl⟩
  obtain ⟨b, hb, hbn, hba, he⟩ := hk
  refine ⟨b, ⟨hb, hbn, ?_⟩, hba⟩
  intro c hc hcn hcb
  have hmon := booleanRelativeSaturation_mono (hB := hB) hc hcn hb hbn hcb
  rcases hmin (booleanRelativeSaturation hB c)
    ⟨c, hc, hcn, hB.le_trans hc hb ha hcb hba, rfl⟩ with hec | hkc
  · exact hec.trans he
  · have hks : k ∈ˢ booleanRelativeSaturation hB b := hmon k hkc
    rw [← he] at hks
    have hko : IsOrdinal k := he.symm ▸ (booleanRelativeSaturation_cardinal hB b).1.ordinal
    exact (hko.not_mem_self hks).elim

/-- **Source:** Jech, Chapter 7, the dense stable family in Theorem 7.15, p.84.
**Statement:** The set of stable elements is an open dense Boolean subset.
**Proof:** Positive refinements preserve stability, and ordinal leastness supplies a stable refinement below every positive element.
**Formalization:** Both downward closure and density are proved for the actual separated family. -/
theorem booleanStableElements_openDense (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsOpenDenseBooleanSubset hB (booleanStableElements hB) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    have hh := mem_booleanStableElements.mp ha
    exact mem_booleanPositive.mpr ⟨hh.1, hh.2.1⟩
  · intro p hp q hq hpq
    have hh := mem_booleanPositive.mp hp
    exact mem_booleanStableElements.mpr ((mem_booleanStableElements.mp hq).below hh.1 hh.2 hpq)
  · exact sep_subset
  · intro a ha hne
    obtain ⟨b, hb, hba⟩ := stableBooleanElement_below ha hne
    exact ⟨b, mem_booleanStableElements.mpr hb, hb.2.1, hba⟩

/-- **Source:** Jech, Chapter 7, the partition T of stable elements in Theorem 7.15, p.84.
**Statement:** Under AC there is a partition of one consisting entirely of stable elements.
**Proof:** Apply the established dense-family maximal-antichain theorem to the stable family.
**Formalization:** Returns the actual internal partition and its inclusion in the actual stable family.
**Axiom note:** AC is used precisely for the maximal-antichain selection. -/
theorem stableBooleanElements_partition (hB : IsBooleanAlgebraOn B zero one join meet neg)
    (hAC : AxiomOfChoice V) :
    ∃ T, IsBooleanPartition hB T one ∧ T ⊆ˢ booleanStableElements hB :=
  denseBooleanSubset_contains_partition hAC (booleanStableElements_openDense hB).2

end Jech.Chapter07
