import Jech.Chapter07.BorelBooleanIdeals
import Jech.Chapter07.BooleanInfinitaryLaws

/-!
# Completeness conventions and Boolean duality

## The filter side of the same definition

The completeness definitions on page 82 apply to Boolean filters as
well as ideals. A filter is $\kappa$-complete when it contains the
infimum of every family of fewer than $\kappa$ of its members;
an ideal uses suprema instead. Complementation interchanges these
conditions. The family being complemented is an actual internal set,
and its size does not increase.

Countable completeness includes finite and empty families. Under the
cardinal-size comparison used in the source's ZFC setting, it agrees
with $\aleph_1$-completeness for algebras, ideals and filters. These
equivalences make the word **sigma-complete** precise across all three
uses. They do not assert that a merely sigma-complete algebra is complete.

<details class="proof" markdown="1">
<summary>Transporting the closure laws</summary>

Suppose a small family lies in the dual of an ideal. The complements
of its members form an equally small image family inside the ideal.
The complement of the original infimum is the supremum of this
complement family. Ideal closure puts it in the ideal, which puts
the original infimum in the dual filter. The reverse argument uses
the other De Morgan law. For countable families, image countability
suffices; for a family below an ordinal bound, least-preimage comparison
provides the required image bound without an additional choice.

The aleph-one equivalences simply replace “at most countable” by
“cardinality below the first uncountable cardinal,” using the proved
comparison theorem with its explicit AC hypothesis.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, dual kappa-complete Boolean filters,
p.82. **Definition:** A proper Boolean filter contains every existing
infimum of fewer than kappa members.
**Rationale:** This is the dual of the source's ideal definition.
**Formalization:** The family, its cardinal bound and its actual infimum are explicit. -/
structure IsKappaCompleteBooleanFilter
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (F k : V) : Prop
    extends IsBooleanFilter hB F where
  small_inf_mem : ∀ {H a : V}, H ⊆ˢ F → CardinalLT H k →
    IsBooleanInfimum hB H a → a ∈ˢ F

/-- **Source:** Jech, Chapter 7, countably complete Boolean filters,
p.82. **Definition:** A proper Boolean filter contains every existing
infimum of an at most countable member family.
**Rationale:** This is the countable dual ideal condition.
**Formalization:** Empty and finite families are included. -/
structure IsCountablyCompleteBooleanFilter
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (F : V) : Prop
    extends IsBooleanFilter hB F where
  countable_inf_mem : ∀ {H a : V}, H ⊆ˢ F → AtMostCountable H →
    IsBooleanInfimum hB H a → a ∈ˢ F

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, completeness duality, p.82.
**Statement:** The dual of a kappa-complete Boolean ideal is a
kappa-complete Boolean filter for an ordinal bound kappa.
**Proof:** Complement the member family and its infimum.
**Formalization:** The small-image argument needs no additional AC. -/
theorem IsKappaCompleteBooleanIdeal.dual_filter {I k : V}
    (hI : IsKappaCompleteBooleanIdeal hB I k) (hk : IsOrdinal k) :
    IsKappaCompleteBooleanFilter hB (booleanDual B neg I) k := by
  refine ⟨hI.toIsBooleanIdeal.dual_filter, ?_⟩
  intro H a hH hs ha
  apply mem_booleanDual.mpr
  refine ⟨ha.2.1, hI.small_sup_mem ?_
    (image_cardinalLT_of_ordinal_bound hk hs neg) ha.complement_supremum⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (mem_booleanDual.mp (hH x hx)).2

/-- **Source:** Jech, Chapter 7, reverse completeness duality,
p.82. **Statement:** The dual of a kappa-complete Boolean filter is
a kappa-complete Boolean ideal for an ordinal bound.
**Proof:** Complement the member family and its supremum.
**Formalization:** Uses the actual complement image and its proved cardinal bound. -/
theorem IsKappaCompleteBooleanFilter.dual_ideal {F k : V}
    (hF : IsKappaCompleteBooleanFilter hB F k) (hk : IsOrdinal k) :
    IsKappaCompleteBooleanIdeal hB (booleanDual B neg F) k := by
  refine ⟨hF.toIsBooleanFilter.dual_ideal, ?_⟩
  intro H a hH hs ha
  apply mem_booleanDual.mpr
  refine ⟨ha.2.1, hF.small_inf_mem ?_
    (image_cardinalLT_of_ordinal_bound hk hs neg) ha.complement_image_infimum⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (mem_booleanDual.mp (hH x hx)).2

/-- **Source:** Jech, Chapter 7, countable completeness duality,
p.82. **Statement:** The dual of a countably complete Boolean ideal
is a countably complete Boolean filter.
**Proof:** Countable complement images and De Morgan's law transfer closure.
**Formalization:** No internal Choice premise is needed. -/
theorem IsCountablyCompleteBooleanIdeal.dual_filter {I : V}
    (hI : IsCountablyCompleteBooleanIdeal hB I) :
    IsCountablyCompleteBooleanFilter hB (booleanDual B neg I) := by
  refine ⟨hI.toIsBooleanIdeal.dual_filter, ?_⟩
  intro H a hH hc ha
  apply mem_booleanDual.mpr
  refine ⟨ha.2.1, hI.countable_sup_mem ?_ (atMostCountable_image hc neg) ha.complement_supremum⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (mem_booleanDual.mp (hH x hx)).2

/-- **Source:** Jech, Chapter 7, reverse countable completeness
duality, p.82. **Statement:** The dual of a countably complete Boolean
filter is a countably complete Boolean ideal.
**Proof:** Use the countable complement family and the dual bound identity.
**Formalization:** Preserves the exact existing-infimum convention. -/
theorem IsCountablyCompleteBooleanFilter.dual_ideal {F : V}
    (hF : IsCountablyCompleteBooleanFilter hB F) :
    IsCountablyCompleteBooleanIdeal hB (booleanDual B neg F) := by
  refine ⟨hF.toIsBooleanFilter.dual_ideal, ?_⟩
  intro H a hH hc ha
  apply mem_booleanDual.mpr
  refine ⟨ha.2.1, hF.countable_inf_mem ?_ (atMostCountable_image hc neg)
    ha.complement_image_infimum⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (mem_booleanDual.mp (hH x hx)).2

private theorem boolean_aleph_one_eq : aleph (vnat 1 : V) = cardinalSuccessor omega := by
  change aleph (vsucc (empty : V)) = cardinalSuccessor omega
  rw [aleph_succ ordinal_empty, aleph_zero]

/-- **Source:** Jech, Chapter 7, sigma-complete Boolean algebra
terminology, p.82. **Statement:** Countable completeness of an algebra
is equivalent to aleph-one completeness under AC.
**Proof:** Replace the small-family predicate by exact countability.
**Formalization:** Both supremum and infimum existence are retained. -/
theorem countablyCompleteBooleanAlgebra_iff_alephOne (hAC : AxiomOfChoice V) :
    IsCountablyCompleteBooleanAlgebra hB ↔
      IsKappaCompleteBooleanAlgebra hB (aleph (vnat 1)) := by
  rw [boolean_aleph_one_eq]
  exact ⟨fun h F hF hs => h F hF ((small_omegaSuccessor_iff_countable hAC).mp hs),
    fun h F hF hc => h F hF ((small_omegaSuccessor_iff_countable hAC).mpr hc)⟩

/-- **Source:** Jech, Chapter 7, sigma-complete Boolean filter
terminology, p.82. **Statement:** Countable completeness of a Boolean
filter is equivalent to aleph-one completeness under AC.
**Proof:** Use the exact family-size comparison in both directions.
**Formalization:** AC is explicit in this terminology bridge. -/
theorem countablyCompleteBooleanFilter_iff_alephOne (hAC : AxiomOfChoice V) {F : V} :
    IsCountablyCompleteBooleanFilter hB F ↔
      IsKappaCompleteBooleanFilter hB F (aleph (vnat 1)) := by
  rw [boolean_aleph_one_eq]
  constructor
  · intro h
    exact ⟨h.toIsBooleanFilter, fun hH hs ha => h.countable_inf_mem hH
      ((small_omegaSuccessor_iff_countable hAC).mp hs) ha⟩
  · intro h
    exact ⟨h.toIsBooleanFilter, fun hH hc ha => h.small_inf_mem hH
      ((small_omegaSuccessor_iff_countable hAC).mpr hc) ha⟩

end Jech.Chapter07
