import Jech.Chapter07.RudinKeislerEquivalence
import Jech.Chapter07.UniformUltrafilterCount

/-!
# The order on ultrafilter types

## Passing from a preorder to a partial order

The source calls Rudin–Keisler reduction a partial ordering after
Exercise 7.11. On individual ultrafilters it is a preorder: distinct
families can be carried to one another by a permutation. The precise
partially ordered carrier is the set of their permutation-equivalence
classes. These classes are actual sets of ultrafilters, and their
collection is a set bounded by a power set.

Define $[D]\le[E]$ when $D\le E$. This does not depend on which
representatives name the classes. Reflexivity and transitivity descend
from the reductions, while Exercise 7.11 gives antisymmetry. No
simultaneous choice of representatives is needed to construct either
the quotient carrier or its set of comparison pairs.

<details class="proof" markdown="1">
<summary>Independence of representatives and the three order laws</summary>

Permutation-equivalent ultrafilters reduce to one another in both
directions. Replacing either endpoint of a reduction therefore preserves
the reduction, by composition. Thus an existential comparison between
some members of two classes is equivalent to the comparison between
any given representatives.

To compare three quotient elements, use a representative for each
of those three elements in the proof and apply transitivity. These
finitely many existential witnesses do not constitute a choice function
on the whole quotient. Opposite comparisons imply permutation equivalence
by Exercise 7.11, and hence equality of the two classes.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, set of ultrafilters underlying the Rudin–Keisler order, pp.86–87.
**Statement:** Membership in the existing ultrafilter family is exactly the ultrafilter predicate.
**Proof:** The filter carrier clause supplies the double-power-set bound.
**Formalization:** Reuses the same actual family as the ultrafilter-count theorem. -/
theorem mem_ultrafilterFamily {D S : V} :
    D ∈ˢ ultrafilterFamily S ↔ IsUltrafilterOn D S :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨mem_power.mpr h.subset_power,h⟩⟩

/-- **Source:** Jech, Chapter 7, equivalence preceding Exercise 7.10, p.86.
**Definition:** The permutation relation is the bounded set of pairs of permutation-equivalent ultrafilters on omega.
**Rationale:** This realizes the equivalence as an internal relation before taking its quotient.
**Formalization:** Both coordinates belong to the actual ultrafilter family. -/
noncomputable def naturalUltrafilterPermutationRelation : V :=
  relationGraph UltrafilterPermutationEquivalent (ultrafilterFamily omega)

/-- **Source:** Jech, Chapter 7, permutation equivalence, pp.86–87.
**Statement:** The internal permutation relation is an equivalence on the set of natural ultrafilters.
**Proof:** Identity, inverse and composite permutations give the three equivalence laws.
**Formalization:** Includes the actual relation-carrier bound. -/
theorem naturalUltrafilterPermutationRelation_isEquivalence :
    IsEquivalenceOn (naturalUltrafilterPermutationRelation : V) (ultrafilterFamily omega) := by
  refine ⟨relationGraph_isRelationOn _ _,?_,?_,?_⟩
  · intro D hD
    exact relationHolds_graph.mpr ⟨hD,hD,
      UltrafilterPermutationEquivalent.refl (mem_ultrafilterFamily.mp hD).toIsFilterOn⟩
  · intro D E hD hE he
    exact relationHolds_graph.mpr ⟨hE,hD,
      (relationHolds_graph.mp he).2.2.symm (mem_ultrafilterFamily.mp hD).toIsFilterOn⟩
  · intro D E F hD _hE hF hDE hEF
    exact relationHolds_graph.mpr ⟨hD,hF,
      (relationHolds_graph.mp hDE).2.2.trans (relationHolds_graph.mp hEF).2.2⟩

/-- **Source:** Jech, Chapter 7, ultrafilter types after Exercise 7.11, p.87.
**Definition:** The permutation class of D is its equivalence class in the natural-ultrafilter family.
**Rationale:** Distinct families of subsets may represent the same type.
**Formalization:** This is an actual bounded internal set, not an external quotient type. -/
noncomputable def ultrafilterPermutationClass (D : V) : V :=
  equivClass naturalUltrafilterPermutationRelation (ultrafilterFamily omega) D

/-- **Source:** Jech, Chapter 7, members of an ultrafilter type, p.87.
**Statement:** The members of the class of an ultrafilter are exactly the permutation-equivalent ultrafilters.
**Proof:** Expand the equivalence-class and bounded-relation membership laws.
**Formalization:** The representative's ultrafilter hypothesis supplies its carrier membership. -/
theorem mem_ultrafilterPermutationClass {D E : V} (hD : IsUltrafilterOn D omega) :
    E ∈ˢ ultrafilterPermutationClass D ↔
      IsUltrafilterOn E omega ∧ UltrafilterPermutationEquivalent E D := by
  constructor
  · intro h
    have hh := mem_equivClass.mp h
    exact ⟨mem_ultrafilterFamily.mp hh.1,(relationHolds_graph.mp hh.2).2.2⟩
  · rintro ⟨hE,he⟩
    exact mem_equivClass.mpr ⟨mem_ultrafilterFamily.mpr hE,
      relationHolds_graph.mpr ⟨mem_ultrafilterFamily.mpr hE,mem_ultrafilterFamily.mpr hD,he⟩⟩

/-- **Source:** Jech, Chapter 7, equality of ultrafilter types, p.87.
**Statement:** Two ultrafilters have the same actual class exactly when a permutation carries one to the other.
**Proof:** Apply the proved equivalence-class equality criterion to the bounded permutation relation.
**Formalization:** Equality is extensional equality of internal sets. -/
theorem ultrafilterPermutationClass_eq_iff {D E : V}
    (hD : IsUltrafilterOn D omega) (hE : IsUltrafilterOn E omega) :
    ultrafilterPermutationClass D = ultrafilterPermutationClass E ↔
      UltrafilterPermutationEquivalent D E := by
  have hh := equivClass_eq_iff naturalUltrafilterPermutationRelation_isEquivalence
    (mem_ultrafilterFamily.mpr hD) (mem_ultrafilterFamily.mpr hE)
  exact ⟨fun h => (relationHolds_graph.mp (hh.mp h)).2.2,
    fun h => hh.mpr (relationHolds_graph.mpr
      ⟨mem_ultrafilterFamily.mpr hD,mem_ultrafilterFamily.mpr hE,h⟩)⟩

/-- **Source:** Jech, Chapter 7, carrier of the Rudin–Keisler partial order, p.87.
**Definition:** The carrier is the internal quotient of natural ultrafilters by permutation equivalence.
**Rationale:** Antisymmetry identifies types rather than individual filter families.
**Formalization:** The existing bounded quotient construction uses no representative-choice function. -/
noncomputable def rudinKeislerTypes : V :=
  quotient naturalUltrafilterPermutationRelation (ultrafilterFamily omega)

/-- **Source:** Jech, Chapter 7, comparison of ultrafilter types, p.87.
**Definition:** One class is below another when some member of the first reduces to some member of the second.
**Rationale:** The following theorem proves that every choice of representatives gives this same comparison.
**Formalization:** Both existential witnesses are bounded by the actual class sets. -/
def RudinKeislerTypeLE (C B : V) : Prop :=
  ∃ D, D ∈ˢ C ∧ ∃ E, E ∈ˢ B ∧ RudinKeislerLE D E

/-- **Source:** Jech, Chapter 7, well-defined quotient order after Exercise 7.11, p.87.
**Statement:** Comparing the classes of two ultrafilters is equivalent to comparing those ultrafilters.
**Proof:** Equivalent representatives reduce mutually; compose these reductions with the supplied comparison.
**Formalization:** Establishes independence of representatives in both arguments. -/
theorem rudinKeislerTypeLE_classes {D E : V}
    (hD : IsUltrafilterOn D omega) (hE : IsUltrafilterOn E omega) :
    RudinKeislerTypeLE (ultrafilterPermutationClass D) (ultrafilterPermutationClass E) ↔
      RudinKeislerLE D E := by
  constructor
  · rintro ⟨D',hD',E',hE',hrel⟩
    have hd := (mem_ultrafilterPermutationClass hD).mp hD'
    have he := (mem_ultrafilterPermutationClass hE).mp hE'
    exact ((hd.2.mutual_reductions hd.1.toIsFilterOn).2.trans hrel).trans
      (he.2.mutual_reductions he.1.toIsFilterOn).1
  · intro h
    exact ⟨D,(mem_ultrafilterPermutationClass hD).mpr
      ⟨hD,UltrafilterPermutationEquivalent.refl hD.toIsFilterOn⟩,
      E,(mem_ultrafilterPermutationClass hE).mpr
      ⟨hE,UltrafilterPermutationEquivalent.refl hE.toIsFilterOn⟩,h⟩

/-- **Source:** Jech, Chapter 7, reflexivity of the quotient order, p.87.
**Statement:** Every ultrafilter type is below itself.
**Proof:** Take one representative and use the identity reduction.
**Formalization:** This is a carrier-restricted reflexivity theorem on the actual quotient. -/
theorem RudinKeislerTypeLE.refl {C : V} (hC : C ∈ˢ rudinKeislerTypes) :
    RudinKeislerTypeLE C C := by
  obtain ⟨D,hD,rfl⟩ := mem_quotient.mp hC
  have hd := mem_ultrafilterFamily.mp hD
  exact (rudinKeislerTypeLE_classes hd hd).mpr (RudinKeislerLE.refl hd.toIsFilterOn)

/-- **Source:** Jech, Chapter 7, transitivity of the quotient order, p.87.
**Statement:** Successive comparisons of ultrafilter types compose.
**Proof:** Evaluate all comparisons at representatives and compose their witnessing maps.
**Formalization:** Only the three given classes need existential representatives in this proof. -/
theorem RudinKeislerTypeLE.trans {A B C : V}
    (hA : A ∈ˢ rudinKeislerTypes) (hB : B ∈ˢ rudinKeislerTypes)
    (hC : C ∈ˢ rudinKeislerTypes) (hAB : RudinKeislerTypeLE A B)
    (hBC : RudinKeislerTypeLE B C) : RudinKeislerTypeLE A C := by
  obtain ⟨D,hD,rfl⟩ := mem_quotient.mp hA
  obtain ⟨E,hE,rfl⟩ := mem_quotient.mp hB
  obtain ⟨F,hF,rfl⟩ := mem_quotient.mp hC
  have hd := mem_ultrafilterFamily.mp hD
  have he := mem_ultrafilterFamily.mp hE
  have hf := mem_ultrafilterFamily.mp hF
  exact (rudinKeislerTypeLE_classes hd hf).mpr
    (((rudinKeislerTypeLE_classes hd he).mp hAB).trans
      ((rudinKeislerTypeLE_classes he hf).mp hBC))

/-- **Source:** Jech, Chapter 7, antisymmetry following Exercise 7.11, p.87.
**Statement:** Opposite comparisons force equality of the two ultrafilter types.
**Proof:** Exercise 7.11 turns opposite representative reductions into a permutation equivalence.
**Formalization:** The conclusion is equality of actual class sets, completing the partial-order laws. -/
theorem RudinKeislerTypeLE.antisymm {A B : V}
    (hA : A ∈ˢ rudinKeislerTypes) (hB : B ∈ˢ rudinKeislerTypes)
    (hAB : RudinKeislerTypeLE A B) (hBA : RudinKeislerTypeLE B A) : A = B := by
  obtain ⟨D,hD,rfl⟩ := mem_quotient.mp hA
  obtain ⟨E,hE,rfl⟩ := mem_quotient.mp hB
  have hd := mem_ultrafilterFamily.mp hD
  have he := mem_ultrafilterFamily.mp hE
  exact (ultrafilterPermutationClass_eq_iff hd he).mpr
    (exercise_7_11 hd ((rudinKeislerTypeLE_classes hd he).mp hAB)
      ((rudinKeislerTypeLE_classes he hd).mp hBA))

/-- **Source:** Jech, Chapter 7, the internal Rudin–Keisler partial ordering, p.87.
**Definition:** The comparison graph is the bounded set of pairs of types satisfying the quotient order.
**Rationale:** Both the ordered carrier and its comparison relation are sets.
**Formalization:** The preceding reflexivity, transitivity and antisymmetry laws transfer through its exact graph-membership equation. -/
noncomputable def rudinKeislerTypeOrder : V :=
  relationGraph RudinKeislerTypeLE rudinKeislerTypes

/-- **Source:** Jech, Chapter 7, precise set-coded ordering assertion after Exercise 7.11, p.87.
**Statement:** The internal quotient comparison is a relation on the type carrier and is reflexive, transitive and antisymmetric there.
**Proof:** Transfer the three proved type-comparison laws using bounded relation-graph membership.
**Formalization:** This states the full non-strict partial-order assertion for the actual internal relation. -/
theorem rudinKeislerTypeOrder_partialOrder :
    IsRelationOn (rudinKeislerTypeOrder : V) rudinKeislerTypes ∧
    (∀ A, A ∈ˢ (rudinKeislerTypes : V) → kpair A A ∈ˢ rudinKeislerTypeOrder) ∧
    (∀ A B C, A ∈ˢ (rudinKeislerTypes : V) → B ∈ˢ rudinKeislerTypes → C ∈ˢ rudinKeislerTypes →
      kpair A B ∈ˢ rudinKeislerTypeOrder → kpair B C ∈ˢ rudinKeislerTypeOrder →
      kpair A C ∈ˢ rudinKeislerTypeOrder) ∧
    (∀ A B, A ∈ˢ (rudinKeislerTypes : V) → B ∈ˢ rudinKeislerTypes →
      kpair A B ∈ˢ rudinKeislerTypeOrder → kpair B A ∈ˢ rudinKeislerTypeOrder → A = B) := by
  refine ⟨relationGraph_isRelationOn _ _,?_,?_,?_⟩
  · intro A hA
    exact relationHolds_graph.mpr ⟨hA,hA,RudinKeislerTypeLE.refl hA⟩
  · intro A B C hA hB hC hAB hBC
    exact relationHolds_graph.mpr ⟨hA,hC,RudinKeislerTypeLE.trans hA hB hC
      (relationHolds_graph.mp hAB).2.2 (relationHolds_graph.mp hBC).2.2⟩
  · intro A B hA hB hAB hBA
    exact RudinKeislerTypeLE.antisymm hA hB
      (relationHolds_graph.mp hAB).2.2 (relationHolds_graph.mp hBA).2.2

end Jech.Chapter07
