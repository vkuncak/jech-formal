import Jech.Chapter11.AnalyticPreimages

/-!
# Combining analytic families

The countable closure theorems apply to actual natural-indexed
sequences. Sometimes a naturally occurring family is indexed by
another countable set, such as the finite natural sequences. A single
given bijection with the natural numbers reindexes that family and
preserves its union. There is no choice of a separate enumeration for
each member of the family.

We will also use rectangles whose two factors are analytic. Such a
rectangle is the intersection of the two inverse images under the
coordinate projections. Since products of Polish spaces are Polish,
continuous inverse-image closure and binary-intersection closure
show that these rectangles are analytic. These facts make it possible
to analyze a Suslin scheme one finite level at a time.

<details class="proof" markdown="1">
<summary>Proof of the family and rectangle laws</summary>

Repeat two sets in a natural sequence to obtain binary union and
intersection closure from the countable theorems. For a countably
indexed family, invert one witnessing bijection to enumerate the
indices, form the corresponding value sequence, and check that its
range is exactly the original image family. For rectangles, the two
projection inverse images are analytic and their intersection is
exactly the Cartesian product of the specified subsets.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, finite analytic closure following Lemma 11.7, p.144.
**Statement:** The union of two analytic subsets of a Polish space is analytic.
**Proof:** Use the actual two-value natural sequence and the proved countable-union theorem.
**Formalization:** Includes coincident and empty sets. -/
theorem analytic_union (hCC : CountableChoice V) {T X A B : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A) (hB : IsAnalytic T X B) :
    IsAnalytic T X (binUnion A B) := by
  have h := analytic_countable_union hCC hP
    (twoSetSequence_function (mem_analyticSets.mpr hA) (mem_analyticSets.mpr hB))
  rwa [twoSetSequence_union] at h

/-- **Source:** Jech, finite analytic closure following Lemma 11.7, p.144.
**Statement:** The intersection of two analytic subsets of a Polish space is analytic.
**Proof:** Use the two-value sequence and identify its relative intersection with the binary intersection.
**Formalization:** Carrier bounds are supplied by analyticity. -/
theorem analytic_intersection (hCC : CountableChoice V) {T X A B : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A) (hB : IsAnalytic T X B) :
    IsAnalytic T X (inter A B) := by
  have h := analytic_countable_intersection hCC hP
    (twoSetSequence_function (mem_analyticSets.mpr hA) (mem_analyticSets.mpr hB))
  rw [twoSetSequence_range] at h
  have he : familyInter X (upair A B) = inter A B := by
    apply ext
    intro x
    constructor
    · intro hx
      have hh := (mem_familyInter.mp hx).2
      exact mem_inter.mpr ⟨hh A (mem_upair.mpr (Or.inl rfl)),
        hh B (mem_upair.mpr (Or.inr rfl))⟩
    · intro hx
      refine mem_familyInter.mpr ⟨hA.1 x (mem_inter.mp hx).1, ?_⟩
      intro C hC
      rcases mem_upair.mp hC with rfl | rfl
      · exact (mem_inter.mp hx).1
      · exact (mem_inter.mp hx).2
  exact he ▸ h

/-- **Source:** Jech, countably indexed analytic unions in the Suslin argument, p.144.
**Statement:** The union of an analytic family indexed by one supplied
countable carrier is analytic.
**Proof:** Reindex by the inverse of its actual bijection with omega,
verify exact equality of range families, and apply countable-union closure.
**Formalization:** The family is the Replacement image of the stated value rule;
no enumeration is chosen independently for any of its members. -/
theorem analytic_countable_image_union (hCC : CountableChoice V) {T X I : V}
    (hP : IsPolishSpace T X) (hI : CountableSet I) (F : V → V)
    (hF : ∀ i, i ∈ˢ I → IsAnalytic T X (F i)) :
    IsAnalytic T X (sUnion (image F I)) := by
  obtain ⟨e, he⟩ := hI
  have hi := inverse_isBijectionFrom he
  let G := graph omega (fun n => F (value (Jech.Chapter01.inverse e) n))
  have hG : IsFunctionFrom G omega (analyticSets T X) :=
    graph_isFunctionFrom (fun _ hn => mem_analyticSets.mpr (hF _ (function_value_mem hi.1 hn)))
  have hr : ran G = image F I := by
    rw [ran_graph_eq_image]
    apply ext
    intro A
    constructor
    · intro hA
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
      exact mem_image.mpr ⟨_, function_value_mem hi.1 hn, rfl⟩
    · intro hA
      obtain ⟨i, hiI, rfl⟩ := mem_image.mp hA
      exact mem_image.mpr ⟨value e i, function_value_mem he.1 hiI,
        by rw [bijection_inverse_value he hiI]⟩
  exact hr ▸ analytic_countable_union hCC hP hG

/-- **Source:** Jech, product witnesses in the analytic Suslin closure argument, p.144.
**Statement:** A rectangle with analytic factors in Polish spaces is analytic in their product.
**Proof:** Intersect the analytic inverse images under the two continuous projections.
**Formalization:** Uses the actual product topology and verifies equality with the Cartesian product. -/
theorem analytic_product (hCC : CountableChoice V) {T X S Y A B : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y)
    (hA : IsAnalytic T X A) (hB : IsAnalytic S Y B) :
    IsAnalytic (productTopology T X S Y) (prod X Y) (prod A B) := by
  have h1 := analytic_continuous_preimage (polish_product hP hQ) hP
    (firstProjection_continuous hP.1 hQ.1) hA
  have h2 := analytic_continuous_preimage (polish_product hP hQ) hQ
    (secondProjection_continuous hP.1 hQ.1) hB
  rw [firstProjection_preimage hA.1] at h1
  rw [secondProjection_preimage hB.1] at h2
  have he : inter (prod A Y) (prod X B) = prod A B := by
    apply ext
    intro p
    constructor
    · intro hp
      obtain ⟨a, ha, y, _, rfl⟩ := mem_prod.mp (mem_inter.mp hp).1
      exact kpair_mem_prod.mpr ⟨ha, (kpair_mem_prod.mp (mem_inter.mp hp).2).2⟩
    · intro hp
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
      exact mem_inter.mpr ⟨kpair_mem_prod.mpr ⟨ha, hB.1 b hb⟩,
        kpair_mem_prod.mpr ⟨hA.1 a ha, hb⟩⟩
  exact he ▸ analytic_intersection hCC (polish_product hP hQ) h1 h2

end Jech.Chapter11
