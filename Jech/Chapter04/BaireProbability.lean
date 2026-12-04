import Jech.Chapter04.CantorProbability
import Jech.Chapter04.BaireUnaryTopology
import Jech.Chapter04.DyadicCylinderWeightsBridge

/-!
# A complete probability measure on Baire space

## Reading natural entries as binary blocks

The book assigns a finite natural prefix $s$ the probability

$$\prod_{k<n}2^{-(s(k)+1)},\qquad n=\operatorname{dom}(s).$$

The extra one has a concrete meaning. Encode a natural entry $j$
as $j$ zeros followed by a one. Its block therefore specifies
$j+1$ fair binary decisions. Concatenating the blocks of a finite
prefix specifies a binary prefix whose length is the sum of those
digit-plus-one contributions.

The preceding unary construction gives an actual bijection between
Baire space and the binary paths with infinitely many ones. The
remaining binary paths are eventually zero and form an at most
countable set. They have zero probability in the constructed fair
binary measure.

We use the existing total run-length decoder on all Cantor points.
Its arbitrary totalized behavior on the exceptional null set does
not affect cylinder probabilities. Taking inverse images under its
actual graph transports the complete binary measure to an actual
complete probability measure on Baire space. This constructs the
measure promised by the book, including its measurable family and
countable additivity.

<details class="proof" markdown="1">
<summary>Why the transfer preserves the advertised cylinders</summary>

Outside the eventual-zero exception, a decoded point extends $s$
exactly when the binary point extends the complete unary code of
$s$. Thus the full inverse image of a Baire cylinder agrees with
that binary cylinder outside a null set. The two sets have the
same outer measure. Because the binary cylinder is measurable,
completeness also makes the full inverse image measurable.

The measurable inverse-image family is a sigma-algebra. It contains
all Baire cylinders and hence, by the countable cylinder basis,
all open and all Borel sets. Countable additivity and completeness
follow from the proved pushforward theorems. The whole target has
the whole Cantor space as inverse image, so total mass is one.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, realization of product probability
in equation (4.10), p.44. **Definition:** The decoder graph applies
the proved total run-length decoder to every Cantor point.
**Rationale:** A total internal graph permits measure transport.
**Formalization:** Its values on the countable exception are retained
and shown irrelevant through null-set invariance. -/
noncomputable def baireProbabilityDecoder : V := graph cantorSpace cantorUnaryDecode

/-- **Source:** Jech, Chapter 4, the map transporting probability,
p.44. **Statement:** The decoder graph maps Cantor space to Baire
space. **Proof:** Every totalized decoder value is an actual omega
sequence of naturals. **Formalization:** Establishes exact source
domain and target range inclusion. -/
theorem baireProbabilityDecoder_function :
    IsFunctionFrom (baireProbabilityDecoder : V) cantorSpace baireSpace :=
  graph_isFunctionFrom (fun g _ => cantorUnaryDecode_mem g)

/-- **Source:** Jech, Chapter 4, evaluation of the probability coding
map, p.44. **Statement:** The graph evaluates to the specified decoder
at each Cantor point. **Proof:** Evaluate its defining graph.
**Formalization:** The domain membership premise is explicit. -/
theorem baireProbabilityDecoder_value {g : V} (hg : g ∈ˢ (cantorSpace : V)) :
    value baireProbabilityDecoder g = cantorUnaryDecode g :=
  value_graph_on _ _ hg

/-- **Source:** Jech, Chapter 4, full target of product probability,
p.44. **Statement:** The decoder graph maps onto all Baire points.
**Proof:** Unary-encode any Baire point and use the proved decoding
inverse. **Formalization:** Surjectivity concerns the actual graph,
including all target sequences. -/
theorem baireProbabilityDecoder_onto :
    IsFunctionOnto (baireProbabilityDecoder : V) cantorSpace baireSpace := by
  refine ⟨baireProbabilityDecoder_function, Subset.antisymm
    baireProbabilityDecoder_function.2.2 ?_⟩
  intro f hf
  have hg := baireUnary_mem_cantor f
  have hmap := baireProbabilityDecoder_function (V := V)
  have h := value_mem_ran hmap.1 (hmap.2.1.symm ▸ hg)
  rw [baireProbabilityDecoder_value hg, cantorUnaryDecode_encode hf] at h
  exact h

/-- **Source:** Jech, Chapter 4, negligible exception in unary
probability coding, p.44. **Statement:** The binary paths outside
the infinitely-many-ones carrier have outer probability zero.
**Proof:** Their actual carrier is at most countable, and all binary
singletons are null. **Formalization:** No assumption about a product
measure or almost-sure coding is used. -/
theorem cantorUnaryException_null (hCC : CountableChoice V) :
    value (cantorOuterMeasure : V) (diff cantorSpace cantorInfinitelyManyOnes) = realZero :=
  cantor_countable_outer_null hCC sep_subset
    cantorInfinitelyManyOnes_complement_atMostCountable

private theorem unary_cylinder_agreement {s g : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (hg : g ∈ˢ (cantorSpace : V))
    (hgood : ¬ g ∈ˢ diff cantorSpace cantorInfinitelyManyOnes) :
    g ∈ˢ cantorCylinder (unaryFinite s) ↔
      g ∈ˢ inverseImage baireProbabilityDecoder (baireCylinder s) := by
  classical
  have hgI : g ∈ˢ (cantorInfinitelyManyOnes : V) := by
    apply Classical.byContradiction
    intro hnot
    exact hgood (mem_diff.mpr ⟨hg, hnot⟩)
  rw [preimage_mem_iff baireProbabilityDecoder_function,
    baireProbabilityDecoder_value hg, and_iff_right hg]
  exact (cantorUnaryDecode_cylinder_iff hs hgI).symm

/-- **Source:** Jech, Chapter 4, measurability of the product-cylinder
preimages, p.44. **Statement:** The decoder preimage of every Baire
cylinder is binary-measurable. **Proof:** It agrees with the encoded
binary cylinder outside the proved null exception.
**Formalization:** Completeness is applied through the established
Caratheodory invariance under null changes. -/
theorem baireCylinder_preimage_measurable (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    inverseImage baireProbabilityDecoder (baireCylinder s) ∈ˢ (cantorMeasurableSets : V) := by
  apply mem_caratheodorySets.mpr
  exact IsCaratheodoryMeasurable.of_agree_off_null (cantorOuter_isOuterMeasure hCC)
    (cantor_cylinder_measurable hCC (unaryFinite_mem s))
    (preimage_subset baireProbabilityDecoder_function _) sep_subset (cantorUnaryException_null hCC)
    (fun g hg hgood => unary_cylinder_agreement hs hg hgood)

/-- **Source:** Jech, Chapter 4, exact transfer of cylinder masses,
equation (4.10), p.44. **Statement:** The decoder preimage of a Baire
cylinder has the binary weight of its complete unary prefix.
**Proof:** Null-set agreement preserves the outer value, and the
encoded binary cylinder has its calibrated weight.
**Formalization:** The exception is accounted for explicitly, including
the empty-prefix case. -/
theorem baireCylinder_preimage_outer_value (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (cantorOuterMeasure : V) (inverseImage baireProbabilityDecoder (baireCylinder s)) =
      cantorCylinderWeight (unaryFinite s) := by
  rw [← cantorOuter_cylinder (unaryFinite_mem s)]
  exact ((cantorOuter_isOuterMeasure hCC).eq_of_agree_off_null
    (show cantorCylinder (unaryFinite s) ⊆ˢ (cantorSpace : V) from sep_subset)
    (preimage_subset baireProbabilityDecoder_function _) sep_subset (cantorUnaryException_null hCC)
    (fun g hg hgood => unary_cylinder_agreement hs hg hgood)).symm

/-- **Source:** Jech, Chapter 4, measurable family for the probability
on Baire space, p.44. **Definition:** A Baire-space subset is measurable
when its full decoder preimage is binary-measurable.
**Rationale:** This is the natural complete pushforward domain.
**Formalization:** It is an actual separated family of subsets of the
internal Baire carrier. -/
noncomputable def baireMeasurableSets : V :=
  pushforwardMeasurableSets baireProbabilityDecoder cantorMeasurableSets baireSpace

/-- **Source:** Jech, Chapter 4, probability measure satisfying (4.10),
p.44. **Definition:** The measure graph assigns a measurable Baire
set the binary probability of its decoder preimage.
**Rationale:** The actual pushforward graph transports all measure laws.
**Formalization:** The domain and extended nonnegative values remain
sets in the same universe as the sequence spaces. -/
noncomputable def baireMeasure : V :=
  pushforwardMeasure cantorMeasure cantorMeasurableSets baireProbabilityDecoder baireSpace

/-- **Source:** Jech, Chapter 4, sigma-algebra of product-measurable
sets, p.44. **Statement:** The defined Baire measurable family is a
sigma-algebra. **Proof:** Apply inverse-image preservation of countable
unions and complements. **Formalization:** Uses the already constructed
binary sigma-algebra and the actual total decoder graph. -/
theorem baire_measurable_sigmaAlgebra (hCC : CountableChoice V) :
    IsSigmaAlgebra (baireMeasurableSets : V) baireSpace :=
  pushforward_sigmaAlgebra baireProbabilityDecoder_function (cantor_measurable_sigmaAlgebra hCC)

/-- **Source:** Jech, Chapter 4, measurable basic neighborhoods for
product probability, p.44. **Statement:** Every finite Baire cylinder
belongs to the actual measurable family.
**Proof:** It is a carrier subset with the proved measurable decoder
preimage. **Formalization:** Applies to the internal finite-natural
sequence carrier. -/
theorem baire_cylinder_measurable (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    baireCylinder s ∈ˢ (baireMeasurableSets : V) :=
  mem_pushforwardMeasurableSets.mpr ⟨sep_subset, baireCylinder_preimage_measurable hCC hs⟩

/-- **Source:** Jech, Chapter 4, open sets in the product-measurable
family, p.44. **Statement:** Every Baire-open set is measurable.
**Proof:** The family contains its countable cylinder basis and is a
sigma-algebra. **Formalization:** The basis subfamily witnessing each
open union is formed by Separation, with no neighborhood choices. -/
theorem baire_open_measurable (hCC : CountableChoice V) :
    (baireTopology : V) ⊆ˢ baireMeasurableSets := by
  apply (baire_measurable_sigmaAlgebra hCC).contains_opens_of_countable_basis
    baire_isBasis (atMostCountable_image (Or.inr finiteSequences_omega_countable) baireCylinder)
  intro U hU
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hU
  exact baire_cylinder_measurable hCC hs

/-- **Source:** Jech, Chapter 4, Borel product probability, p.44.
**Statement:** Every Borel Baire-space set belongs to the constructed
measurable family. **Proof:** Apply Borel minimality to the proved
sigma-algebra containing all opens.
**Formalization:** The Borel inclusion is part of the construction,
not an additional assumed property of a putative measure. -/
theorem baire_borel_measurable (hCC : CountableChoice V) :
    borelSets (baireTopology : V) baireSpace ⊆ˢ baireMeasurableSets :=
  borel_minimal (baire_measurable_sigmaAlgebra hCC) (baire_open_measurable hCC)

/-- **Source:** Jech, Chapter 4, complete product probability, p.44.
**Statement:** The defined measure graph is a complete measure on
the defined Baire measurable family.
**Proof:** Transport the complete binary measure along the total
decoder. **Formalization:** This gives a complete extension of its
Borel restriction; no claim of a smaller completion domain is needed.
**Axiom note:** CountableChoice is used by the binary cover construction. -/
theorem baire_complete_measure (hCC : CountableChoice V) :
    IsCompleteMeasureOn (baireMeasure : V) baireMeasurableSets baireSpace :=
  pushforward_complete (cantor_complete_measure hCC) baireProbabilityDecoder_function

/-- **Source:** Jech, Chapter 4, product probability on the actual
Baire carrier, p.44. **Statement:** The defined graph is a probability
measure: it is countably additive and its whole-space value is one.
**Proof:** A probability measure remains normalized under pushforward.
**Formalization:** These laws concern the constructed graph on its
constructed sigma-algebra, not only cylinder weights. -/
theorem baire_probability_measure (hCC : CountableChoice V) :
    IsProbabilityMeasureOn (baireMeasure : V) baireMeasurableSets baireSpace :=
  pushforward_probability (cantor_probability_measure hCC) baireProbabilityDecoder_function

/-- **Source:** Jech, Chapter 4, unary length form of equation (4.10), p.44.
**Statement:** A Baire cylinder has the dyadic cut at the internal length of its unary encoding as its probability.
**Proof:** Evaluate the pushforward and use the exact null-exception cylinder law at the encoded finite domain.
**Formalization:** The exponent is the finite ordinal cutoff of the encoded graph. -/
theorem baire_cylinder_measure_unary_ordinal (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (baireMeasure : V) (baireCylinder s) = dyadicCylinderCut (unaryOrdinalLength s) := by
  rw [baireMeasure, pushforwardMeasure_value (baire_cylinder_measurable hCC hs)]
  rw [cantorMeasure, caratheodoryMeasure_value (cantorOuter_isOuterMeasure hCC)
    (baireCylinder_preimage_measurable hCC hs), baireCylinder_preimage_outer_value hCC hs]
  have hd := (unaryFinite_function_ordinal s).2.1
  rw [cantorCylinderWeight_of_domain (hd.symm ▸ unaryOrdinalLength_mem s), hd]

/-- **Source:** Jech, Chapter 4, numerical unary length form of equation (4.10), p.44.
**Statement:** A Baire cylinder has probability two to minus the numerical length of its complete unary encoding.
**Proof:** Compare the internal cutoff with its numerical length and the dyadic cut with its numerical formula.
**Formalization:** Retains the numeral-based probability statement for the same actual cylinder. -/
theorem baire_cylinder_measure_unary (hCC : CountableChoice V) {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (baireMeasure : V) (baireCylinder s) =
      realOfRat (1 / (2 ^ unaryLength s)) := by
  rw [baire_cylinder_measure_unary_ordinal hCC hs, dyadicCylinderCut_numeral (unaryOrdinalLength_mem s),
    unaryOrdinalLength_numeral, naturalValue_vnat]

end Jech.Chapter04
