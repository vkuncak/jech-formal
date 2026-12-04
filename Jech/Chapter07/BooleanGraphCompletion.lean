import Jech.Chapter07.BooleanGraphBounded
import Jech.Chapter07.BooleanGraphHomomorphisms
import Jech.Chapter07.BooleanCompletionUniqueness

/-!
# Completion of a coded Boolean algebra

The target is the set of regular cuts of the positive carrier.
Its graph operations are regularized union, intersection and
orthogonality. The principal-cut graph embeds the source with
dense image, and bounded families of regular cuts have their
supremum and infimum in the same target.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, completions and Theorem 7.13, pp. 82–83.
**Definition:** A Boolean graph completion is an embedding into a valid complete
code with dense image.
**Rationale:** Positivity and comparison in the density condition are taken in the
completed algebra.
**Formalization:** The image is the range of the actual embedding graph. -/
structure IsBooleanGraphCompletion (B : V) {C : V} (hC : IsBooleanGraph C) (f : V) : Prop where
  embedding : IsBooleanGraphEmbedding B C f
  complete : IsCompleteBooleanAlgebra hC.toIsBooleanAlgebraOn
  dense : IsDenseBooleanSubset hC.toIsBooleanAlgebraOn (ran f)

/-- **Source:** Jech, Chapter 7, completions and Theorem 7.13, pp. 82–83.
**Statement:** For valid codes, graph completion agrees with completion of the evaluated operations.
**Proof:** Translate the embedding condition and retain the predicate on bounds and density.
**Formalization:** Both statements use the same graph and the same two carriers. -/
theorem isBooleanGraphCompletion_iff {B C f : V} (hB : IsBooleanGraph B) (hC : IsBooleanGraph C) :
    IsBooleanGraphCompletion B hC f ↔ IsBooleanCompletion hB.toIsBooleanAlgebraOn hC.toIsBooleanAlgebraOn f :=
  ⟨fun h => ⟨(isBooleanGraphEmbedding_iff hB hC).mp h.embedding, h.complete, h.dense⟩,
    fun h => ⟨(isBooleanGraphEmbedding_iff hB hC).mpr h.embedding, h.complete, h.dense⟩⟩

namespace BooleanGraph

variable {B : V}

/-- **Source:** Jech, Chapter 7, Theorem 7.13, p. 83.
**Definition:** The bounded graph code of the algebra of regular cuts of a given code.
**Rationale:** The cut carrier is closed under regularized union, intersection and
orthogonality.
**Formalization:** The target operation graphs are separated from products of the cut carrier. -/
noncomputable def completion (hB : IsBooleanGraph B) : V :=
  ofBoundedOperations (regularCutAlgebra hB.toIsBooleanAlgebraOn) empty (booleanPositive (carrier B) (zero B))
    (regularCutJoin hB.toIsBooleanAlgebraOn) inter (booleanOrthogonal hB.toIsBooleanAlgebraOn)

/-- **Source:** Jech, Chapter 7, Theorem 7.13, p. 83.
**Statement:** The bounded completion code equals the encoding of the existing regular-cut operations.
**Proof:** These operations are closed on the same carrier, so their bounded graphs
equal their Replacement graphs.
**Formalization:** This equality compares whole algebra codes. -/
theorem completion_eq_ofOperations (hB : IsBooleanGraph B) :
    completion hB = ofOperations (regularCutAlgebra hB.toIsBooleanAlgebraOn) empty
      (booleanPositive (carrier B) (zero B)) (regularCutJoin hB.toIsBooleanAlgebraOn)
      inter (booleanOrthogonal hB.toIsBooleanAlgebraOn) :=
  ofBoundedOperations_eq (regularCut_isBooleanAlgebra hB.toIsBooleanAlgebraOn)

/-- **Source:** Jech, Chapter 7, Theorem 7.13, p. 83.
**Statement:** The graph completion has the original regular-cut carrier.
**Proof:** Read the first coordinate of the bounded graph tuple.
**Formalization:** The carrier is separated from the power set of the positive elements. -/
@[simp] theorem carrier_completion (hB : IsBooleanGraph B) :
    carrier (completion hB) = regularCutAlgebra hB.toIsBooleanAlgebraOn := by
  simp [completion, ofBoundedOperations]

/-- **Source:** Jech, Chapter 7, Theorem 7.13, p. 83.
**Statement:** Zero of the graph completion is the empty cut.
**Proof:** Read the designated zero coordinate of the tuple.
**Formalization:** The empty cut is the actual empty set. -/
@[simp] theorem zero_completion (hB : IsBooleanGraph B) : zero (completion hB) = empty := by
  simp [completion, ofBoundedOperations]

/-- **Source:** Jech, Chapter 7, Theorem 7.13, p. 83.
**Statement:** The bounded graph completion is a valid Boolean algebra code.
**Proof:** Apply the Boolean laws for the regular-cut carrier to its bounded graph encoding.
**Formalization:** The proof includes each operation graph's exact function condition. -/
theorem isBooleanGraph_completion (hB : IsBooleanGraph B) : IsBooleanGraph (completion hB) :=
  isBooleanGraph_ofBoundedOperations (regularCut_isBooleanAlgebra hB.toIsBooleanAlgebraOn)

/-- **Source:** Jech, Chapter 7, completion embedding in Theorem 7.13, p. 83.
**Definition:** The bounded graph sending an element to its principal cut.
**Rationale:** Principal cuts recover the original algebra inside the completion.
**Formalization:** The map is separated from the product of source and cut carriers. -/
noncomputable def completionMap (hB : IsBooleanGraph B) : V :=
  boundedGraph (carrier B) (carrier (completion hB)) (booleanPrincipalCut hB.toIsBooleanAlgebraOn)

/-- **Source:** Jech, Chapter 7, completion embedding in Theorem 7.13, p. 83.
**Statement:** The bounded principal-cut graph equals the existing completion embedding graph.
**Proof:** Every principal cut of a carrier member is regular, giving the required range bound.
**Formalization:** Equality of internal functions retains their evaluations on the source. -/
theorem completionMap_eq (hB : IsBooleanGraph B) :
    completionMap hB = booleanCompletionMap hB.toIsBooleanAlgebraOn := by
  unfold completionMap booleanCompletionMap
  apply boundedGraph_eq_graph
  intro x hx
  rw [carrier_completion]
  exact mem_regularCutAlgebra.mpr (booleanPrincipalCut_isRegular hx)

/-- **Source:** Jech, Chapter 7, completion embedding in Theorem 7.13, p. 83.
**Statement:** The principal-cut map is a Boolean graph embedding.
**Proof:** Compare both the target code and the map with the established
operation-preserving injection.
**Formalization:** The map uses the actual graph of principal cuts. -/
theorem completionMap_embedding (hB : IsBooleanGraph B) :
    IsBooleanGraphEmbedding B (completion hB) (completionMap hB) := by
  let hA := hB.toIsBooleanAlgebraOn
  have he := booleanCompletionMap_embedding hA
  rw [completion_eq_ofOperations hB, completionMap_eq hB]
  refine ⟨?_, he.2⟩
  have hh := (isBooleanGraphHomomorphism_ofOperations_iff hA (regularCut_isBooleanAlgebra hA)).mpr he.1
  rwa [hB.ofOperations_eq] at hh

private theorem completion_order_agrees (hB : IsBooleanGraph B)
    {x y : V} (hx : x ∈ˢ regularCutAlgebra hB.toIsBooleanAlgebraOn)
    (hy : y ∈ˢ regularCutAlgebra hB.toIsBooleanAlgebraOn) :
    BooleanLE (zero (completion hB)) (meet (completion hB)) (neg (completion hB)) x y ↔
      BooleanLE empty inter (booleanOrthogonal hB.toIsBooleanAlgebraOn) x y := by
  change meet (completion hB) x (neg (completion hB) y) = zero (completion hB) ↔
    inter x (booleanOrthogonal hB.toIsBooleanAlgebraOn y) = empty
  rw [completion_eq_ofOperations hB, zero_ofOperations, neg_ofOperations hy,
    meet_ofOperations hx (regularCutAlgebra_neg hy)]

/-- **Source:** Jech, Chapter 7, completion order in Theorem 7.13, p. 83.
**Statement:** The Boolean order of the graph completion is inclusion of regular cuts.
**Proof:** The bounded operation graphs agree with their stated regular-cut operations.
**Formalization:** Comparison is evaluated at members of the actual graph carrier. -/
theorem completion_le_iff_subset (hB : IsBooleanGraph B)
    {x y : V} (hx : x ∈ˢ carrier (completion hB)) (hy : y ∈ˢ carrier (completion hB)) :
    BooleanLE (zero (completion hB)) (meet (completion hB)) (neg (completion hB)) x y ↔ x ⊆ˢ y := by
  rw [carrier_completion] at hx hy
  exact (completion_order_agrees hB hx hy).trans (regularCut_le_iff_subset hx hy)

/-- **Source:** Jech, Chapter 7, arbitrary sums in Theorem 7.13, p. 83.
**Statement:** A family of cuts has its regularized union as supremum in the graph completion.
**Proof:** The regular-cut supremum property transfers through agreement of the orders.
**Formalization:** Union and regularization are applied to actual internal sets. -/
theorem completion_supremum (hB : IsBooleanGraph B) {F : V} (hF : F ⊆ˢ carrier (completion hB)) :
    IsBooleanSupremum (isBooleanGraph_completion hB).toIsBooleanAlgebraOn F
      (booleanRegularization hB.toIsBooleanAlgebraOn (sUnion F)) := by
  have hF' : F ⊆ˢ regularCutAlgebra hB.toIsBooleanAlgebraOn := by simpa only [carrier_completion] using hF
  have hs := regularCut_supremum hF'
  have hs' := hs.2.1
  refine ⟨hF, by simpa only [carrier_completion] using hs', ?_, ?_⟩
  · intro x hx
    exact (completion_order_agrees hB (hF' x hx) hs').mpr (hs.2.2.1 x hx)
  · intro b hb hub
    rw [carrier_completion] at hb
    exact (completion_order_agrees hB hs' hb).mpr
      (hs.2.2.2 b hb (fun x hx => (completion_order_agrees hB (hF' x hx) hb).mp (hub x hx)))

/-- **Source:** Jech, Chapter 7, arbitrary products in Theorem 7.13, p. 83.
**Statement:** A family of cuts has its relative intersection as infimum in the graph completion.
**Proof:** The regular-cut infimum property transfers through agreement of the orders.
**Formalization:** Intersection is bounded by the positive carrier, including for an empty family. -/
theorem completion_infimum (hB : IsBooleanGraph B) {F : V} (hF : F ⊆ˢ carrier (completion hB)) :
    IsBooleanInfimum (isBooleanGraph_completion hB).toIsBooleanAlgebraOn F
      (familyInter (booleanPositive (carrier B) (zero B)) F) := by
  have hF' : F ⊆ˢ regularCutAlgebra hB.toIsBooleanAlgebraOn := by simpa only [carrier_completion] using hF
  have hp := regularCut_infimum hF'
  have hp' := hp.2.1
  refine ⟨hF, by simpa only [carrier_completion] using hp', ?_, ?_⟩
  · intro x hx
    exact (completion_order_agrees hB hp' (hF' x hx)).mpr (hp.2.2.1 x hx)
  · intro b hb hlb
    rw [carrier_completion] at hb
    exact (completion_order_agrees hB hb hp').mpr
      (hp.2.2.2 b hb (fun x hx => (completion_order_agrees hB hb (hF' x hx)).mp (hlb x hx)))

/-- **Source:** Jech, Chapter 7, density in Theorem 7.13, p. 83.
**Statement:** The image of the bounded principal-cut graph is dense in the graph completion.
**Proof:** The known density of the principal cuts applies under agreement of the target orders.
**Formalization:** Density concerns the actual range of the internal map. -/
theorem completionMap_dense (hB : IsBooleanGraph B) :
    IsDenseBooleanSubset (isBooleanGraph_completion hB).toIsBooleanAlgebraOn (ran (completionMap hB)) := by
  rw [completionMap_eq hB]
  have hh := booleanCompletionMap_dense hB.toIsBooleanAlgebraOn
  refine ⟨by simpa only [carrier_completion] using hh.1, ?_⟩
  intro b hb hz
  have hb' := hb
  rw [carrier_completion] at hb'
  have hz' : b ≠ empty := by simpa only [zero_completion] using hz
  obtain ⟨d, hd, hdz, hle⟩ := hh.2 b hb' hz'
  exact ⟨d, hd, by simpa only [zero_completion] using hdz,
    (completion_order_agrees hB (hh.1 d hd) hb').mpr hle⟩

/-- **Source:** Jech, Chapter 7, Theorem 7.13, p. 83.
**Statement:** The principal-cut embedding exhibits a completion of the given Boolean code.
**Proof:** Combine the embedding, arbitrary bounds and density in the cut carrier.
**Formalization:** This gives concrete internal codes and a map between their carriers. -/
theorem completion_isCompletion (hB : IsBooleanGraph B) :
    IsBooleanGraphCompletion B (isBooleanGraph_completion hB) (completionMap hB) :=
  ⟨completionMap_embedding hB,
    fun _ hF => ⟨⟨_, completion_supremum hB hF⟩, ⟨_, completion_infimum hB hF⟩⟩,
    completionMap_dense hB⟩

variable {C D f g k : V}

/-- **Source:** Jech, Chapter 7, Lemma 7.12 and equation (7.23), p. 82.
**Definition:** The canonical comparison graph between two completions of a coded algebra.
**Rationale:** A point is reconstructed from the original members below it.
**Formalization:** The earlier comparison construction evaluates the given codes' operations. -/
noncomputable def completionIsomorphism (hB : IsBooleanGraph B) (hC : IsBooleanGraph C)
    (hD : IsBooleanGraph D) (f g : V) : V :=
  booleanCompletionIsomorphism hB.toIsBooleanAlgebraOn hC.toIsBooleanAlgebraOn hD.toIsBooleanAlgebraOn f g

/-- **Source:** Jech, Chapter 7, Lemma 7.12, p. 82.
**Statement:** The canonical comparison is a Boolean graph isomorphism of any two completions.
**Proof:** The completion and isomorphism predicates agree on the evaluated operations.
**Formalization:** The isomorphism is a graph between the actual target carriers. -/
theorem completionIsomorphism_isomorphism (hB : IsBooleanGraph B)
    {hC : IsBooleanGraph C} {hD : IsBooleanGraph D}
    (hf : IsBooleanGraphCompletion B hC f) (hg : IsBooleanGraphCompletion B hD g) :
    IsBooleanGraphIsomorphism C D (completionIsomorphism hB hC hD f g) :=
  (isBooleanGraphIsomorphism_iff hC hD).mpr
    (booleanCompletionIsomorphism_isomorphism ((isBooleanGraphCompletion_iff hB hC).mp hf)
      ((isBooleanGraphCompletion_iff hB hD).mp hg))

/-- **Source:** Jech, Chapter 7, Lemma 7.12 and equation (7.23), p. 82.
**Statement:** Composing the first embedding with the comparison yields the second embedding.
**Proof:** Both graphs have exact source domain and the earlier extension theorem gives
pointwise agreement at every carrier member.
**Formalization:** The commuting condition is an equality of internal graphs. -/
theorem completionIsomorphism_compose (hB : IsBooleanGraph B)
    {hC : IsBooleanGraph C} {hD : IsBooleanGraph D}
    (hf : IsBooleanGraphCompletion B hC f) (hg : IsBooleanGraphCompletion B hD g) :
    compose (completionIsomorphism hB hC hD f g) f = g := by
  have hf' := (isBooleanGraphCompletion_iff hB hC).mp hf
  have hg' := (isBooleanGraphCompletion_iff hB hD).mp hg
  have hi := (booleanCompletionIsomorphism_bijective hf' hg').1
  have hcomp := compose_isFunctionFrom hi hf.embedding.1.function
  have hfun := hg.embedding.1.function
  apply function_ext hcomp.1 hfun.1 (hcomp.2.1.trans hfun.2.1.symm)
  intro x hx
  rw [hcomp.2.1] at hx
  exact (value_compose_from hi hf.embedding.1.function hx).trans
    (booleanCompletionIsomorphism_extends hf' hg' hx)

/-- **Source:** Jech, Chapter 7, Lemma 7.12, p. 82.
**Statement:** Any Boolean graph isomorphism commuting with the completion embeddings is the canonical one.
**Proof:** Evaluate the commuting equation on the source and apply uniqueness on the evaluated operations.
**Formalization:** The conclusion identifies the whole comparison graph. -/
theorem completionIsomorphism_unique (hB : IsBooleanGraph B)
    {hC : IsBooleanGraph C} {hD : IsBooleanGraph D}
    (hf : IsBooleanGraphCompletion B hC f) (hg : IsBooleanGraphCompletion B hD g)
    (hk : IsBooleanGraphIsomorphism C D k) (hcomm : compose k f = g) :
    k = completionIsomorphism hB hC hD f g := by
  have hk' := (isBooleanGraphIsomorphism_iff hC hD).mp hk
  apply booleanCompletionIsomorphism_unique ((isBooleanGraphCompletion_iff hB hC).mp hf)
    ((isBooleanGraphCompletion_iff hB hD).mp hg) hk'
  intro x hx
  rw [← value_compose_from hk'.1.function hf.embedding.1.function hx, hcomm]

end BooleanGraph
end Jech.Chapter07
