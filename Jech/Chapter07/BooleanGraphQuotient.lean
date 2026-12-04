import Jech.Chapter05.PolynomialGraphQuotient
import Jech.Chapter07.BooleanGraphHomomorphisms
import Jech.Chapter07.BooleanIdealQuotients

/-!
# Boolean quotients coded by graphs

A proper congruence on a Boolean algebra partitions its carrier into
equivalence classes. The induced operation graphs pair classes with
the classes of the results of operations on representatives. The
canonical projection takes each member to its class. An ideal supplies
such a congruence through symmetric difference, and the ideal is the
kernel of the resulting projection.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem binaryCompat {A R f : V}
    (compatible : ∀ {x x' y y'}, x ∈ˢ A → x' ∈ˢ A → y ∈ˢ A → y' ∈ˢ A →
      kpair x x' ∈ˢ R → kpair y y' ∈ˢ R →
      kpair (value f (kpair x y)) (value f (kpair x' y')) ∈ˢ R) :
    ∀ x y x' y', x ∈ˢ A → y ∈ˢ A → x' ∈ˢ A → y' ∈ˢ A →
      kpair x x' ∈ˢ R → kpair y y' ∈ˢ R →
      kpair (value f (kpair x y)) (value f (kpair x' y')) ∈ˢ R :=
  fun _ _ _ _ hx hy hx' hy' hxx' hyy' => compatible hx hx' hy hy' hxx' hyy'

private theorem binary_agrees {A R f U W : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f (prod A A) A)
    (hcompat : ∀ {x x' y y'}, x ∈ˢ A → x' ∈ˢ A → y ∈ˢ A → y' ∈ˢ A →
      kpair x x' ∈ˢ R → kpair y y' ∈ˢ R →
      kpair (value f (kpair x y)) (value f (kpair x' y')) ∈ˢ R)
    (hU : U ∈ˢ quotient R A) (hW : W ∈ˢ quotient R A) :
    value (GraphQuotient.binary R A f) (kpair U W) =
      booleanQuotientBinary R A (fun x y => value f (kpair x y)) U W := by
  obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
  obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
  exact (GraphQuotient.binary_value hR hf (binaryCompat hcompat) hx hy).trans
    (booleanQuotientBinary_class hR (fun hx hy => function_value_mem hf (kpair_mem_prod.mpr ⟨hx, hy⟩))
      hcompat hx hy).symm

private theorem binary_eq_oldGraph {A R f : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f (prod A A) A)
    (hcompat : ∀ {x x' y y'}, x ∈ˢ A → x' ∈ˢ A → y ∈ˢ A → y' ∈ˢ A →
      kpair x x' ∈ˢ R → kpair y y' ∈ˢ R →
      kpair (value f (kpair x y)) (value f (kpair x' y')) ∈ˢ R) :
    GraphQuotient.binary R A f =
      booleanBinaryGraph (quotient R A) (booleanQuotientBinary R A (fun x y => value f (kpair x y))) := by
  have h := GraphQuotient.binary_isFunctionFrom hR hf (binaryCompat hcompat)
  apply function_ext h.1 (graph_isFunction _ _) (h.2.1.trans (dom_graph _ _).symm)
  intro p hp
  rw [h.2.1] at hp
  obtain ⟨U, hU, W, hW, rfl⟩ := mem_prod.mp hp
  exact (binary_agrees hR hf hcompat hU hW).trans (booleanBinaryGraph_value _ hU hW).symm

private theorem unary_agrees {A R f U : V} (hR : IsEquivalenceOn R A) (hf : IsFunctionFrom f A A)
    (hcompat : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R → kpair (value f x) (value f y) ∈ˢ R)
    (hU : U ∈ˢ quotient R A) :
    value (GraphQuotient.unary R A f) U = booleanQuotientUnary R A (value f) U := by
  obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
  exact (GraphQuotient.unary_value hR hf (fun _ _ => hcompat) hx).trans
    (booleanQuotientUnary_class hR (function_value_mem hf) hcompat hx).symm

private theorem unary_eq_oldGraph {A R f : V} (hR : IsEquivalenceOn R A) (hf : IsFunctionFrom f A A)
    (hcompat : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R → kpair (value f x) (value f y) ∈ˢ R) :
    GraphQuotient.unary R A f = graph (quotient R A) (booleanQuotientUnary R A (value f)) := by
  have h := GraphQuotient.unary_isFunctionFrom hR hf (fun _ _ => hcompat)
  apply function_ext h.1 (graph_isFunction _ _) (h.2.1.trans (dom_graph _ _).symm)
  intro U hU
  rw [h.2.1] at hU
  exact (unary_agrees hR hf hcompat hU).trans (value_graph_on _ _ hU).symm

namespace BooleanGraph

/-- **Source:** Jech, Chapter 7, quotient operations (7.17), p. 80.
**Definition:** Form a Boolean algebra code on the equivalence classes of a congruence.
**Rationale:** The Boolean operations descend to related representatives.
**Formalization:** The operation graphs are constructed on the actual Chapter 1
quotient. The constants are the classes of the original constants. -/
noncomputable def congruenceQuotient (B R : V) : V :=
  let A := carrier B
  encode (quotient R A) (equivClass R A (zero B)) (equivClass R A (one B))
    (GraphQuotient.binary R A (joinGraph B)) (GraphQuotient.binary R A (meetGraph B))
    (GraphQuotient.unary R A (negGraph B))

/-- **Source:** Jech, Chapter 7, quotient projection (7.18), p. 80.
**Definition:** The internal graph that takes each member to its congruence class.
**Rationale:** Every class occurs as an image of one of its members.
**Formalization:** The membership condition is separated from the carrier-quotient product. -/
noncomputable def congruenceProjection (B R : V) : V := GraphQuotient.projection R (carrier B)

variable {B R I : V}

/-- **Source:** Jech, Chapter 7, quotient carrier in (7.17), p. 80.
**Statement:** The quotient code has the original equivalence-class carrier.
**Proof:** Read the carrier coordinate of the tuple.
**Formalization:** This is equality with the actual Chapter 1 quotient. -/
@[simp] theorem carrier_congruenceQuotient : carrier (congruenceQuotient B R) = quotient R (carrier B) := by
  simp [congruenceQuotient]

/-- **Source:** Jech, Chapter 7, quotient constants in (7.17), p. 80.
**Statement:** The zero of the quotient code is the class of zero.
**Proof:** Read the zero coordinate of the tuple.
**Formalization:** The resulting constant is an actual equivalence class. -/
@[simp] theorem zero_congruenceQuotient :
    zero (congruenceQuotient B R) = equivClass R (carrier B) (zero B) := by
  simp [congruenceQuotient]

/-- **Source:** Jech, Chapter 7, quotient constants in (7.17), p. 80.
**Statement:** The unit of the quotient code is the class of the unit.
**Proof:** Read the unit coordinate of the tuple.
**Formalization:** The resulting constant is an actual equivalence class. -/
@[simp] theorem one_congruenceQuotient :
    one (congruenceQuotient B R) = equivClass R (carrier B) (one B) := by
  simp [congruenceQuotient]

/-- **Source:** Jech, Chapter 7, quotient laws in (7.17), p. 80.
**Statement:** A proper congruence on a valid Boolean code gives a valid quotient code.
**Proof:** The induced graphs agree with the established operations on all classes,
so the quotient algebra laws hold under evaluation.
**Formalization:** The quotient graphs have the exact domains of the indicated operations. -/
theorem isBooleanGraph_congruenceQuotient (hB : IsBooleanGraph B)
    (hR : IsBooleanCongruence hB.toIsBooleanAlgebraOn R) :
    IsBooleanGraph (congruenceQuotient B R) := by
  apply isBooleanGraph_encode _
    (GraphQuotient.binary_isFunctionFrom hR.equivalence hB.join_isFunction (binaryCompat hR.join_congr))
    (GraphQuotient.binary_isFunctionFrom hR.equivalence hB.meet_isFunction (binaryCompat hR.meet_congr))
    (GraphQuotient.unary_isFunctionFrom hR.equivalence hB.neg_isFunction (fun _ _ => hR.neg_congr))
  exact hR.quotientAlgebra.congr_operations
    (binary_agrees hR.equivalence hB.join_isFunction hR.join_congr)
    (binary_agrees hR.equivalence hB.meet_isFunction hR.meet_congr)
    (unary_agrees hR.equivalence hB.neg_isFunction hR.neg_congr)

/-- **Source:** Jech, Chapter 7, quotient join in (7.17), p. 80.
**Statement:** Joining the classes of two members gives the class of their join.
**Proof:** The two original members witness the pair in the induced join graph.
**Formalization:** Evaluation is at a pair of actual classes. -/
theorem join_congruenceQuotient (hB : IsBooleanGraph B)
    (hR : IsBooleanCongruence hB.toIsBooleanAlgebraOn R)
    {x y : V} (hx : x ∈ˢ carrier B) (hy : y ∈ˢ carrier B) :
    join (congruenceQuotient B R) (equivClass R (carrier B) x) (equivClass R (carrier B) y) =
      equivClass R (carrier B) (join B x y) := by
  rw [join, congruenceQuotient, joinGraph_encode]
  exact GraphQuotient.binary_value hR.equivalence hB.join_isFunction (binaryCompat hR.join_congr) hx hy

/-- **Source:** Jech, Chapter 7, quotient meet in (7.17), p. 80.
**Statement:** Meeting the classes of two members gives the class of their meet.
**Proof:** The two original members witness the pair in the induced meet graph.
**Formalization:** Evaluation is at a pair of actual classes. -/
theorem meet_congruenceQuotient (hB : IsBooleanGraph B)
    (hR : IsBooleanCongruence hB.toIsBooleanAlgebraOn R)
    {x y : V} (hx : x ∈ˢ carrier B) (hy : y ∈ˢ carrier B) :
    meet (congruenceQuotient B R) (equivClass R (carrier B) x) (equivClass R (carrier B) y) =
      equivClass R (carrier B) (meet B x y) := by
  rw [meet, congruenceQuotient, meetGraph_encode]
  exact GraphQuotient.binary_value hR.equivalence hB.meet_isFunction (binaryCompat hR.meet_congr) hx hy

/-- **Source:** Jech, Chapter 7, quotient complement in (7.17), p. 80.
**Statement:** The complement of a class is the class of the original complement.
**Proof:** Evaluate the unary operation induced by the complement graph.
**Formalization:** Congruence makes the resulting class independent of the representative. -/
theorem neg_congruenceQuotient (hB : IsBooleanGraph B)
    (hR : IsBooleanCongruence hB.toIsBooleanAlgebraOn R) {x : V} (hx : x ∈ˢ carrier B) :
    neg (congruenceQuotient B R) (equivClass R (carrier B) x) = equivClass R (carrier B) (neg B x) := by
  rw [neg, congruenceQuotient, negGraph_encode]
  exact GraphQuotient.unary_value hR.equivalence hB.neg_isFunction (fun _ _ => hR.neg_congr) hx

/-- **Source:** Jech, Chapter 7, quotient operations in (7.17), p. 80.
**Statement:** The induced quotient code is exactly the encoding of the earlier quotient operations.
**Proof:** Function extensionality identifies each induced graph with the graph of the
previous operation because they have the same domain and agree on every class input.
**Formalization:** The comparison is equality of the whole internal algebra tuple. -/
theorem congruenceQuotient_eq_ofOperations (hB : IsBooleanGraph B)
    (hR : IsBooleanCongruence hB.toIsBooleanAlgebraOn R) :
    congruenceQuotient B R = ofOperations (quotient R (carrier B))
      (equivClass R (carrier B) (zero B)) (equivClass R (carrier B) (one B))
      (booleanQuotientBinary R (carrier B) (join B)) (booleanQuotientBinary R (carrier B) (meet B))
      (booleanQuotientUnary R (carrier B) (neg B)) := by
  unfold congruenceQuotient ofOperations join meet neg
  dsimp only
  rw [binary_eq_oldGraph hR.equivalence hB.join_isFunction hR.join_congr,
    binary_eq_oldGraph hR.equivalence hB.meet_isFunction hR.meet_congr,
    unary_eq_oldGraph hR.equivalence hB.neg_isFunction hR.neg_congr]

/-- **Source:** Jech, Chapter 7, quotient projection in (7.18), p. 80.
**Statement:** The projection evaluated at an original carrier member gives its class.
**Proof:** The separated graph contains the defining pair.
**Formalization:** The equation holds on the exact source domain. -/
theorem congruenceProjection_value {x : V} (hx : x ∈ˢ carrier B) :
    value (congruenceProjection B R) x = equivClass R (carrier B) x :=
  GraphQuotient.projection_value hx

/-- **Source:** Jech, Chapter 7, quotient projection in (7.18), p. 80.
**Statement:** The quotient projection maps the original carrier onto the quotient carrier.
**Proof:** Each quotient member has a representative in the source.
**Formalization:** The graph has exact domain and range. -/
theorem congruenceProjection_isFunctionOnto :
    IsFunctionOnto (congruenceProjection B R) (carrier B) (carrier (congruenceQuotient B R)) := by
  simpa only [carrier_congruenceQuotient, congruenceProjection] using
    GraphQuotient.projection_isFunctionOnto R (carrier B)

/-- **Source:** Jech, Chapter 7, quotient projection in (7.18), p. 80.
**Statement:** The separated projection graph equals the earlier quotient map graph.
**Proof:** Both graphs have the same domain and evaluate to the same equivalence classes.
**Formalization:** The comparison is equality of the internal functions. -/
theorem congruenceProjection_eq : congruenceProjection B R = booleanQuotientMap R (carrier B) := by
  have hf := (congruenceProjection_isFunctionOnto (B := B) (R := R)).1
  have hg := (booleanQuotientMap_onto R (carrier B)).1
  apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
  intro x hx
  rw [hf.2.1] at hx
  exact (congruenceProjection_value hx).trans (booleanQuotientMap_value hx).symm

/-- **Source:** Jech, Chapter 7, quotient projection in (7.18), p. 80.
**Statement:** The projection onto the congruence quotient is a Boolean graph homomorphism.
**Proof:** Evaluate projection at each input and use the induced class operation laws.
**Formalization:** The codomain is the constructed quotient code. -/
theorem congruenceProjection_homomorphism (hB : IsBooleanGraph B)
    (hR : IsBooleanCongruence hB.toIsBooleanAlgebraOn R) :
    IsBooleanGraphHomomorphism B (congruenceQuotient B R) (congruenceProjection B R) := by
  refine ⟨congruenceProjection_isFunctionOnto.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [congruenceProjection_value hB.zero_mem, zero_congruenceQuotient]
  · rw [congruenceProjection_value hB.one_mem, one_congruenceQuotient]
  · intro x y hx hy
    rw [congruenceProjection_value (hB.join_closed hx hy), congruenceProjection_value hx,
      congruenceProjection_value hy, join_congruenceQuotient hB hR hx hy]
  · intro x y hx hy
    rw [congruenceProjection_value (hB.meet_closed hx hy), congruenceProjection_value hx,
      congruenceProjection_value hy, meet_congruenceQuotient hB hR hx hy]
  · intro x hx
    rw [congruenceProjection_value (hB.neg_closed hx), congruenceProjection_value hx, neg_congruenceQuotient hB hR hx]

/-- **Source:** Jech, Chapter 7, ideal equivalence in (7.16), p. 80.
**Definition:** The congruence associated to an ideal in a coded algebra.
**Rationale:** Two members are equivalent if their symmetric difference lies in the ideal.
**Formalization:** The pair predicate evaluates the ambient operation graphs. -/
noncomputable def idealRelation (B I : V) : V :=
  booleanIdealRelation (carrier B) I (join B) (meet B) (neg B)

/-- **Source:** Jech, Chapter 7, ideal quotient in (7.17), p. 80.
**Definition:** The Boolean code of the quotient by an ideal.
**Rationale:** The ideal relation supplies the classes and induced graphs.
**Formalization:** The ideal and all quotient data are actual sets. -/
noncomputable def idealQuotient (B I : V) : V := congruenceQuotient B (idealRelation B I)

/-- **Source:** Jech, Chapter 7, ideal projection in (7.18), p. 80.
**Definition:** The canonical projection graph for the ideal quotient.
**Rationale:** It sends every source member to its class modulo the ideal.
**Formalization:** Its range is the carrier of the constructed quotient code. -/
noncomputable def idealProjection (B I : V) : V := congruenceProjection B (idealRelation B I)

/-- **Source:** Jech, Chapter 7, ideal quotient in (7.17), p. 80.
**Statement:** The quotient of a valid Boolean code by a proper ideal is a valid Boolean code.
**Proof:** A proper ideal supplies a proper congruence for the induced operation graphs.
**Formalization:** The ideal is a subset of the original code's set carrier. -/
theorem isBooleanGraph_idealQuotient (hB : IsBooleanGraph B) (hI : IsBooleanIdeal hB.toIsBooleanAlgebraOn I) :
    IsBooleanGraph (idealQuotient B I) := isBooleanGraph_congruenceQuotient hB hI.congruence

/-- **Source:** Jech, Chapter 7, ideal projection in (7.18), p. 80.
**Statement:** The ideal projection graph is an onto Boolean homomorphism.
**Proof:** Specialize the congruence projection to the relation of the ideal.
**Formalization:** The onto predicate refers to the actual source and quotient carriers. -/
theorem idealProjection_homomorphism (hB : IsBooleanGraph B) (hI : IsBooleanIdeal hB.toIsBooleanAlgebraOn I) :
    IsBooleanGraphHomomorphism B (idealQuotient B I) (idealProjection B I) ∧
      IsFunctionOnto (idealProjection B I) (carrier B) (carrier (idealQuotient B I)) :=
  ⟨congruenceProjection_homomorphism hB hI.congruence, congruenceProjection_isFunctionOnto⟩

/-- **Source:** Jech, Chapter 7, ideals and kernels after (7.18), p. 80.
**Statement:** The kernel of the graph projection by an ideal is the original ideal.
**Proof:** Identify the projection graph with the established canonical map,
then use the zero-class criterion for that map.
**Formalization:** The kernel equality is an equality of actual subsets. -/
theorem idealProjection_kernel (hB : IsBooleanGraph B) (hI : IsBooleanIdeal hB.toIsBooleanAlgebraOn I) :
    booleanKernel (carrier B) (zero (idealQuotient B I)) (idealProjection B I) = I := by
  unfold idealQuotient idealProjection
  rw [zero_congruenceQuotient, congruenceProjection_eq]
  exact hI.projection_kernel

end BooleanGraph
end Jech.Chapter07
