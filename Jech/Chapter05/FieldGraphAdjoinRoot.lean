import Jech.Chapter05.PrincipalGraphField
import Jech.Chapter05.FieldGraphRingMap
import Jech.Chapter05.PolynomialGraphMultiplication
import Jech.Chapter05.PolynomialGraphDegree
import Jech.Chapter05.PolynomialGraphEvaluation

/-!
# Adjoining a root to a field of sets

On a field given by its internal graphs, the polynomial ring has
normalized coefficient graphs as its elements. The extension modulo a
polynomial is the set of classes in this particular carrier. Constants
give the base embedding, and the degree-one monomial gives the candidate
root. An evaluation graph that sends the modulus to zero descends to
these classes.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter07
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The carrier of the internal polynomial ring of a field.
**Rationale:** Normalized coefficient graphs give one code for each polynomial.
**Formalization:** The carrier is a set separated from the finite sequence carrier. -/
noncomputable def polynomialCarrier (F : V) : V :=
  polynomialGraphSet (carrier F) (zero F)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The addition graph of the internal polynomial ring.
**Rationale:** Its values are the normalized coefficient sums.
**Formalization:** Its inputs are ordered pairs of internal polynomial graphs. -/
noncomputable def polynomialAddGraph (F : V) : V :=
  graph (prod (polynomialCarrier F) (polynomialCarrier F))
    (fun q => polynomialAdd F (pairFirst q) (pairSecond q))

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The multiplication graph of the internal polynomial ring.
**Rationale:** Its values are the normalized convolution graphs.
**Formalization:** The input carrier is a set of ordered pairs of polynomials. -/
noncomputable def polynomialMulGraph (F : V) : V :=
  graph (prod (polynomialCarrier F) (polynomialCarrier F))
    (fun q => polynomialMul F (pairFirst q) (pairSecond q))

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The negation graph of the internal polynomial ring.
**Rationale:** Each output is obtained by negating the coefficient graph.
**Formalization:** The unary graph has the polynomial carrier as its domain. -/
noncomputable def polynomialNegGraph (F : V) : V :=
  graph (polynomialCarrier F) (polynomialNeg F)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluation of the addition graph computes the given polynomial sum.
**Proof:** Apply the graph evaluation and pair projection equations.
**Formalization:** Both polynomials are members of the exact input carrier. -/
theorem polynomialAddGraph_value {F p q : V} (hp : p ∈ˢ polynomialCarrier F)
    (hq : q ∈ˢ polynomialCarrier F) :
    value (polynomialAddGraph F) (kpair p q) = polynomialAdd F p q := by
  unfold polynomialAddGraph
  rw [value_graph_on _ _ (kpair_mem_prod.mpr ⟨hp, hq⟩), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluation of the multiplication graph computes the given polynomial convolution.
**Proof:** Apply the graph evaluation and pair projection equations.
**Formalization:** Both polynomial codes belong to the internal carrier. -/
theorem polynomialMulGraph_value {F p q : V} (hp : p ∈ˢ polynomialCarrier F)
    (hq : q ∈ˢ polynomialCarrier F) :
    value (polynomialMulGraph F) (kpair p q) = polynomialMul F p q := by
  unfold polynomialMulGraph
  rw [value_graph_on _ _ (kpair_mem_prod.mpr ⟨hp, hq⟩), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluation of the negation graph computes the polynomial negative.
**Proof:** Apply the exact graph evaluation equation.
**Formalization:** The input belongs to the internal domain. -/
theorem polynomialNegGraph_value {F p : V} (hp : p ∈ˢ polynomialCarrier F) :
    value (polynomialNegGraph F) p = polynomialNeg F p :=
  value_graph_on _ _ hp

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The native quotient construction requires the polynomial ring laws, a modulus in the ring, and the properness and Bézout conditions.
**Rationale:** The hypotheses are those used to prove the principal quotient is a field.
**Formalization:** Every ring operation refers to its checked internal graph. -/
structure PolynomialAdjoinData (F p : V) : Prop where
  ring : PrincipalGraph.RingConditions (polynomialCarrier F) empty (polynomialOne F)
    (polynomialAddGraph F) (polynomialMulGraph F) (polynomialNegGraph F)
  modulus_mem : p ∈ˢ polynomialCarrier F
  proper : ¬ ∃ r, r ∈ˢ polynomialCarrier F ∧
    polynomialOne F = value (polynomialMulGraph F) (kpair p r)
  bezout : PrincipalGraph.HasBezout (polynomialCarrier F) (polynomialOne F)
    (polynomialAddGraph F) (polynomialMulGraph F) p

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The single-root extension is the principal quotient of the internal polynomial ring.
**Rationale:** Residues identify exactly the multiples of the proposed modulus.
**Formalization:** The data record a field carrier and four set function graphs. -/
noncomputable def adjoinRoot (F p : V) : V :=
  PrincipalGraph.fieldCode (polynomialCarrier F) empty (polynomialOne F)
    (polynomialAddGraph F) (polynomialMulGraph F) (polynomialNegGraph F) p

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The residue of a polynomial code in the single-root construction.
**Rationale:** It is the equivalence class modulo the defining polynomial.
**Formalization:** This is an internal set of normalized coefficient graphs. -/
noncomputable def adjoinResidue (F p q : V) : V :=
  PrincipalGraph.residue (polynomialCarrier F) (polynomialAddGraph F) (polynomialMulGraph F) p q

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The polynomial variable is the monomial of coefficient one and exponent one.
**Rationale:** Its class is the element at which we evaluate to recover a residue.
**Formalization:** The index one is the successor of the internal empty ordinal. -/
noncomputable def polynomialVariable (F : V) : V :=
  polynomialGraphMonomial (carrier F) (zero F) (one F) (vsucc empty)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The class of the variable in the quotient extension.
**Rationale:** The variable is the monomial of coefficient one and exponent one.
**Formalization:** Both the variable code and its residue are internal sets. -/
noncomputable def adjoinedRoot (F p : V) : V :=
  adjoinResidue F p (polynomialVariable F)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Every polynomial code has a residue in the single-root carrier.
**Proof:** Use its own class membership witness.
**Formalization:** This exact carrier is the first coordinate of the field tuple. -/
theorem adjoinResidue_mem {F p q : V} (hq : q ∈ˢ polynomialCarrier F) :
    adjoinResidue F p q ∈ˢ carrier (adjoinRoot F p) := by
  simpa [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue] using
    (PrincipalGraph.residue_mem (plus := polynomialAddGraph F) (times := polynomialMulGraph F) (p := p) hq)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The single-root construction gives a valid field graph under the quotient conditions.
**Proof:** Apply the principal quotient field theorem.
**Formalization:** All operation graphs remain on the actual set of residues. -/
theorem adjoinRoot_isFieldGraph {F p : V} (h : PolynomialAdjoinData F p) :
    IsFieldGraph (adjoinRoot F p) :=
  PrincipalGraph.isFieldGraph_fieldCode h.ring h.modulus_mem h.proper h.bezout

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The coefficient injection into the quotient sends each coefficient to its constant residue.
**Rationale:** This identifies the original field inside the extension.
**Formalization:** The embedding is an internal graph on the coefficient carrier. -/
noncomputable def adjoinRootBase (F p : V) : V :=
  graph (carrier F) (fun a => adjoinResidue F p (polynomialGraphConstant (carrier F) (zero F) a))

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The coefficient graph evaluates to the corresponding constant residue.
**Proof:** Apply the graph evaluation equation at the given input.
**Formalization:** The input is in the domain of the set-coded graph. -/
theorem adjoinRootBase_value {F p a : V} (ha : a ∈ˢ carrier F) :
    value (adjoinRootBase F p) a =
      adjoinResidue F p (polynomialGraphConstant (carrier F) (zero F) a) :=
  value_graph_on _ _ ha

private theorem adjoinConst_add {F a b : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) :
    polynomialAdd F (polynomialGraphConstant (carrier F) (zero F) a)
      (polynomialGraphConstant (carrier F) (zero F) b) =
        polynomialGraphConstant (carrier F) (zero F) (add F a b) := by
  classical
  have hA := polynomialGraphConstant_isPolynomialCode (z := zero F) ha
  have hB := polynomialGraphConstant_isPolynomialCode (z := zero F) hb
  apply polynomialGraph_ext (polynomialAdd_isPolynomialCode hF hA hB)
    (polynomialGraphConstant_isPolynomialCode (hF.add_closed ha hb))
  intro i _
  rw [coefficient_polynomialAdd hF hA hB, polynomialGraphCoefficient_constant ha,
    polynomialGraphCoefficient_constant hb, polynomialGraphCoefficient_constant (hF.add_closed ha hb)]
  by_cases hi : i = empty
  · simp only [hi, ite_true]
  · simp only [hi, ite_false]
    exact hF.add_zero hF.zero_mem

private theorem adjoinConst_mul {F a b : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ carrier F) (hb : b ∈ˢ carrier F) :
    polynomialMul F (polynomialGraphConstant (carrier F) (zero F) a)
      (polynomialGraphConstant (carrier F) (zero F) b) =
        polynomialGraphConstant (carrier F) (zero F) (mul F a b) := by
  classical
  have hA := polynomialGraphConstant_isPolynomialCode (z := zero F) ha
  have hB := polynomialGraphConstant_isPolynomialCode (z := zero F) hb
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF hA hB)
    (polynomialGraphConstant_isPolynomialCode (hF.mul_closed ha hb))
  intro i hi
  have hs := coefficient_polynomialMul_single_left hF hA hB empty_mem_omega hi
    (a := a) (by rw [polynomialGraphCoefficient_constant ha, ite_eq_left rfl])
    (fun t _ hne => by rw [polynomialGraphCoefficient_constant ha, ite_eq_right hne])
  rw [ordinalAdd_zero_left (ordinal_natural hi), polynomialGraphCoefficient_constant hb] at hs
  rw [hs, polynomialGraphCoefficient_constant (hF.mul_closed ha hb)]
  by_cases he : i = empty
  · simp only [he, ite_true]
  · simp only [he, ite_false]
    exact hF.mul_zero ha

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The constant-residue graph is a field embedding of the original field.
**Proof:** Constants preserve sums and products, and the principal projection preserves both.
**Formalization:** The output field is the internal set of residue classes. -/
theorem adjoinRootBase_isEmbedding {F p : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p) :
    IsFieldGraphEmbedding F (adjoinRoot F p) (adjoinRootBase F p) := by
  apply IsFieldGraphEmbedding.of_ring_preserves hF (adjoinRoot_isFieldGraph h)
  · exact graph_isFunctionFrom (fun _ hx =>
      adjoinResidue_mem (mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode hx)))
  · rw [adjoinRootBase_value hF.zero_mem, polynomialGraphConstant_zero hF.zero_mem]
    simp [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue]
  · rw [adjoinRootBase_value hF.one_mem]
    simp [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue, polynomialOne]
  · intro a b ha hb
    have hA := mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode (z := zero F) ha)
    have hB := mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode (z := zero F) hb)
    rw [adjoinRootBase_value (hF.add_closed ha hb), adjoinRootBase_value ha, adjoinRootBase_value hb]
    have hv : add (adjoinRoot F p)
        (adjoinResidue F p (polynomialGraphConstant (carrier F) (zero F) a))
        (adjoinResidue F p (polynomialGraphConstant (carrier F) (zero F) b)) =
      adjoinResidue F p (value (polynomialAddGraph F)
        (kpair (polynomialGraphConstant (carrier F) (zero F) a)
          (polynomialGraphConstant (carrier F) (zero F) b))) := by
      simpa [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue, FieldGraph.add] using
        PrincipalGraph.add_residue h.ring h.modulus_mem hA hB
    rw [polynomialAddGraph_value hA hB, adjoinConst_add hF ha hb] at hv
    exact hv.symm
  · intro a b ha hb
    have hA := mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode (z := zero F) ha)
    have hB := mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode (z := zero F) hb)
    rw [adjoinRootBase_value (hF.mul_closed ha hb), adjoinRootBase_value ha, adjoinRootBase_value hb]
    have hv : mul (adjoinRoot F p)
        (adjoinResidue F p (polynomialGraphConstant (carrier F) (zero F) a))
        (adjoinResidue F p (polynomialGraphConstant (carrier F) (zero F) b)) =
      adjoinResidue F p (value (polynomialMulGraph F)
        (kpair (polynomialGraphConstant (carrier F) (zero F) a)
          (polynomialGraphConstant (carrier F) (zero F) b))) := by
      simpa [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue, FieldGraph.mul] using
        PrincipalGraph.mul_residue h.ring h.modulus_mem hA hB
    rw [polynomialMulGraph_value hA hB, adjoinConst_mul hF ha hb] at hv
    exact hv.symm


/-!
## Factoring a polynomial evaluation through an adjoined root

If a polynomial evaluation graph sends the defining modulus to zero, its
value depends only on the residue class. Evaluation then produces an
embedding of the quotient field into the target field. The induced map
takes a constant residue to the value of the corresponding constant
polynomial and the variable residue to the variable's evaluation.
-/

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** A polynomial ring map into a field is a graph preserving zero, one, sum, and product.
**Rationale:** Evaluation at a root is the required ring map.
**Formalization:** The domain is the internal normalized polynomial carrier. -/
structure IsPolynomialRingGraphMap (F G f : V) : Prop where
  function : IsFunctionFrom f (polynomialCarrier F) (carrier G)
  map_zero : value f empty = zero G
  map_one : value f (polynomialOne F) = one G
  map_add : ∀ {p q}, p ∈ˢ polynomialCarrier F → q ∈ˢ polynomialCarrier F →
    value f (polynomialAdd F p q) = add G (value f p) (value f q)
  map_mul : ∀ {p q}, p ∈ˢ polynomialCarrier F → q ∈ˢ polynomialCarrier F →
    value f (polynomialMul F p q) = mul G (value f p) (value f q)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The map out of the quotient sends a residue to the polynomial value of a representative.
**Rationale:** It is independent of representatives when the modulus vanishes.
**Formalization:** The result is the Chapter 5 graph factor of a map through a quotient. -/
noncomputable def adjoinRootLift (F p G f : V) : V :=
  GraphQuotient.lift
    (PrincipalGraph.relation (polynomialCarrier F) (polynomialAddGraph F) (polynomialMulGraph F) p)
    (polynomialCarrier F) (carrier G) f

private theorem adjoinLift_compatible {F p G f : V} (h : PolynomialAdjoinData F p)
    (hG : IsFieldGraph G) (hf : IsPolynomialRingGraphMap F G f) (hroot : value f p = zero G) :
    ∀ a b, a ∈ˢ polynomialCarrier F → b ∈ˢ polynomialCarrier F →
      kpair a b ∈ˢ PrincipalGraph.relation (polynomialCarrier F) (polynomialAddGraph F)
        (polynomialMulGraph F) p → value f a = value f b := by
  apply PrincipalGraph.lift_compatible hG.toIsFieldOn.toIsCommutativeRingOn hf.function
    h.modulus_mem hroot _ _ h.ring.mul_isFunction
  · intro a b ha hb
    change value f (value (polynomialAddGraph F) (kpair a b)) = add G (value f a) (value f b)
    rw [polynomialAddGraph_value ha hb]
    exact hf.map_add ha hb
  · intro a b ha hb
    change value f (value (polynomialMulGraph F) (kpair a b)) = mul G (value f a) (value f b)
    rw [polynomialMulGraph_value ha hb]
    exact hf.map_mul ha hb

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** A ring map that annihilates the modulus factors as a total function on the quotient.
**Proof:** It is constant on classes by the principal-ideal computation.
**Formalization:** The factor is a graph on the field extension's exact carrier. -/
theorem adjoinRootLift_isFunction {F p G f : V} (h : PolynomialAdjoinData F p)
    (hG : IsFieldGraph G) (hf : IsPolynomialRingGraphMap F G f) (hroot : value f p = zero G) :
    IsFunctionFrom (adjoinRootLift F p G f) (carrier (adjoinRoot F p)) (carrier G) := by
  simpa [adjoinRootLift, adjoinRoot, PrincipalGraph.fieldCode, PrincipalGraph.carrier] using
    GraphQuotient.lift_isFunctionFrom
      (PrincipalGraph.isEquivalenceOn h.ring.laws h.modulus_mem) hf.function
      (adjoinLift_compatible h hG hf hroot)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluation through the quotient agrees with evaluation of the displayed representative.
**Proof:** That representative supplies a pair in the graph factor.
**Formalization:** The chosen representative is a member of the internal polynomial carrier. -/
theorem adjoinRootLift_value {F p G f q : V} (h : PolynomialAdjoinData F p)
    (hG : IsFieldGraph G) (hf : IsPolynomialRingGraphMap F G f)
    (hroot : value f p = zero G) (hq : q ∈ˢ polynomialCarrier F) :
    value (adjoinRootLift F p G f) (adjoinResidue F p q) = value f q :=
  GraphQuotient.lift_value (PrincipalGraph.isEquivalenceOn h.ring.laws h.modulus_mem) hf.function
    (adjoinLift_compatible h hG hf hroot) hq

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The factor through the single-root quotient is a field embedding.
**Proof:** Arithmetic on representatives satisfies the ring map equations, so apply the field embedding criterion.
**Formalization:** The factor out of the actual set of residues is the resulting embedding graph. -/
theorem adjoinRootLift_isEmbedding {F p G f : V} (h : PolynomialAdjoinData F p)
    (hG : IsFieldGraph G) (hf : IsPolynomialRingGraphMap F G f) (hroot : value f p = zero G) :
    IsFieldGraphEmbedding (adjoinRoot F p) G (adjoinRootLift F p G f) := by
  let Q := adjoinRoot F p
  have hcar {s : V} (hs : s ∈ˢ carrier Q) :
      ∃ a, a ∈ˢ polynomialCarrier F ∧ s = adjoinResidue F p a :=
    mem_quotient.mp (by simpa [Q, adjoinRoot, PrincipalGraph.fieldCode, PrincipalGraph.carrier] using hs)
  apply IsFieldGraphEmbedding.of_ring_preserves (adjoinRoot_isFieldGraph h) hG
    (adjoinRootLift_isFunction h hG hf hroot)
  · change value (adjoinRootLift F p G f) (zero Q) = zero G
    rw [show zero Q = adjoinResidue F p empty by simp [Q, adjoinRoot,
      PrincipalGraph.fieldCode, adjoinResidue], adjoinRootLift_value h hG hf hroot]
    · exact hf.map_zero
    · exact mem_polynomialGraphSet.mpr (polynomialGraphZero_isPolynomialCode _ _)
  · change value (adjoinRootLift F p G f) (one Q) = one G
    rw [show one Q = adjoinResidue F p (polynomialOne F) by
      simp [Q, adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue],
      adjoinRootLift_value h hG hf hroot]
    · exact hf.map_one
    · exact h.ring.laws.one_mem
  · intro x y hx hy
    obtain ⟨a, ha, rfl⟩ := hcar hx
    obtain ⟨b, hb, rfl⟩ := hcar hy
    have hs : add Q (adjoinResidue F p a) (adjoinResidue F p b) =
        adjoinResidue F p (value (polynomialAddGraph F) (kpair a b)) := by
      simpa [Q, adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue, FieldGraph.add] using
        PrincipalGraph.add_residue h.ring h.modulus_mem ha hb
    rw [polynomialAddGraph_value ha hb] at hs
    rw [hs, adjoinRootLift_value h hG hf hroot, adjoinRootLift_value h hG hf hroot ha,
      adjoinRootLift_value h hG hf hroot hb]
    · exact hf.map_add ha hb
    · have hr := h.ring.laws.add_closed ha hb
      change value (polynomialAddGraph F) (kpair a b) ∈ˢ polynomialCarrier F at hr
      simpa only [polynomialAddGraph_value ha hb] using hr
  · intro x y hx hy
    obtain ⟨a, ha, rfl⟩ := hcar hx
    obtain ⟨b, hb, rfl⟩ := hcar hy
    have hs : mul Q (adjoinResidue F p a) (adjoinResidue F p b) =
        adjoinResidue F p (value (polynomialMulGraph F) (kpair a b)) := by
      simpa [Q, adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue, FieldGraph.mul] using
        PrincipalGraph.mul_residue h.ring h.modulus_mem ha hb
    rw [polynomialMulGraph_value ha hb] at hs
    rw [hs, adjoinRootLift_value h hG hf hroot, adjoinRootLift_value h hG hf hroot ha,
      adjoinRootLift_value h hG hf hroot hb]
    · exact hf.map_mul ha hb
    · have hr := h.ring.laws.mul_closed ha hb
      change value (polynomialMulGraph F) (kpair a b) ∈ˢ polynomialCarrier F at hr
      simpa only [polynomialMulGraph_value ha hb] using hr

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The factored map on a base coefficient is its constant polynomial value.
**Proof:** The base graph gives the constant residue, then the factor evaluates that representative.
**Formalization:** The composed value refers to the two actual function graphs. -/
theorem adjoinRootLift_base {F p G f a : V} (h : PolynomialAdjoinData F p)
    (hG : IsFieldGraph G) (hf : IsPolynomialRingGraphMap F G f)
    (hroot : value f p = zero G) (ha : a ∈ˢ carrier F) :
    value (adjoinRootLift F p G f) (value (adjoinRootBase F p) a) =
      value f (polynomialGraphConstant (carrier F) (zero F) a) := by
  rw [adjoinRootBase_value ha, adjoinRootLift_value h hG hf hroot
    (mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode ha))]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The residue of the modulus is the zero of the extension.
**Proof:** The modulus is a multiple of itself with multiplier one.
**Formalization:** The zero is the class of the original empty polynomial graph. -/
theorem adjoinRoot_modulus_zero {F p : V} (h : PolynomialAdjoinData F p) :
    adjoinResidue F p p = zero (adjoinRoot F p) := by
  have hz := (PrincipalGraph.residue_eq_zero_iff h.ring h.modulus_mem h.modulus_mem).2
    ⟨polynomialOne F, h.ring.laws.one_mem, (h.ring.laws.mul_one h.modulus_mem).symm⟩
  simpa [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue] using hz


/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The variable is an internal polynomial code.
**Proof:** Its sole possible nonzero coefficient belongs to the base field.
**Formalization:** The finite index is the first successor. -/
theorem polynomialVariable_mem {F : V} (hF : IsFieldGraph F) :
    polynomialVariable F ∈ˢ polynomialCarrier F :=
  mem_polynomialGraphSet.mpr
    (polynomialGraphMonomial_isPolynomialCode hF.zero_mem hF.one_mem (vsucc_mem_omega empty_mem_omega))

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The distinguished root belongs to the carrier of the single-root construction.
**Proof:** The variable is a normalized coefficient graph, so its residue belongs to the quotient.
**Formalization:** The membership refers to the actual internal field carrier. -/
theorem adjoinedRoot_mem {F p : V} (hF : IsFieldGraph F) :
    adjoinedRoot F p ∈ˢ carrier (adjoinRoot F p) :=
  adjoinResidue_mem (polynomialVariable_mem hF)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The factor sends the distinguished root to the value of the variable polynomial.
**Proof:** Apply the factor's representative equation to the variable code.
**Formalization:** The image is a graph value in the target field. -/
theorem adjoinRootLift_root {F p G f : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p)
    (hG : IsFieldGraph G) (hf : IsPolynomialRingGraphMap F G f) (hroot : value f p = zero G) :
    value (adjoinRootLift F p G f) (adjoinedRoot F p) = value f (polynomialVariable F) :=
  adjoinRootLift_value h hG hf hroot (polynomialVariable_mem hF)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The polynomial evaluation graph at a point uses the internal Horner value at each polynomial code.
**Rationale:** It represents evaluation as a single function on the entire polynomial carrier.
**Formalization:** Each ordered pair contains an internal polynomial and an internal target value. -/
noncomputable def polynomialEvaluationGraph (F G e x : V) : V :=
  graph (polynomialCarrier F) (polynomialGraphEvaluate G e x)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluation at a target field element defines a total graph on the polynomial carrier.
**Proof:** Every coefficient sequence has a finite Horner history in the target carrier.
**Formalization:** The evaluation graph has exact domain and the target field as codomain. -/
theorem polynomialEvaluationGraph_isFunction {F G e x : V}
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ carrier G) :
    IsFunctionFrom (polynomialEvaluationGraph F G e x) (polynomialCarrier F) (carrier G) := by
  apply graph_isFunctionFrom
  intro q hq
  have hcode := mem_polynomialGraphSet.mp hq
  exact polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hcode.domain.1 hcode.domain.2

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The evaluation graph has the value of Horner evaluation at each polynomial code.
**Proof:** Read the graph built from the evaluation function.
**Formalization:** The equation applies at every element of the internal polynomial carrier. -/
theorem polynomialEvaluationGraph_value {F G e x q : V} (hq : q ∈ˢ polynomialCarrier F) :
    value (polynomialEvaluationGraph F G e x) q = polynomialGraphEvaluate G e x q :=
  value_graph_on _ _ hq

end Jech.Chapter05.FieldGraph
