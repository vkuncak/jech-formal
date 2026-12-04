import Jech.Chapter05.FieldGraphEmbeddings
import Jech.Chapter05.FieldGraphExtensionPoset

/-!
# Subfields represented by restricted field graphs

A set in a field carrier that contains the constants and is closed under
its operations inherits a field. The inherited operations are the
restrictions of the original graphs to their smaller domains.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

namespace FieldGraph

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A set closed under the constants and operations of a field code.
**Rationale:** These closure conditions allow the operations to be restricted to the set.
**Formalization:** Closure is on internal members and uses the evaluated operation graphs. -/
structure Subcarrier (F A : V) : Prop where
  subset : A ⊆ˢ carrier F
  zero_mem : zero F ∈ˢ A
  one_mem : one F ∈ˢ A
  add_mem : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → add F x y ∈ˢ A
  mul_mem : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → mul F x y ∈ˢ A
  neg_mem : ∀ {x}, x ∈ˢ A → neg F x ∈ˢ A
  inv_mem : ∀ {x}, x ∈ˢ A → inv F x ∈ˢ A

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Restrict all four field operation graphs to the indicated smaller carrier.
**Rationale:** The two constants are already in the subfield and need no separate transport.
**Formalization:** The smaller binary domain is the Cartesian square of the smaller carrier. -/
noncomputable def restrictCarrier (F A : V) : V :=
  encode A (zero F) (one F) (restrict (addGraph F) (prod A A)) (restrict (mulGraph F) (prod A A))
    (restrict (negGraph F) A) (restrict (invGraph F) A)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The carrier recorded by restriction is the given set.
**Proof:** Read the carrier coordinate of the encoded tuple.
**Formalization:** The equality is of the actual internal sets. -/
@[simp] theorem restrictCarrier_carrier (F A : V) : carrier (restrictCarrier F A) = A := by
  simp [restrictCarrier]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The restricted field records the original zero.
**Proof:** Read the second coordinate of the restricted code.
**Formalization:** This is an equality of the two internal constants. -/
@[simp] theorem restrictCarrier_zero (F A : V) : zero (restrictCarrier F A) = zero F := by
  simp [restrictCarrier]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The restricted field records the original one.
**Proof:** Read the third coordinate of the restricted code.
**Formalization:** This is an equality of the two internal constants. -/
@[simp] theorem restrictCarrier_one (F A : V) : one (restrictCarrier F A) = one F := by
  simp [restrictCarrier]

private theorem restrict_functionFrom {f D E A B : V} (hf : IsFunctionFrom f D E)
    (hA : A ⊆ˢ D) (hB : ∀ {x}, x ∈ˢ A → value f x ∈ˢ B) :
    IsFunctionFrom (restrict f A) A B := by
  refine ⟨restrict_isFunction hf.1 A,
    ext fun x => mem_dom_restrict.trans ⟨And.right, fun hx => ⟨hf.2.1.symm ▸ hA x hx, hx⟩⟩, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := mem_ran.mp hy
  obtain ⟨hf', hx'⟩ := kpair_mem_restrict.mp hx
  exact value_eq_of_pair hf.1 hf' ▸ hB hx'

namespace Subcarrier

variable {F A : V} (hA : FieldGraph.Subcarrier F A) (hF : IsFieldGraph F)
include hA hF

private theorem add_agrees {x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    value (restrict (addGraph F) (prod A A)) (kpair x y) = add F x y :=
  value_restrict hF.add_isFunction.1
    (hF.add_isFunction.2.1.symm ▸ kpair_mem_prod.mpr ⟨hA.subset x hx, hA.subset y hy⟩)
    (kpair_mem_prod.mpr ⟨hx, hy⟩)

private theorem mul_agrees {x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    value (restrict (mulGraph F) (prod A A)) (kpair x y) = mul F x y :=
  value_restrict hF.mul_isFunction.1
    (hF.mul_isFunction.2.1.symm ▸ kpair_mem_prod.mpr ⟨hA.subset x hx, hA.subset y hy⟩)
    (kpair_mem_prod.mpr ⟨hx, hy⟩)

private theorem neg_agrees {x : V} (hx : x ∈ˢ A) :
    value (restrict (negGraph F) A) x = neg F x :=
  value_restrict hF.neg_isFunction.1 (hF.neg_isFunction.2.1.symm ▸ hA.subset x hx) hx

private theorem inv_agrees {x : V} (hx : x ∈ˢ A) :
    value (restrict (invGraph F) A) x = inv F x :=
  value_restrict hF.inv_isFunction.1 (hF.inv_isFunction.2.1.symm ▸ hA.subset x hx) hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Addition in a restricted field agrees with the ambient sum on its carrier.
**Proof:** Evaluation of a restricted graph agrees at every retained argument pair.
**Formalization:** The argument pair belongs to the square of the smaller carrier. -/
theorem add_restrictCarrier {x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    add (restrictCarrier F A) x y = add F x y := by
  simpa only [restrictCarrier, add, addGraph_encode] using hA.add_agrees hF hx hy

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Multiplication in a restricted field agrees with ambient multiplication on its carrier.
**Proof:** Evaluation of a restricted graph agrees at every retained argument pair.
**Formalization:** The argument pair belongs to the square of the smaller carrier. -/
theorem mul_restrictCarrier {x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    mul (restrictCarrier F A) x y = mul F x y := by
  simpa only [restrictCarrier, mul, mulGraph_encode] using hA.mul_agrees hF hx hy

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Negation in a restricted field agrees with ambient negation on its carrier.
**Proof:** Evaluation of the restricted graph agrees at a retained argument.
**Formalization:** The negation graph's domain is the smaller carrier. -/
theorem neg_restrictCarrier {x : V} (hx : x ∈ˢ A) :
    neg (restrictCarrier F A) x = neg F x := by
  simpa only [restrictCarrier, neg, negGraph_encode] using hA.neg_agrees hF hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Reciprocation in a restricted field agrees with ambient reciprocation on its carrier.
**Proof:** Evaluation of the restricted graph agrees at a retained argument.
**Formalization:** The reciprocal graph's domain is the smaller carrier. -/
theorem inv_restrictCarrier {x : V} (hx : x ∈ˢ A) :
    inv (restrictCarrier F A) x = inv F x := by
  simpa only [restrictCarrier, inv, invGraph_encode] using hA.inv_agrees hF hx

private theorem restricted_laws :
    IsFieldOn A (zero F) (one F)
      (fun x y => value (restrict (addGraph F) (prod A A)) (kpair x y))
      (fun x y => value (restrict (mulGraph F) (prod A A)) (kpair x y))
      (value (restrict (negGraph F) A)) (value (restrict (invGraph F) A)) where
  zero_mem := hA.zero_mem
  one_mem := hA.one_mem
  zero_ne_one := hF.zero_ne_one
  add_closed hx hy := (hA.add_agrees hF hx hy).symm ▸ hA.add_mem hx hy
  mul_closed hx hy := (hA.mul_agrees hF hx hy).symm ▸ hA.mul_mem hx hy
  neg_closed hx := (hA.neg_agrees hF hx).symm ▸ hA.neg_mem hx
  add_comm hx hy := by
    rw [hA.add_agrees hF hx hy, hA.add_agrees hF hy hx]
    exact hF.add_comm (hA.subset _ hx) (hA.subset _ hy)
  add_assoc hx hy hz := by
    rw [hA.add_agrees hF hx hy, hA.add_agrees hF hy hz,
      hA.add_agrees hF (hA.add_mem hx hy) hz, hA.add_agrees hF hx (hA.add_mem hy hz)]
    exact hF.add_assoc (hA.subset _ hx) (hA.subset _ hy) (hA.subset _ hz)
  add_zero hx := by
    rw [hA.add_agrees hF hx hA.zero_mem]
    exact hF.add_zero (hA.subset _ hx)
  zero_add hx := by
    rw [hA.add_agrees hF hA.zero_mem hx]
    exact hF.zero_add (hA.subset _ hx)
  add_neg hx := by
    rw [hA.neg_agrees hF hx, hA.add_agrees hF hx (hA.neg_mem hx)]
    exact hF.add_neg (hA.subset _ hx)
  mul_comm hx hy := by
    rw [hA.mul_agrees hF hx hy, hA.mul_agrees hF hy hx]
    exact hF.mul_comm (hA.subset _ hx) (hA.subset _ hy)
  mul_assoc hx hy hz := by
    rw [hA.mul_agrees hF hx hy, hA.mul_agrees hF hy hz,
      hA.mul_agrees hF (hA.mul_mem hx hy) hz, hA.mul_agrees hF hx (hA.mul_mem hy hz)]
    exact hF.mul_assoc (hA.subset _ hx) (hA.subset _ hy) (hA.subset _ hz)
  mul_one hx := by
    rw [hA.mul_agrees hF hx hA.one_mem]
    exact hF.mul_one (hA.subset _ hx)
  one_mul hx := by
    rw [hA.mul_agrees hF hA.one_mem hx]
    exact hF.one_mul (hA.subset _ hx)
  mul_zero hx := by
    rw [hA.mul_agrees hF hx hA.zero_mem]
    exact hF.mul_zero (hA.subset _ hx)
  zero_mul hx := by
    rw [hA.mul_agrees hF hA.zero_mem hx]
    exact hF.zero_mul (hA.subset _ hx)
  mul_add hx hy hz := by
    rw [hA.add_agrees hF hy hz, hA.mul_agrees hF hx (hA.add_mem hy hz),
      hA.mul_agrees hF hx hy, hA.mul_agrees hF hx hz,
      hA.add_agrees hF (hA.mul_mem hx hy) (hA.mul_mem hx hz)]
    exact hF.mul_add (hA.subset _ hx) (hA.subset _ hy) (hA.subset _ hz)
  add_mul hx hy hz := by
    rw [hA.add_agrees hF hx hy, hA.mul_agrees hF (hA.add_mem hx hy) hz,
      hA.mul_agrees hF hx hz, hA.mul_agrees hF hy hz,
      hA.add_agrees hF (hA.mul_mem hx hz) (hA.mul_mem hy hz)]
    exact hF.add_mul (hA.subset _ hx) (hA.subset _ hy) (hA.subset _ hz)
  inv_closed hx := (hA.inv_agrees hF hx).symm ▸ hA.inv_mem hx
  inv_zero := (hA.inv_agrees hF hA.zero_mem).trans hF.inv_zero
  mul_inv_cancel hx hne := by
    rw [hA.inv_agrees hF hx, hA.mul_agrees hF hx (hA.inv_mem hx)]
    exact hF.mul_inv_cancel (hA.subset _ hx) hne

omit hF in
private theorem prod_subset : prod A A ⊆ˢ prod (carrier F) (carrier F) := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  exact kpair_mem_prod.mpr ⟨hA.subset _ hx, hA.subset _ hy⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Restriction to a subcarrier closed under the field operations gives a field code.
**Proof:** Restrict each operation function and inherit the laws at the retained arguments.
**Formalization:** Each chosen operation graph is literally the restriction of the original graph. -/
theorem isFieldGraph_restrictCarrier : IsFieldGraph (restrictCarrier F A) := by
  apply FieldGraph.isFieldGraph_encode (hA.restricted_laws hF)
  · apply restrict_functionFrom hF.add_isFunction hA.prod_subset
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact hA.add_mem hx hy
  · apply restrict_functionFrom hF.mul_isFunction hA.prod_subset
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact hA.mul_mem hx hy
  · exact restrict_functionFrom hF.neg_isFunction hA.subset hA.neg_mem
  · exact restrict_functionFrom hF.inv_isFunction hA.subset hA.inv_mem

omit hF in
/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The restricted field code is included in the ambient field code.
**Proof:** Each restricted operation graph is a subset of the corresponding graph.
**Formalization:** Carrier and operation inclusions are between the actual sets. -/
theorem restrictCarrier_isInclusion : IsFieldGraphInclusion (restrictCarrier F A) F := by
  refine ⟨by simpa only [restrictCarrier_carrier] using hA.subset,
    restrictCarrier_zero F A, restrictCarrier_one F A, ?_, ?_, ?_, ?_⟩
  · simpa only [restrictCarrier, addGraph_encode] using restrict_subset (addGraph F) (prod A A)
  · simpa only [restrictCarrier, mulGraph_encode] using restrict_subset (mulGraph F) (prod A A)
  · simpa only [restrictCarrier, negGraph_encode] using restrict_subset (negGraph F) A
  · simpa only [restrictCarrier, invGraph_encode] using restrict_subset (invGraph F) A

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The identity graph of the restricted field embeds it into the original field.
**Proof:** The restricted operation graphs agree with the originals at all arguments in their new domains.
**Formalization:** The embedding maps each member to the very same internal set. -/
theorem inclusion_restrictCarrier : IsFieldGraphEmbedding (restrictCarrier F A) F (graph A id) := by
  have hc := IsFieldGraphEmbedding.of_inclusion (hA.isFieldGraph_restrictCarrier hF)
    hA.restrictCarrier_isInclusion.carrier (restrictCarrier_zero F A) (restrictCarrier_one F A)
    (fun hx hy => hA.add_restrictCarrier hF (restrictCarrier_carrier F A ▸ hx)
      (restrictCarrier_carrier F A ▸ hy))
    (fun hx hy => hA.mul_restrictCarrier hF (restrictCarrier_carrier F A ▸ hx)
      (restrictCarrier_carrier F A ▸ hy))
    (fun hx => hA.neg_restrictCarrier hF (restrictCarrier_carrier F A ▸ hx))
    (fun hx => hA.inv_restrictCarrier hF (restrictCarrier_carrier F A ▸ hx))
  simpa only [restrictCarrier_carrier] using hc

end Subcarrier
end FieldGraph

end Jech.Chapter05
