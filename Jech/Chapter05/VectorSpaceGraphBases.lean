import Jech.Chapter05.HamelBases
import Jech.Chapter05.VectorSpaceGraphs

/-!
# Spans and bases of a coded vector space

The operation graphs of a vector-space code determine which subsets are
subspaces. Intersecting those that contain a given set gives its span.
Independence means that no generator belongs to the span of the others,
and a Hamel basis is an independent set that spans the vector carrier.

These definitions agree with the earlier span and basis definitions
when the operations in those definitions are evaluated from the code.
The existing maximal-independent-set proof then supplies an actual basis
of each valid code under the Axiom of Choice.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04
open VectorSpaceGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, subspaces in the basis application, p. 50.
**Definition:** A subspace of a vector-space code contains zero, is contained in
the vector carrier, and is closed under the coded addition and scalar action.
**Rationale:** These closure conditions determine the span.
**Formalization:** The predicate depends on the code and the candidate set. -/
structure IsVectorGraphSubspace (S W : V) : Prop where
  subset : W ⊆ˢ carrier S
  zero_mem : zero S ∈ˢ W
  add_mem : ∀ {x y}, x ∈ˢ W → y ∈ˢ W → add S x y ∈ˢ W
  smul_mem : ∀ {a x}, a ∈ˢ FieldGraph.carrier (scalarField S) → x ∈ˢ W → smul S a x ∈ˢ W

namespace VectorSpaceGraph

/-- **Source:** Jech, Chapter 5, subspaces in the basis application, p. 50.
**Statement:** The graph subspace predicate agrees with the earlier subspace
predicate for the evaluated vector operations.
**Proof:** The carrier, zero, and two closure conditions coincide.
**Formalization:** Both predicates refer to the same internal candidate set. -/
theorem isSubspace_iff {S W : V} (hS : IsVectorSpaceGraph S) :
    IsVectorGraphSubspace S W ↔ IsVectorSubspace hS.toIsVectorSpaceOn W :=
  ⟨fun h => ⟨h.subset, h.zero_mem, h.add_mem, h.smul_mem⟩,
    fun h => ⟨h.subset, h.zero_mem, h.add_mem, h.smul_mem⟩⟩

/-- **Source:** Jech, Chapter 5, span in the basis application, p. 50.
**Definition:** Intersect the subspaces of the code containing the given generators.
**Rationale:** This gives the least subspace containing the generators on a valid carrier.
**Formalization:** Candidates are separated from the power set of the vector carrier. -/
noncomputable def span (S A : V) : V :=
  familyInter (carrier S) (sep (power (carrier S)) (fun W => IsVectorGraphSubspace S W ∧ A ⊆ˢ W))

/-- **Source:** Jech, Chapter 5, the defining span universal property, p. 50.
**Statement:** A vector lies in the span exactly when it belongs to the vector
carrier and to every coded subspace containing the generators.
**Proof:** Expand the separated family and the bounded intersection.
**Formalization:** The quantified subspaces are internal sets. -/
theorem mem_span {S A x : V} :
    x ∈ˢ span S A ↔ x ∈ˢ carrier S ∧
      ∀ W, IsVectorGraphSubspace S W → A ⊆ˢ W → x ∈ˢ W := by
  constructor
  · intro hx
    have hh := mem_familyInter.mp hx
    exact ⟨hh.1, fun W hW hAW => hh.2 W (mem_sep.mpr ⟨mem_power.mpr hW.subset, hW, hAW⟩)⟩
  · rintro ⟨hx, hall⟩
    exact mem_familyInter.mpr ⟨hx, fun W hW => hall W (mem_sep.mp hW).2.1 (mem_sep.mp hW).2.2⟩

/-- **Source:** Jech, Chapter 5, span in the basis application, p. 50.
**Statement:** The graph span equals the span formed with its evaluated operations.
**Proof:** The two bounded intersections quantify over exactly the same subspaces.
**Formalization:** Equality concerns the actual span sets. -/
theorem span_eq_linearSpan {S : V} (hS : IsVectorSpaceGraph S) (A : V) :
    span S A = linearSpan hS.toIsVectorSpaceOn A := by
  apply ext
  intro x
  rw [mem_span, mem_linearSpan]
  exact ⟨fun h => ⟨h.1, fun W hW => h.2 W ((isSubspace_iff hS).mpr hW)⟩,
    fun h => ⟨h.1, fun W hW => h.2 W ((isSubspace_iff hS).mp hW)⟩⟩

/-- **Source:** Jech, Chapter 5, closure of linear span, p. 50.
**Statement:** The span of a set in a valid code is a coded subspace.
**Proof:** Use the equality of spans and the established closure theorem.
**Formalization:** The addition and scalar action are the values of the original graphs. -/
theorem span_isSubspace {S : V} (hS : IsVectorSpaceGraph S) (A : V) :
    IsVectorGraphSubspace S (span S A) := by
  apply (isSubspace_iff hS).mpr
  rw [span_eq_linearSpan hS]
  exact linearSpan_isSubspace hS.toIsVectorSpaceOn A

/-- **Source:** Jech, Chapter 5, finite dependence in the basis application, p. 50.
**Statement:** A vector in the span of a set of vectors lies in the span of
some finite subset, and each such finite span is contained in the full span.
**Proof:** Apply the finite-witness theorem to the evaluated operations and identify its spans.
**Formalization:** The witnesses are finite internal subsets of the generator set. -/
theorem mem_span_iff_finite {S A x : V} (hS : IsVectorSpaceGraph S) (hA : A ⊆ˢ carrier S) :
    x ∈ˢ span S A ↔ ∃ H, FiniteSet H ∧ H ⊆ˢ A ∧ x ∈ˢ span S H := by
  simpa only [span_eq_linearSpan hS] using
    (mem_linearSpan_iff_finite (hE := hS.toIsVectorSpaceOn) (x := x) hA)

private theorem isSubspace_ofOperations_iff {F E z W : V}
    {a s : V → V → V} {n : V → V} (hF : IsFieldGraph F)
    (hE : IsVectorSpaceOn hF.toIsFieldOn E z a n s) :
    IsVectorGraphSubspace (ofOperations F E z a n s) W ↔ IsVectorSubspace hE W := by
  let S := ofOperations F E z a n s
  have hCarrier : carrier S = E := carrier_encode _ _ _ _ _ _
  have hZero : zero S = z := zero_encode _ _ _ _ _ _
  have hScalar : scalarField S = F := scalarField_encode _ _ _ _ _ _
  constructor
  · intro hW
    have hWE : W ⊆ˢ E := hCarrier ▸ hW.subset
    refine ⟨hWE, hZero ▸ hW.zero_mem, ?_, ?_⟩
    · intro x y hx hy
      have h : add S x y = a x y := add_ofOperations (hWE x hx) (hWE y hy)
      exact h ▸ hW.add_mem hx hy
    · intro c x hc hx
      have h : smul S c x = s c x := smul_ofOperations hc (hWE x hx)
      exact h ▸ hW.smul_mem (hScalar.symm ▸ hc) hx
  · intro hW
    refine ⟨hCarrier.symm ▸ hW.subset, hZero.symm ▸ hW.zero_mem, ?_, ?_⟩
    · intro x y hx hy
      have h : add S x y = a x y := add_ofOperations (hW.subset x hx) (hW.subset y hy)
      exact h.symm ▸ hW.add_mem hx hy
    · intro c x hc hx
      have hc' : c ∈ˢ FieldGraph.carrier F := hScalar ▸ hc
      have h : smul S c x = s c x := smul_ofOperations hc' (hW.subset x hx)
      exact h.symm ▸ hW.smul_mem hc' hx

/-- **Source:** Jech, Chapter 5, span in the basis application, p. 50.
**Statement:** Encoding existing vector operations preserves the exact span of every generator set.
**Proof:** Graph evaluation agrees with the original operations on their carriers,
so the two span definitions intersect the same subspaces.
**Formalization:** This compares to the original operations supplied to the encoder. -/
theorem span_ofOperations_eq {F E z : V} {a s : V → V → V} {n : V → V}
    (hF : IsFieldGraph F) (hE : IsVectorSpaceOn hF.toIsFieldOn E z a n s) (A : V) :
    span (ofOperations F E z a n s) A = linearSpan hE A := by
  have hCarrier : carrier (ofOperations F E z a n s) = E := carrier_encode _ _ _ _ _ _
  apply ext
  intro x
  rw [mem_span, mem_linearSpan, hCarrier]
  exact ⟨fun h => ⟨h.1, fun W hW => h.2 W ((isSubspace_ofOperations_iff hF hE).mpr hW)⟩,
    fun h => ⟨h.1, fun W hW => h.2 W ((isSubspace_ofOperations_iff hF hE).mp hW)⟩⟩

end VectorSpaceGraph

/-- **Source:** Jech, Chapter 5, independence in the basis application, p. 50.
**Definition:** A set of coded vectors is linearly independent if no member
lies in the span of the remaining vectors.
**Rationale:** This detects precisely when a generator can be eliminated.
**Formalization:** Removal and span are operations on internal sets. -/
def IsVectorGraphLinearlyIndependent (S A : V) : Prop :=
  A ⊆ˢ carrier S ∧ ∀ x, x ∈ˢ A → ¬ x ∈ˢ span S (diff A (sing x))

/-- **Source:** Jech, Chapter 5, basis application of Zorn, p. 50.
**Definition:** An internal set is a Hamel basis of a coded space if it is independent and spans the full carrier.
**Rationale:** Independence and generation are both required.
**Formalization:** The predicate depends only on the space code and the basis set. -/
def IsVectorGraphHamelBasis (S B : V) : Prop :=
  IsVectorGraphLinearlyIndependent S B ∧ span S B = carrier S

namespace VectorSpaceGraph

/-- **Source:** Jech, Chapter 5, independence in the basis application, p. 50.
**Statement:** Independence in a code agrees with independence for its evaluated operations.
**Proof:** Identify the spans of the sets with one member removed.
**Formalization:** The same set appears on both sides. -/
theorem linearlyIndependent_iff {S A : V} (hS : IsVectorSpaceGraph S) :
    IsVectorGraphLinearlyIndependent S A ↔ IsLinearlyIndependent hS.toIsVectorSpaceOn A := by
  simp only [IsVectorGraphLinearlyIndependent, IsLinearlyIndependent, span_eq_linearSpan hS]

/-- **Source:** Jech, Chapter 5, basis application of Zorn, p. 50.
**Statement:** The graph basis predicate agrees with the earlier Hamel basis predicate.
**Proof:** Use the independence equivalence and the equality of spans.
**Formalization:** The correspondence preserves the exact basis set. -/
theorem hamelBasis_iff {S B : V} (hS : IsVectorSpaceGraph S) :
    IsVectorGraphHamelBasis S B ↔ IsHamelBasis hS.toIsVectorSpaceOn B := by
  simp only [IsVectorGraphHamelBasis, IsHamelBasis, linearlyIndependent_iff hS, span_eq_linearSpan hS]

/-- **Source:** Jech, Chapter 5, basis application of Zorn, p. 50.
**Statement:** A set is a Hamel basis before encoding the operations exactly
when it is a Hamel basis of the resulting code.
**Proof:** The carrier and all spans agree, including the spans after removing a generator.
**Formalization:** The same basis set witnesses both predicates. -/
theorem hamelBasis_ofOperations_iff {F E z B : V} {a s : V → V → V} {n : V → V}
    (hF : IsFieldGraph F) (hE : IsVectorSpaceOn hF.toIsFieldOn E z a n s) :
    IsVectorGraphHamelBasis (ofOperations F E z a n s) B ↔ IsHamelBasis hE B := by
  have hCarrier : carrier (ofOperations F E z a n s) = E := carrier_encode _ _ _ _ _ _
  simp only [IsVectorGraphHamelBasis, IsVectorGraphLinearlyIndependent, IsHamelBasis,
    IsLinearlyIndependent, span_ofOperations_eq hF hE, hCarrier]

/-- **Source:** Jech, Chapter 5, basis application of Zorn, p. 50.
**Statement:** Under Choice, every independent set in a valid coded vector space extends to a Hamel basis.
**Proof:** Apply maximal independent extension to the evaluated space.
**Formalization:** The resulting set is a basis for the given code and contains the given independent set.
**Axiom note:** The Axiom of Choice is used by the original basis extension theorem. -/
theorem extends_hamelBasis (hAC : AxiomOfChoice V) {S A : V} (hS : IsVectorSpaceGraph S)
    (hA : IsVectorGraphLinearlyIndependent S A) :
    ∃ B, IsVectorGraphHamelBasis S B ∧ A ⊆ˢ B := by
  obtain ⟨B, hB, hAB⟩ := ((linearlyIndependent_iff hS).mp hA).extends_basis hAC
  exact ⟨B, (hamelBasis_iff hS).mpr hB, hAB⟩

/-- **Source:** Jech, Chapter 5, named application that every vector space has a basis, p. 50.
**Statement:** Under Choice, a valid vector-space code has an actual Hamel basis.
**Proof:** Apply the basis theorem to the evaluated vector operations and identify its witness.
**Formalization:** The result applies to arbitrary valid field codes and includes the zero space.
**Axiom note:** The Axiom of Choice is an explicit premise. -/
theorem exists_hamelBasis (hAC : AxiomOfChoice V) {S : V} (hS : IsVectorSpaceGraph S) :
    ∃ B, IsVectorGraphHamelBasis S B := by
  obtain ⟨B, hB⟩ := vectorSpace_basis hAC hS.toIsVectorSpaceOn
  exact ⟨B, (hamelBasis_iff hS).mpr hB⟩

end VectorSpaceGraph
end Jech.Chapter05
