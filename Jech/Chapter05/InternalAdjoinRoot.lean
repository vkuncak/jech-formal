import Jech.Chapter04.AlgebraicReals
import Jech.Chapter05.AdjoinFieldRootAlgebraic

/-!
# The internal set quotient for adjoining one root

A finite sequence of members of a field gives the coefficients of a
polynomial. Two coefficient sequences present the same residue when
their polynomials differ by a multiple of the given irreducible
polynomial. Each residue is represented by the set of all its coefficient
sequences. The field carrier is the set of these equivalence classes.

The base embedding sends a coefficient to the class of its constant
polynomial. The distinguished root is the class of the variable.
Evaluation at a root in another extension defines the unique field map
that extends the chosen coefficient embedding and sends the distinguished
root to that root.
-/

namespace Jech.Chapter05.InternalField

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04
open Lean.Grind FieldPolynomial

universe u
variable {V : Type u} [SetTheory V] (F : InternalField V)

private theorem coefficient_mem (s : {z : V // z ∈ˢ finiteSequences F.carrier})
    {x : V} (hx : x ∈ finiteSequenceList s.val) : x ∈ˢ F.carrier := by
  obtain ⟨n, hn, hg⟩ := mem_finiteSequences.mp s.property
  have hseq : IsFiniteSequence s.val := ⟨n, hn, ordinal_natural hn, hg.1, hg.2.1⟩
  exact (finiteSequence_mem_iff_list hseq).mp s.property x hx

private noncomputable def coefficients (s : {z : V // z ∈ˢ finiteSequences F.carrier}) :
    List F.Point :=
  (finiteSequenceList s.val).attachWith (fun x => x ∈ˢ F.carrier) (fun _ hx => F.coefficient_mem s hx)

private theorem coefficients_surjective : Function.Surjective F.coefficients := by
  intro l
  let s : {z : V // z ∈ˢ finiteSequences F.carrier} :=
    ⟨finiteSequenceOfList (l.map Subtype.val), finiteSequenceOfList_mem_iff.mpr (by
      intro x hx
      obtain ⟨y, _, he⟩ := List.mem_map.mp hx
      exact he ▸ y.property)⟩
  refine ⟨s, (List.map_inj_right (f := fun a : F.Point => a.val) (fun _ _ => Subtype.ext)).mp ?_⟩
  unfold coefficients
  rw [List.attachWith_map_subtype_val]
  exact finiteSequenceList_ofList (l.map Subtype.val)

variable {p : FieldPolynomial F.Point} (hp : Irreducible p)

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Definition:** Interpret an internal finite sequence as its polynomial residue.
**Rationale:** The fibres of this map are the equivalence classes forming the set quotient.
**Formalization:** The input graph has a finite natural-number domain. -/
noncomputable def adjoinRootResidue (s : {z : V // z ∈ˢ finiteSequences F.carrier}) :
    AdjoinRoot hp :=
  AdjoinRoot.ofList hp (F.coefficients s)

private theorem adjoinRootResidue_surjective : Function.Surjective (F.adjoinRootResidue hp) :=
  (AdjoinRoot.ofList_surjective hp).comp F.coefficients_surjective

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Definition:** The field formed by adjoining a root of an irreducible polynomial.
**Rationale:** The carrier consists of the actual equivalence classes of finite coefficient sequences.
**Formalization:** The quotient classes lie in the power set of the finite-sequence set. -/
noncomputable def adjoinRoot : InternalField V :=
  internalizeQuotient (F.adjoinRootResidue hp) (F.adjoinRootResidue_surjective hp)

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Definition:** Identify a typed polynomial residue with its actual equivalence class.
**Rationale:** This embedding transports the polynomial operations to the internal quotient.
**Formalization:** These operations act on the full classes, including their underlying set values. -/
noncomputable def adjoinRootClass : FieldEmbedding (AdjoinRoot hp) (F.adjoinRoot hp).Point :=
  internalizeQuotientEmbedding (F.adjoinRootResidue hp) (F.adjoinRootResidue_surjective hp)

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Statement:** Every point of the extension is the equivalence class of a polynomial residue.
**Proof:** The carrier contains exactly the fibres of the residue map.
**Formalization:** Each field point is a member of the carrier built by Separation. -/
theorem adjoinRootClass_surjective : Function.Surjective (F.adjoinRootClass hp) :=
  internalizeQuotientEmbedding_surjective (F.adjoinRootResidue hp) (F.adjoinRootResidue_surjective hp)

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Statement:** The equivalence class of a residue consists precisely of the coefficient sequences
with that residue.
**Proof:** Membership in the actual quotient class is membership in the corresponding fibre.
**Formalization:** The sequence is an element of the internal finite-sequence set. -/
theorem mem_adjoinRootClass (x : AdjoinRoot hp) (s : {z : V // z ∈ˢ finiteSequences F.carrier}) :
    s.val ∈ˢ (F.adjoinRootClass hp x).val ↔ F.adjoinRootResidue hp s = x :=
  mem_internalizeQuotientEmbedding _ _ x s

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Definition:** The canonical embedding of the base field in the internal root extension.
**Rationale:** Each coefficient is sent to its constant polynomial class.
**Formalization:** The embedding preserves both constants and the field operations. -/
noncomputable def adjoinRootEmbedding : FieldEmbedding F.Point (F.adjoinRoot hp).Point :=
  (F.adjoinRootClass hp).comp (FieldEmbedding.ofFieldMap (AdjoinRoot.of_isFieldMap hp))

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Definition:** The distinguished root in the internal root extension.
**Rationale:** It is the actual class of the polynomial variable.
**Formalization:** This point belongs to the actual quotient carrier. -/
noncomputable def adjoinedRoot : (F.adjoinRoot hp).Point :=
  F.adjoinRootClass hp (AdjoinRoot.root hp)

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Statement:** Evaluation at the distinguished root produces the class of the given polynomial.
**Proof:** Evaluation already has this property in the typed quotient, and the class map
preserves field operations.
**Formalization:** The coefficient map is the canonical embedding into the set quotient. -/
theorem eval_adjoinedRoot (q : FieldPolynomial F.Point) :
    evalMap (F.adjoinRootEmbedding hp).toFun (F.adjoinedRoot hp) q =
      F.adjoinRootClass hp (AdjoinRoot.mk hp q) := by
  change evalMap ((F.adjoinRootClass hp).toFun ∘ AdjoinRoot.of hp)
    ((F.adjoinRootClass hp).toFun (AdjoinRoot.root hp)) q = _
  rw [← map_evalMap (AdjoinRoot.root hp) (F.adjoinRootClass hp).toFieldMap
    (AdjoinRoot.of_isFieldMap hp), AdjoinRoot.evalMap_of_root]

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Statement:** The irreducible polynomial vanishes at the distinguished root in the internal field.
**Proof:** Transport the quotient root equation along the class embedding.
**Formalization:** The zero is the zero point of the actual quotient field. -/
theorem adjoinedRoot_equation :
    evalMap (F.adjoinRootEmbedding hp).toFun (F.adjoinedRoot hp) p = 0 := by
  change evalMap ((F.adjoinRootClass hp).toFun ∘ AdjoinRoot.of hp)
    ((F.adjoinRootClass hp).toFun (AdjoinRoot.root hp)) p = _
  rw [← map_evalMap (AdjoinRoot.root hp) (F.adjoinRootClass hp).toFieldMap
    (AdjoinRoot.of_isFieldMap hp), AdjoinRoot.root_equation]
  exact (F.adjoinRootClass hp).map_zero

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Statement:** The internal single-root extension is algebraic over its base.
**Proof:** Transfer a nonzero polynomial witness for each residue along the class map.
**Formalization:** The statement uses the canonical internal extension embedding. -/
theorem adjoinRoot_isAlgebraic : IsAlgebraic (F.adjoinRootEmbedding hp) := by
  intro z
  obtain ⟨y, rfl⟩ := F.adjoinRootClass_surjective hp z
  obtain ⟨q, hq, he⟩ := AdjoinRoot.isAlgebraic hp y
  refine ⟨q, hq, ?_⟩
  change evalMap ((F.adjoinRootClass hp).toFun ∘ AdjoinRoot.of hp)
    ((F.adjoinRootClass hp).toFun y) q = _
  rw [← map_evalMap y (F.adjoinRootClass hp).toFieldMap (AdjoinRoot.of_isFieldMap hp)]
  change evalMap (AdjoinRoot.of hp) y q = 0 at he
  rw [he]
  exact (F.adjoinRootClass hp).map_zero

/-- **Source:** Jech, Chapter 5, single-root extension, p.50.
**Statement:** A root of a polynomial with no base root lies outside the base image.
**Proof:** The class embedding is injective, and the typed quotient root is outside the base image.
**Formalization:** The inequality compares actual points of the internal quotient. -/
theorem adjoinedRoot_ne_base (hn : ∀ a : F.Point, evalMap id a p ≠ 0) (a : F.Point) :
    F.adjoinedRoot hp ≠ F.adjoinRootEmbedding hp a :=
  fun he => AdjoinRoot.root_ne_of_of_no_root hp hn a ((F.adjoinRootClass hp).injective he)

variable {G : InternalField V} (e : FieldEmbedding F.Point G.Point) {x : G.Point}
variable (hx : evalMap e.toFun x p = 0)

/-- **Source:** Jech, Chapter 5, universal property of a root adjunction, p.50.
**Definition:** Extend a base embedding to the internal single-root extension by mapping its root
to a prescribed root.
**Rationale:** Decode an equivalence class to a residue, then evaluate that residue at the root.
**Formalization:** Both its domain and target are internal field carriers. -/
noncomputable def adjoinRootLift : FieldEmbedding (F.adjoinRoot hp).Point G.Point :=
  (FieldEmbedding.ofFieldMap (AdjoinRoot.lift_isFieldMap hp e.toFieldMap hx)).comp
    ((F.adjoinRootClass hp).inverse (F.adjoinRootClass_surjective hp))

/-- **Source:** Jech, Chapter 5, universal property of a root adjunction, p.50.
**Statement:** The lift extends the prescribed embedding on the original field.
**Proof:** The inverse class map returns the constant polynomial residue for each coefficient.
**Formalization:** The preservation equation holds on every member of the base carrier. -/
theorem adjoinRootLift_base (a : F.Point) :
    F.adjoinRootLift hp e hx (F.adjoinRootEmbedding hp a) = e a := by
  change AdjoinRoot.lift hp e.toFieldMap hx
    ((F.adjoinRootClass hp).inverse (F.adjoinRootClass_surjective hp)
      (F.adjoinRootClass hp (AdjoinRoot.of hp a))) = _
  rw [FieldEmbedding.inverse_apply, AdjoinRoot.lift_of]

/-- **Source:** Jech, Chapter 5, universal property of a root adjunction, p.50.
**Statement:** The lift takes the distinguished root to the prescribed root.
**Proof:** The inverse class map returns the residue of the variable.
**Formalization:** The root is sent to the prescribed member of the target field. -/
theorem adjoinRootLift_root : F.adjoinRootLift hp e hx (F.adjoinedRoot hp) = x := by
  change AdjoinRoot.lift hp e.toFieldMap hx
    ((F.adjoinRootClass hp).inverse (F.adjoinRootClass_surjective hp)
      (F.adjoinRootClass hp (AdjoinRoot.root hp))) = _
  rw [FieldEmbedding.inverse_apply, AdjoinRoot.lift_root]

/-- **Source:** Jech, Chapter 5, universal property of a root adjunction, p.50.
**Statement:** The values on the original field and the distinguished root determine the lift.
**Proof:** Composing with the class representation reduces the claim to evaluation of residues.
**Formalization:** Pointwise equality determines equality of the bundled embeddings. -/
theorem adjoinRootLift_unique (g : FieldEmbedding (F.adjoinRoot hp).Point G.Point)
    (hbase : ∀ a, g (F.adjoinRootEmbedding hp a) = e a)
    (hroot : g (F.adjoinedRoot hp) = x) :
    g = F.adjoinRootLift hp e hx := by
  have he : (g.comp (F.adjoinRootClass hp)).toFun = AdjoinRoot.lift hp e.toFieldMap hx :=
    AdjoinRoot.lift_unique hp e.toFieldMap hx (g.comp (F.adjoinRootClass hp)).toFieldMap hbase hroot
  apply FieldEmbedding.ext
  intro y
  obtain ⟨z, rfl⟩ := F.adjoinRootClass_surjective hp y
  change (g.comp (F.adjoinRootClass hp)).toFun z = AdjoinRoot.lift hp e.toFieldMap hx
    ((F.adjoinRootClass hp).inverse (F.adjoinRootClass_surjective hp) (F.adjoinRootClass hp z))
  rw [he, FieldEmbedding.inverse_apply]

end Jech.Chapter05.InternalField
