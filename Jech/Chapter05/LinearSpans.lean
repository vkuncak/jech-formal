import Jech.Chapter05.FieldVectorSpaces
import Jech.Chapter03.Countability

/-!
# Subspaces, spans, and finite witnesses

## The smallest closed vector carrier

A **subspace** contains the zero vector and is closed under vector
addition and multiplication by every scalar. Negatives are then
automatic: multiplication by the scalar $-1$ gives the negative
vector. Intersecting any family of subspaces leaves these closure
properties intact.

For $A\subseteq E$, its **linear span** is the intersection of all
subspaces containing $A$. The intersection is bounded by $E$ and
the family of candidates is separated from $\mathcal P(E)$.
Consequently the span is an actual internal set. It is itself a
subspace, contains $A$, and is contained in every subspace that
contains $A$. These properties determine it uniquely.

This definition does not assume a spanning list or a basis.
It is the usual closure definition of linear span; the finite
witness theorem below recovers the crucial finite nature of
linear combinations from the finite arities of the operations.

<details class="proof" markdown="1">
<summary>Proof of the span properties</summary>

A vector in the span belongs to every candidate subspace.
Zero belongs to all candidates, as does the sum or scalar multiple
of vectors already belonging to all of them. Every generator
belongs to each candidate by definition. To prove minimality,
test membership against a specified subspace containing the
generators. Monotonicity follows because a subspace containing a
larger set of generators also contains any smaller one.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {K k0 k1 E v0 : V}
variable {addK mulK addE : V → V → V} {negK invK negE : V → V}
variable {smul : V → V → V}
variable {hK : IsFieldOn K k0 k1 addK mulK negK invK}
variable {hE : IsVectorSpaceOn hK E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, subspaces in the vector-space basis application, p.50.
**Definition:** A subspace is a vector-carrier subset containing zero and closed
under vector addition and scalar multiplication.
**Rationale:** These are the closure properties needed to define a linear span.
**Formalization:** The subspace is an actual subset of E; negation closure is derived below. -/
structure IsVectorSubspace (hE : IsVectorSpaceOn hK E v0 addE negE smul) (W : V) : Prop where
  subset : W ⊆ˢ E
  zero_mem : v0 ∈ˢ W
  add_mem : ∀ {x y}, x ∈ˢ W → y ∈ˢ W → addE x y ∈ˢ W
  smul_mem : ∀ {a x}, a ∈ˢ K → x ∈ˢ W → smul a x ∈ˢ W

/-- **Source:** Jech, Chapter 5, subspace inverses in the basis application, p.50.
**Statement:** A subspace is closed under vector negation.
**Proof:** Multiply by the scalar negative one and use the proved scalar negation identity.
**Formalization:** Negation closure follows from the stated subspace axioms. -/
theorem IsVectorSubspace.neg_mem {W x : V} (hW : IsVectorSubspace hE W) (hx : x ∈ˢ W) :
    negE x ∈ˢ W := by
  have hh := hW.smul_mem (hK.neg_closed hK.one_mem) hx
  rw [hE.neg_smul hK.one_mem (hW.subset x hx), hE.one_smul (hW.subset x hx)] at hh
  exact hh

/-- **Source:** Jech, Chapter 5, ambient candidate for linear span, p.50.
**Statement:** The whole vector carrier is a subspace.
**Proof:** Use the vector-space closure laws.
**Formalization:** Supplies a candidate for every carrier-bounded generator set. -/
theorem vectorSpace_whole_subspace (hE : IsVectorSpaceOn hK E v0 addE negE smul) :
    IsVectorSubspace hE E :=
  ⟨Subset.refl _, hE.zero_mem, hE.add_closed, hE.smul_closed⟩

/-- **Source:** Jech, Chapter 5, the zero subspace in the basis application, p.50.
**Statement:** The singleton containing the zero vector is a subspace.
**Proof:** Zero plus zero and every scalar multiple of zero are zero.
**Formalization:** Includes the zero-dimensional vector-space boundary. -/
theorem vectorSpace_zero_subspace (hE : IsVectorSpaceOn hK E v0 addE negE smul) :
    IsVectorSubspace hE (sing v0) := by
  refine ⟨fun x hx => (mem_sing.mp hx).symm ▸ hE.zero_mem, mem_sing.mpr rfl, ?_, ?_⟩
  · intro x y hx hy
    have hxe := mem_sing.mp hx
    have hye := mem_sing.mp hy
    subst x
    subst y
    exact mem_sing.mpr (hE.add_zero hE.zero_mem)
  · intro a x ha hx
    have hxe := mem_sing.mp hx
    subst x
    exact mem_sing.mpr (hE.smul_zero ha)

/-- **Source:** Jech, Chapter 5, span in the vector-space basis application, p.50.
**Definition:** The span is the carrier-bounded intersection of all subspaces containing the generators.
**Rationale:** Constructs the least closed vector carrier from the given set.
**Formalization:** Candidate subspaces form a separated subset of the actual power set of E. -/
noncomputable def linearSpan (hE : IsVectorSpaceOn hK E v0 addE negE smul) (A : V) : V :=
  familyInter E (sep (power E) (fun W => IsVectorSubspace hE W ∧ A ⊆ˢ W))

/-- **Source:** Jech, Chapter 5, the defining span universal property, p.50.
**Statement:** A vector is in the span exactly when it is in E and in every subspace containing the generators.
**Proof:** Unpack the bounded intersection and its separated candidate family.
**Formalization:** The quantified candidates are actual internal sets. -/
theorem mem_linearSpan {A x : V} :
    x ∈ˢ linearSpan hE A ↔
      x ∈ˢ E ∧ ∀ W, IsVectorSubspace hE W → A ⊆ˢ W → x ∈ˢ W := by
  constructor
  · intro hx
    have hh := mem_familyInter.mp hx
    exact ⟨hh.1, fun W hW hAW =>
      hh.2 W (mem_sep.mpr ⟨mem_power.mpr hW.subset, hW, hAW⟩)⟩
  · rintro ⟨hx, hall⟩
    exact mem_familyInter.mpr ⟨hx, fun W hW =>
      hall W (mem_sep.mp hW).2.1 (mem_sep.mp hW).2.2⟩

/-- **Source:** Jech, Chapter 5, closure of linear span, p.50.
**Statement:** The constructed span is itself a subspace.
**Proof:** Every candidate contains zero and preserves the two vector operations.
**Formalization:** The result is about the actual bounded-intersection carrier. -/
theorem linearSpan_isSubspace (hE : IsVectorSpaceOn hK E v0 addE negE smul) (A : V) :
    IsVectorSubspace hE (linearSpan hE A) := by
  refine ⟨fun _ hx => (mem_linearSpan.mp hx).1, ?_, ?_, ?_⟩
  · exact mem_linearSpan.mpr ⟨hE.zero_mem, fun _ hW _ => hW.zero_mem⟩
  · intro x y hx hy
    have hx' := mem_linearSpan.mp hx
    have hy' := mem_linearSpan.mp hy
    exact mem_linearSpan.mpr ⟨hE.add_closed hx'.1 hy'.1,
      fun W hW hAW => hW.add_mem (hx'.2 W hW hAW) (hy'.2 W hW hAW)⟩
  · intro a x ha hx
    have hx' := mem_linearSpan.mp hx
    exact mem_linearSpan.mpr ⟨hE.smul_closed ha hx'.1,
      fun W hW hAW => hW.smul_mem ha (hx'.2 W hW hAW)⟩

/-- **Source:** Jech, Chapter 5, generators belong to their span, p.50.
**Statement:** Every carrier-bounded generator belongs to its linear span.
**Proof:** It belongs to every candidate by the containment requirement.
**Formalization:** The generator-carrier bound is explicit. -/
theorem subset_linearSpan {A : V} (hA : A ⊆ˢ E) : A ⊆ˢ linearSpan hE A :=
  fun x hx => mem_linearSpan.mpr ⟨hA x hx, fun _ _ hAW => hAW x hx⟩

/-- **Source:** Jech, Chapter 5, minimality of linear span, p.50.
**Statement:** A subspace containing the generators contains their span.
**Proof:** Test the universal membership property at that subspace.
**Formalization:** Gives the exact minimality of the internal construction. -/
theorem linearSpan_minimal {A W : V} (hW : IsVectorSubspace hE W) (hAW : A ⊆ˢ W) :
    linearSpan hE A ⊆ˢ W :=
  fun _ hx => (mem_linearSpan.mp hx).2 W hW hAW

/-- **Source:** Jech, Chapter 5, enlargement of a spanning family, p.50.
**Statement:** Enlarging the generator set enlarges its span.
**Proof:** Every candidate containing the larger set also contains the smaller one.
**Formalization:** No simultaneous representation choice is involved. -/
theorem linearSpan_mono {A B : V} (hAB : A ⊆ˢ B) :
    linearSpan hE A ⊆ˢ linearSpan hE B := by
  intro x hx
  have hh := mem_linearSpan.mp hx
  exact mem_linearSpan.mpr ⟨hh.1, fun W hW hBW => hh.2 W hW (Subset.trans hAB hBW)⟩

/-- **Source:** Jech, Chapter 5, span fixes a subspace, p.50.
**Statement:** The span of an existing subspace is that subspace itself.
**Proof:** Combine generator inclusion with minimality.
**Formalization:** Equality concerns the actual internal carriers. -/
theorem IsVectorSubspace.span_eq {W : V} (hW : IsVectorSubspace hE W) :
    linearSpan hE W = W :=
  Subset.antisymm (linearSpan_minimal hW (Subset.refl _)) (subset_linearSpan hW.subset)

/-- **Source:** Jech, Chapter 5, empty generators and the zero-space boundary, p.50.
**Statement:** The empty set spans exactly the zero subspace.
**Proof:** The zero subspace contains the empty generators, and every span contains zero.
**Formalization:** The empty basis of a zero-dimensional space is retained. -/
theorem linearSpan_empty (hE : IsVectorSpaceOn hK E v0 addE negE smul) :
    linearSpan hE empty = sing v0 := by
  apply Subset.antisymm (linearSpan_minimal (vectorSpace_zero_subspace hE) (empty_subset _))
  intro x hx
  exact (mem_sing.mp hx).symm ▸ (linearSpan_isSubspace hE empty).zero_mem

/-!
## Every span membership has a finite witness

Although span was defined by an arbitrary intersection, membership
in it always uses only finitely many generators. To prove this
without assuming an expansion theorem, collect all spans of
finite subsets of $A$ and take their union. This union contains
$A$: a generator is already in the span of its singleton.

The union is a subspace. Zero belongs to the span of the empty
set. To add two vectors, take the union of the two finite
generator sets witnessing their membership; that finite union
contains both old spans. Scalar multiplication stays in the
same finite span. Minimality of the full span therefore puts
it inside this union. The reverse containment is monotonicity.

<details class="proof" markdown="1">
<summary>Proof of the finite witness theorem</summary>

The finite subsets form a separated subfamily of $\mathcal P(A)$.
Replacement forms their span family, and Union forms its union.
The preceding closure checks prove that this actual set is a
subspace containing $A$. If a vector belongs to the full span,
minimality puts it in this union, whose membership supplies a
particular finite subset witnessing the vector's membership.
Conversely the span of any subset of $A$ lies in the span of
$A$. The proof uses no Choice principle.

</details>
-/

/-- **Source:** Jech, Chapter 5, finite dependence in the vector-space basis argument, p.50.
**Statement:** A vector belongs to the span of A exactly when it belongs to the span of some finite subset of A.
**Proof:** The union of all finite-generator spans is itself a subspace containing A;
minimality gives one direction and monotonicity the other.
**Formalization:** Constructs the actual finite-subset, image, and union families.
**Axiom note:** No internal Choice principle is used. -/
theorem mem_linearSpan_iff_finite {A x : V} (hA : A ⊆ˢ E) :
    x ∈ˢ linearSpan hE A ↔
      ∃ H, FiniteSet H ∧ H ⊆ˢ A ∧ x ∈ˢ linearSpan hE H := by
  let F := sep (power A) (fun H => FiniteSet H)
  let U := sUnion (image (linearSpan hE) F)
  have hF : ∀ H, H ∈ˢ F → H ⊆ˢ A ∧ FiniteSet H :=
    fun _ h => ⟨mem_power.mp (mem_sep.mp h).1, (mem_sep.mp h).2⟩
  have hU : IsVectorSubspace hE U := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp hy
      obtain ⟨H, _, rfl⟩ := mem_image.mp hW
      exact (linearSpan_isSubspace hE H).subset y hyW
    · refine mem_sUnion.mpr ⟨linearSpan hE empty, mem_image.mpr ⟨empty, ?_, rfl⟩,
        (linearSpan_isSubspace hE empty).zero_mem⟩
      exact mem_sep.mpr ⟨mem_power.mpr (empty_subset A), empty_finiteSet⟩
    · intro y z hy hz
      obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp hy
      obtain ⟨H, hHF, rfl⟩ := mem_image.mp hW
      obtain ⟨W', hW', hzW⟩ := mem_sUnion.mp hz
      obtain ⟨J, hJF, rfl⟩ := mem_image.mp hW'
      have hHJ : binUnion H J ∈ˢ F := by
        refine mem_sep.mpr ⟨mem_power.mpr ?_, finiteSet_binUnion (hF H hHF).2 (hF J hJF).2⟩
        intro a ha
        exact (mem_binUnion.mp ha).elim ((hF H hHF).1 a) ((hF J hJF).1 a)
      refine mem_sUnion.mpr ⟨linearSpan hE (binUnion H J), mem_image.mpr
        ⟨binUnion H J, hHJ, rfl⟩, (linearSpan_isSubspace hE _).add_mem ?_ ?_⟩
      · exact linearSpan_mono (fun a ha => mem_binUnion.mpr (Or.inl ha)) y hyW
      · exact linearSpan_mono (fun a ha => mem_binUnion.mpr (Or.inr ha)) z hzW
    · intro a y ha hy
      obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp hy
      obtain ⟨H, hHF, rfl⟩ := mem_image.mp hW
      exact mem_sUnion.mpr ⟨linearSpan hE H, mem_image.mpr ⟨H, hHF, rfl⟩,
        (linearSpan_isSubspace hE H).smul_mem ha hyW⟩
  have hAU : A ⊆ˢ U := by
    intro y hy
    have hsing : sing y ⊆ˢ A := fun z hz => (mem_sing.mp hz).symm ▸ hy
    exact mem_sUnion.mpr ⟨linearSpan hE (sing y),
      mem_image.mpr ⟨sing y, mem_sep.mpr ⟨mem_power.mpr hsing, finiteSet_singleton y⟩, rfl⟩,
      subset_linearSpan (Subset.trans hsing hA) y (mem_sing.mpr rfl)⟩
  constructor
  · intro hx
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp (linearSpan_minimal hU hAU x hx)
    obtain ⟨H, hHF, rfl⟩ := mem_image.mp hW
    exact ⟨H, (hF H hHF).2, (hF H hHF).1, hxW⟩
  · rintro ⟨H, _, hHA, hxH⟩
    exact linearSpan_mono hHA x hxH

end Jech.Chapter05
