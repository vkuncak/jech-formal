import Jech.Chapter05.InternalAdjoinRoot
import Jech.Chapter05.AlgebraicExtensionSize
import Jech.Chapter05.AlgebraicTowerSpan
import Jech.Chapter05.FieldExtensionPoset
import Jech.Chapter05.FieldExtensionReservoir

/-!
# Algebraic closure by maximal extension

A field extension is **algebraic** if every element satisfies a nonzero
polynomial over the base field. An **algebraic closure** is an algebraic
extension in which every nonconstant polynomial has a root. The
existence assertion applies to every field, in any characteristic.

For an irreducible polynomial $p$ over a field $F$, the quotient
$F[X]/(p)$ is a field that contains a copy of $F$ and a distinguished
root of $p$. This is the operation that will extend a candidate
algebraic field. Before applying Zorn's lemma, we need an actual set
of candidates. We will describe every candidate by its carrier and
operation graphs on a fixed set.

<details class="proof" markdown="1">
<summary>Proof of existence</summary>

Let $K$ be the base field. A nonzero polynomial has at most its degree
many distinct roots. In any algebraic extension, we can therefore
encode each element by a finite sequence of coefficients in $K$ and
its index in a finite list of roots. Write $B$ for the set of all
such pairs of a finite sequence and a natural number.

Use the base field together with $B\times\mathcal P(B)$ as the set
of allowed points. The second coordinate supplies a tag. If a
carrier injects into $B$, Cantor's theorem guarantees a tag absent
from its second coordinates. We can give that tag to all genuinely
new points when placing an extension in the same set, while keeping
the old points fixed.

Order the candidates by inclusion of their carriers and their
operations. A chain has a union field, because any finite collection
of arguments occurs together at one stage of the chain. Every point
of the union is algebraic over $K$ using its equation at that stage.
Zorn's lemma now gives a maximal candidate $F$.

If a nonconstant polynomial over $F$ had no root in $F$, choose an
irreducible factor $p$. Adjoin a root of $p$ by the quotient
$F[X]/(p)$. This extension is algebraic over $F$, hence over $K$ by
transitivity. Its points can again be labeled inside the fixed set
without moving $F$. The new root cannot be one of the old points,
as its polynomial had no root there. This contradicts maximality,
so $F$ is an algebraic closure.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Lean.Grind FieldPolynomial

universe u v w
variable {V : Type u} [SetTheory V]

private theorem transport_algebraic {A : Type u} {B : Type v} {C : Type w}
    [Field A] [Field B] [Field C]
    (f : FieldEmbedding A B) (g : FieldEmbedding B C) {x : B}
    (hx : IsAlgebraicElement f x) : IsAlgebraicElement (g.comp f) (g x) := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p, hp, ?_⟩
  change evalMap (g.toFun ∘ f.toFun) (g x) p = 0
  rw [← map_evalMap x g.toFieldMap f.toFieldMap, he, g.map_zero]

private theorem base_point_is_algebraic {A : Type u} {B : Type v} [Field A] [Field B]
    (f : FieldEmbedding A B) (x : A) : IsAlgebraicElement f (f x) := by
  refine ⟨X - C x, ?_, ?_⟩
  · intro he
    have hs := size_eq_zero_iff.mpr he
    rw [size_X_sub_C] at hs
    omega
  · have hw := evalMap_isFieldMap (f x) f.toFieldMap
    rw [hw.map_sub, evalMap_X (f x) f.toFieldMap, evalMap_C (f x) f.toFieldMap]
    change f x - f x = 0
    grind

private theorem comp_inclusion_agrees {A B C : InternalField V}
    (hAB : FieldInclusion A B) (hAC : FieldInclusion A C) (hBC : FieldInclusion B C) (x : A.Point) :
    (hBC.embedding.comp hAB.embedding) x = hAC.embedding x := by
  apply Subtype.ext
  change (hBC.embedding (hAB.embedding x)).val = (hAC.embedding x).val
  rw [hBC.embedding_val, hAB.embedding_val, hAC.embedding_val]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Every internal field has an algebraic closure containing it.
**Proof idea:** Apply Zorn to the algebraic fields in a fixed reservoir,
and use single-root adjunction to show that a maximal field is closed.
**Formalization:** Both the quotient field used to adjoin a root and
the final field have actual set carriers. The inclusion fixes each base point.
**Axiom note:** The Axiom of Choice is an explicit premise in the
application of Zorn and in the reservoir argument. -/
theorem exists_internalAlgebraicClosure (hAC : AxiomOfChoice V) (K : InternalField V) :
    ∃ (F : InternalField V) (hKF : FieldInclusion K F), IsAlgebraicClosure hKF.embedding := by
  classical
  let B := prod (finiteSequences K.carrier) omega
  let S := extensionReservoir K.carrier B
  have hKS : K.carrier ⊆ˢ S := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  let good (F : InternalField V) (hKF : FieldInclusion K F) (x : F.Point) :=
    IsAlgebraicElement hKF.embedding x
  have hbase (x : K.Point) : good K (FieldInclusion.refl K) x := by
    let h := FieldInclusion.refl K
    have he : h.embedding x = x := Subtype.ext (h.embedding_val x)
    exact he ▸ base_point_is_algebraic h.embedding x
  have hstep (F G : InternalField V) (hKF : FieldInclusion K F) (hKG : FieldInclusion K G)
      (hFG : FieldInclusion F G) (x : F.Point) (hx : good F hKF x) :
      good G hKG (hFG.embedding x) :=
    (transport_algebraic hKF.embedding hFG.embedding hx).congr_base
      (comp_inclusion_agrees hKF hKG hFG)
  obtain ⟨F, hKF, hFS, hF, hmax⟩ :=
    exists_maximalField_with_property hAC K S hKS good hbase hstep
  refine ⟨F, hKF, hF, ?_⟩
  intro p hp
  apply Classical.byContradiction
  intro hno
  obtain ⟨q, r, hq, he⟩ := exists_irreducible_factor hp
  have hqr : ∀ a : F.Point, evalMap id a q ≠ 0 := by
    intro a hqz
    apply hno
    refine ⟨a, ?_⟩
    rw [he, (evalMap_isFieldMap a FieldMap.id).map_mul, hqz, Semiring.zero_mul]
  let E := F.adjoinRoot hq
  let j : FieldEmbedding F.Point E.Point := F.adjoinRootEmbedding hq
  have hE : IsAlgebraic (j.comp hKF.embedding) :=
    IsAlgebraic.comp hKF.embedding j hF (F.adjoinRoot_isAlgebraic hq)
  obtain ⟨codeOld, hcodeOld⟩ := exists_algebraicPointInjection hKF.embedding hF
  obtain ⟨codeNew, hcodeNew⟩ := exists_algebraicPointInjection (j.comp hKF.embedding) hE
  have hFB : CardinalLE F.carrier B := cardinalLE_of_pointInjection codeOld hcodeOld
  obtain ⟨label, hinj, hfix⟩ :=
    exists_extensionLabeling hAC hFS hFB j.toFun j.injective codeNew hcodeNew
  let G := InternalField.internalize label hinj
  let g : FieldEmbedding E.Point G.Point := InternalField.internalizeEmbedding label hinj
  have hval (x : F.Point) : (g (j x)).val = x.val := hfix x
  have hFG : FieldInclusion F G := ⟨g.comp j, hval⟩
  have hKG : FieldInclusion K G := hKF.trans hFG
  have hc (x : K.Point) : (g.comp (j.comp hKF.embedding)) x = hKG.embedding x := by
    apply Subtype.ext
    change (g (j (hKF.embedding x))).val = (hKG.embedding x).val
    rw [hval, hKF.embedding_val, hKG.embedding_val]
  have hG (x : G.Point) : good G hKG x := by
    obtain ⟨e, rfl⟩ := InternalField.internalizeEmbedding_surjective label hinj x
    exact (transport_algebraic (j.comp hKF.embedding) g (hE e)).congr_base hc
  have hGF := hmax G hKG (InternalField.internalize_subset label hinj) hG hFG
  let z : G.Point := g (F.adjoinedRoot hq)
  let a : F.Point := ⟨z.val, hGF _ z.property⟩
  have hz : F.adjoinedRoot hq = j a := g.injective (Subtype.ext (hval a).symm)
  exact F.adjoinedRoot_ne_base hq hqr a hz

end Jech.Chapter05
