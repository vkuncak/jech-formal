import Jech.Chapter05.AlgebraicFieldExtensions
import Jech.Chapter05.InternalAdjoinRoot
import Jech.Chapter05.FieldPartialEmbedding
import Jech.Chapter05.FieldPolynomialRoots

/-!
# Uniqueness of the algebraic closure

To compare two algebraic closures of the same base field, begin with the
map identifying their copies of the base. Order the partial embeddings
extending this map by inclusion of their graphs.

An element outside the domain of a partial embedding is algebraic over the
current domain. Its minimal polynomial is irreducible there. Transport the
coefficients by the partial embedding and choose a root in the target
closure. The simple extension obtained by adjoining a root maps into both
fields. The two maps from this extension match the previous graph and add
a value at the new element.

Zorn's lemma now gives an embedding defined on the entire source. Every
element of the target is algebraic over the image of this embedding. To
see that such an element is in the image, form its minimal polynomial over
the source and take a root in the source. In the simple extension the
adjoined root equals this source root: evaluation in the source is an
injective field map. Evaluation in the target identifies the original
target element with the image of that source root.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 FieldPolynomial Lean.Grind

universe u v w
variable {V : Type u} [SetTheory V]

private noncomputable def factorIntoSubset {F K : InternalField V} {A : V}
    (hA : F.FieldSubset A) (i : FieldEmbedding K.Point F.Point)
    (hi : ∀ x, (i x).val ∈ˢ A) : FieldEmbedding K.Point (F.subfield hA).Point := by
  let f : K.Point → (F.subfield hA).Point := fun x => ⟨(i x).val, hi x⟩
  let j := F.subfieldEmbedding hA
  have h (x : K.Point) : j (f x) = i x := Subtype.ext rfl
  refine FieldEmbedding.ofFieldMap (f := f) ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply j.injective
    rw [h, j.map_zero, i.map_zero]
  · apply j.injective
    rw [h, j.map_one, i.map_one]
  · intro a b
    apply j.injective
    rw [h, j.map_add, h, h, i.map_add]
  · intro a b
    apply j.injective
    rw [h, j.map_mul, h, h, i.map_mul]
  · intro a
    apply j.injective
    rw [h, j.map_neg, h, i.map_neg]

private theorem partial_extension {K F G : InternalField V}
    (i : FieldEmbedding K.Point F.Point) (j : FieldEmbedding K.Point G.Point)
    (hF : IsAlgebraic i) (hG : IsAlgebraicallyClosed G.Point) {g : V}
    (hg : IsFieldPartialEmbedding F G g) (hbase : IsFieldPartialEmbedding.fromEmbeddings i j ⊆ˢ g)
    (x : F.Point) :
    ∃ g', IsFieldPartialEmbedding F G g' ∧ g ⊆ˢ g' ∧ x.val ∈ˢ dom g' := by
  let D := F.subfield hg.domain_field
  let incl := F.subfieldEmbedding hg.domain_field
  let emb := hg.toEmbedding
  have hib (a : K.Point) : (i a).val ∈ˢ dom g := by
    refine mem_dom.mpr ⟨(j a).val, hbase _ ?_⟩
    exact IsFieldPartialEmbedding.mem_fromEmbeddings.mpr ⟨a, rfl, rfl⟩
  let ib : FieldEmbedding K.Point D.Point := factorIntoSubset hg.domain_field i hib
  have hx : IsAlgebraicElement incl x :=
    IsAlgebraicElement.enlarge_base ib incl ((hF x).congr_base (fun _ => Subtype.ext rfl))
  obtain ⟨p, hp, hxp, _⟩ := minimal_annihilator x incl.toFieldMap hx
  obtain ⟨y, hyp⟩ := hG (mapCoeffs emb p) (by rw [size_mapCoeffs]; exact hp.1)
  have hy : evalMap emb.toFun y p = 0 := by rw [evalMap_mapCoeffs emb FieldMap.id] at hyp; exact hyp
  let lF := D.adjoinRootLift hp incl hxp
  let lG := D.adjoinRootLift hp emb hy
  refine ⟨IsFieldPartialEmbedding.fromEmbeddings lF lG,
    IsFieldPartialEmbedding.fromEmbeddings_isPartial lF lG, ?_, ?_⟩
  · intro q hq
    obtain ⟨a, b, rfl⟩ := hg.function.1 q hq
    let d : D.Point := ⟨a, mem_dom.mpr ⟨b, hq⟩⟩
    refine IsFieldPartialEmbedding.mem_fromEmbeddings.mpr ⟨D.adjoinRootEmbedding hp d, ?_, ?_⟩
    · change a = (D.adjoinRootLift hp incl hxp (D.adjoinRootEmbedding hp d)).val
      rw [InternalField.adjoinRootLift_base]
      rfl
    · change b = (D.adjoinRootLift hp emb hy (D.adjoinRootEmbedding hp d)).val
      rw [InternalField.adjoinRootLift_base]
      exact (hg.toEmbedding_val hq).symm
  · refine mem_dom.mpr ⟨y.val, IsFieldPartialEmbedding.mem_fromEmbeddings.mpr
      ⟨D.adjoinedRoot hp, ?_, ?_⟩⟩
    · change x.val = (D.adjoinRootLift hp incl hxp (D.adjoinedRoot hp)).val
      rw [InternalField.adjoinRootLift_root]
    · change y.val = (D.adjoinRootLift hp emb hy (D.adjoinedRoot hp)).val
      rw [InternalField.adjoinRootLift_root]

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** If a source extension is algebraic and the target field is algebraically closed, there is a field embedding respecting the two base maps.
**Proof:** Enlarge each partial embedding by a root adjunction and apply Zorn to the bounded set of graph extensions.
**Formalization:** Each partial graph is an internal set and the final embedding agrees with the base graph.
**Axiom note:** Maximality uses the explicit Axiom of Choice premise. -/
theorem algebraicEmbedding_into_closed (hAC : AxiomOfChoice V) {K F G : InternalField V}
    (i : FieldEmbedding K.Point F.Point) (j : FieldEmbedding K.Point G.Point)
    (hF : IsAlgebraic i) (hG : IsAlgebraicallyClosed G.Point) :
    ∃ e : FieldEmbedding F.Point G.Point, ∀ x, e (i x) = j x := by
  obtain ⟨g, hg, hbase, hdom⟩ := IsFieldPartialEmbedding.exists_total_of_extend hAC
    (IsFieldPartialEmbedding.fromEmbeddings_isPartial i j) (fun g hg hb x hx _ =>
      partial_extension i j hF hG (g := g) hg hb ⟨x, hx⟩)
  refine ⟨hg.totalEmbedding hdom, fun x => Subtype.ext ?_⟩
  exact hg.totalEmbedding_val hdom (hbase _ (IsFieldPartialEmbedding.mem_fromEmbeddings.mpr ⟨x, rfl, rfl⟩))

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** An algebraic extension of an algebraically closed field is surjective as a field embedding.
**Proof:** An irreducible polynomial witnessing algebraicity has a root in the source. The two evaluations of the corresponding simple extension identify the target element with that root's image.
**Formalization:** The surjectivity witness comes from the universal property of the same quotient used in the embedding-extension step. -/
theorem algebraicEmbedding_surjective {K : Type v} {L : Type w} [Field K] [Field L]
    (e : FieldEmbedding K L) (hK : IsAlgebraicallyClosed K) (he : IsAlgebraic e) :
    Function.Surjective e.toFun := by
  intro y
  obtain ⟨p, hp, hyp, _⟩ := minimal_annihilator y e.toFieldMap (he y)
  obtain ⟨x, hxp⟩ := hK p hp.1
  have hroot : AdjoinRoot.root hp = AdjoinRoot.of hp x := by
    apply AdjoinRoot.lift_injective hp FieldMap.id hxp
    rw [AdjoinRoot.lift_root, AdjoinRoot.lift_of]
    rfl
  refine ⟨x, ?_⟩
  have h := congrArg (AdjoinRoot.lift hp e.toFieldMap hyp) hroot
  rw [AdjoinRoot.lift_root, AdjoinRoot.lift_of] at h
  exact h.symm

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** Two algebraic closures of the same internal field are isomorphic over that field.
**Proof:** Embed the first closure into the second, respecting the base. The target is algebraic over the image, so the embedding is surjective.
**Formalization:** The isomorphism is a bijective field embedding and respects the two specified base embeddings.
**Axiom note:** The Axiom of Choice is used through Zorn's lemma for partial field embeddings. -/
theorem algebraicClosure_isomorphic_over (hAC : AxiomOfChoice V) {K F G : InternalField V}
    (i : FieldEmbedding K.Point F.Point) (j : FieldEmbedding K.Point G.Point)
    (hF : IsAlgebraicClosure i) (hG : IsAlgebraicClosure j) :
    ∃ e : FieldEmbedding F.Point G.Point, Function.Surjective e.toFun ∧ ∀ x, e (i x) = j x := by
  obtain ⟨e, hbase⟩ := algebraicEmbedding_into_closed hAC i j hF.1 hG.2
  have he : IsAlgebraic e := fun x =>
    IsAlgebraicElement.enlarge_base i e ((hG.1 x).congr_base (fun a => (hbase a).symm))
  exact ⟨e, algebraicEmbedding_surjective e hF.2 he, hbase⟩

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The base-preserving isomorphism of two internal algebraic closures has an actual internal bijection graph.
**Proof:** Separate the pairs of the bijective embedding from the Cartesian product. Its graph preserves field operations and agrees with the given base maps.
**Formalization:** Both the set-theoretic bijection and the field laws are on the same graph. -/
theorem algebraicClosure_isomorphism_graph (hAC : AxiomOfChoice V) {K F G : InternalField V}
    (i : FieldEmbedding K.Point F.Point) (j : FieldEmbedding K.Point G.Point)
    (hF : IsAlgebraicClosure i) (hG : IsAlgebraicClosure j) :
    ∃ g : V, IsBijectionFrom g F.carrier G.carrier ∧ IsFieldPartialEmbedding F G g ∧
      ∀ x : K.Point, kpair (i x).val (j x).val ∈ˢ g := by
  obtain ⟨e, he, hbase⟩ := algebraicClosure_isomorphic_over hAC i j hF hG
  let g := IsFieldPartialEmbedding.fromEmbeddings FieldEmbedding.id e
  have hg := IsFieldPartialEmbedding.fromEmbeddings_isPartial FieldEmbedding.id e
  have hpair (x : F.Point) : kpair x.val (e x).val ∈ˢ g :=
    IsFieldPartialEmbedding.mem_fromEmbeddings.mpr ⟨x, rfl, rfl⟩
  have hdom : dom g = F.carrier := by
    apply Subset.antisymm hg.domain_subset
    intro x hx
    exact mem_dom.mpr ⟨_, hpair ⟨x, hx⟩⟩
  have hran : ran g = G.carrier := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨x, hx⟩ := mem_ran.mp hy
      exact (kpair_mem_prod.mp (hg.bound _ hx)).2
    · intro y hy
      obtain ⟨x, hx⟩ := he ⟨y, hy⟩
      have hxval : (e x).val = y := congrArg Subtype.val hx
      exact mem_ran.mpr ⟨x.val, hxval ▸ hpair x⟩
  refine ⟨g, ⟨⟨hg.function, hdom, fun _ h => hran ▸ h⟩,
    fun _ _ _ h₁ h₂ => hg.injective h₁ h₂, hran⟩, hg, ?_⟩
  intro x
  rw [← hbase x]
  exact hpair (i x)

end Jech.Chapter05
