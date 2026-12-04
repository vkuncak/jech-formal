import Jech.Chapter05.FieldGraphAlgebraicity
import Jech.Chapter05.FieldGraphAlgebraicRootExtension
import Jech.Chapter05.FieldGraphAlgebraicTower
import Jech.Chapter05.PolynomialGraphRootBounds
import Jech.Chapter05.FieldGraphReservoir

/-!
# The maximal graph-coded extension

Fix the field $K$ and a set $B$ into which the carrier of every algebraic
extension of $K$ injects. Admit the original names in $K$ and the tagged
names in $B\times\mathcal P(B)$. This gives one set of available names for
all candidates.

Take a maximal algebraic extension among the fields on this set. If a
polynomial lacks a root, adjoin a root in an algebraic extension and use
transitivity to keep the result algebraic over $K$. The size bound places
the enlarged field back among the candidates. The relabeling fixes all
previous points. If maximality put the new root in the old carrier, that
point would already have been a root there, a contradiction.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem new_root_not_in_image {F G j x p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (hj : IsFieldGraphEmbedding F G j)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p)
    (hroot : polynomialGraphEvaluate G j x p = FieldGraph.zero G)
    (hno : ¬ ∃ a, a ∈ˢ FieldGraph.carrier F ∧
      polynomialGraphEvaluate F (fieldGraphIdentity F) a p = FieldGraph.zero F) :
    ¬ x ∈ˢ ran j := by
  intro hx
  obtain ⟨a, hap⟩ := mem_ran.mp hx
  have ha := (kpair_mem_prod.mp (hj.bound _ hap)).1
  have hav := value_eq_of_pair hj.function hap
  have hval := polynomialGraphEvaluate_mem hF ha (fieldGraphIdentity_embedding hF).isInjectionFrom.1
    hp.domain.1 hp.domain.2
  have hv := polynomialGraphEvaluate_map hF hG hj ha (fieldGraphIdentity_embedding hF).isInjectionFrom.1
    hj.isInjectionFrom.1
    (fun b hb => (congrArg (value j) (fieldGraphIdentity_value hb)).symm) hp.domain.1 hp.domain.2
  rw [hav, hroot, ← hj.map_zero] at hv
  exact hno ⟨a, ha, hj.isInjectionFrom.value_injective hval hF.zero_mem hv⟩

private theorem extend_algebraic_candidate {K F G B j : V}
    (hAC : AxiomOfChoice V) (hK : IsFieldGraph K) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (hKF : IsFieldGraphInclusion K F) (hj : IsFieldGraphEmbedding F G j)
    (hFS : FieldGraph.carrier F ⊆ˢ extensionReservoir (FieldGraph.carrier K) B)
    (hFB : CardinalLE (FieldGraph.carrier F) B) (hGB : CardinalLE (FieldGraph.carrier G) B)
    (hKGA : IsFieldGraphAlgebraic K G (compose j (fieldGraphIdentity K))) :
    ∃ H l, IsFieldGraph H ∧ IsFieldGraphInclusion F H ∧
      FieldGraph.carrier H ⊆ˢ extensionReservoir (FieldGraph.carrier K) B ∧
      IsFieldGraphAlgebraic K H (fieldGraphIdentity K) ∧ IsFieldGraphIsomorphism G H l ∧
        ∀ x, x ∈ˢ FieldGraph.carrier F → value l (value j x) = x := by
  obtain ⟨g, hg⟩ := hGB
  obtain ⟨H, l, hH, hHS, hl, hfix⟩ :=
    exists_fieldGraph_transport_into_reservoir hAC hG hj hFS hFB hg
  let el := hl.toIsFieldGraphEmbedding
  have hFH := IsFieldGraphInclusion.of_embedding_fix hF hH (el.comp hj)
    (fun x hx => (el.value_comp hj hx).trans (hfix x hx))
  have hKH := hKF.trans hFH
  have hKFe := hKF.identity_embedding hK hF
  have hKGe := hj.comp hKFe
  have hc : compose l (compose j (fieldGraphIdentity K)) = fieldGraphIdentity K := by
    apply (el.comp hKGe).ext (hKH.identity_embedding hK hH)
    intro x hx
    rw [el.value_comp hKGe hx, hj.value_comp hKFe hx, fieldGraphIdentity_value hx,
      hfix x (hKF.carrier x hx)]
  refine ⟨H, l, hH, hFH, hHS, ?_, hl, hfix⟩
  intro x hx
  obtain ⟨y, hxy⟩ := mem_ran.mp (hl.ran_eq.symm ▸ hx)
  have hy := (kpair_mem_prod.mp (el.bound _ hxy)).1
  have hm := (hKGA y hy).map hG hH hKGe el hy
  rwa [hc, value_eq_of_pair el.function hxy] at hm

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A field has a graph-coded algebraic closure once algebraic
towers compose, missing roots can be adjoined algebraically, and there is
a fixed size bound for its algebraic extensions.
**Proof:** Take a maximal bounded graph extension and relabel an extension
with a new root into the same reservoir. The old names are fixed, so if
maximality puts the root's new name in the old carrier, injectivity puts
the root in the old field's image, contradicting the missing root.
**Formalization:** The hypotheses name the algebraic obligations. The
maximality, fixed reservoir, and relabeling use set graphs throughout.
**Axiom note:** Explicit Choice is used in Zorn's lemma and the size argument
for selecting a fresh tag. -/
theorem exists_fieldGraphAlgebraicClosure_of_root_step (hAC : AxiomOfChoice V)
    {K B : V} (hK : IsFieldGraph K)
    (hTrans : ∀ {F G e j : V}, IsFieldGraph F → IsFieldGraph G →
      IsFieldGraphEmbedding K F e → IsFieldGraphEmbedding F G j →
      IsFieldGraphAlgebraic K F e → IsFieldGraphAlgebraic F G j →
      IsFieldGraphAlgebraic K G (compose j e))
    (hAdjoin : ∀ {F p : V}, IsFieldGraph F →
      p ∈ˢ polynomialGraphSet (FieldGraph.carrier F) (FieldGraph.zero F) →
      vsucc (empty : V) ∈ˢ dom p →
      (¬ ∃ x, x ∈ˢ FieldGraph.carrier F ∧
        polynomialGraphEvaluate F (fieldGraphIdentity F) x p = FieldGraph.zero F) →
      ∃ G j x, IsFieldGraph G ∧ IsFieldGraphEmbedding F G j ∧ IsFieldGraphAlgebraic F G j ∧
        x ∈ˢ FieldGraph.carrier G ∧ polynomialGraphEvaluate G j x p = FieldGraph.zero G)
    (hSize : ∀ {F e : V}, IsFieldGraph F → IsFieldGraphEmbedding K F e →
      IsFieldGraphAlgebraic K F e → CardinalLE (FieldGraph.carrier F) B) :
    ∃ F, IsFieldGraph F ∧ IsFieldGraphInclusion K F ∧
      IsFieldGraphAlgebraicClosure K F (fieldGraphIdentity K) := by
  let S := extensionReservoir (FieldGraph.carrier K) B
  have hKS : FieldGraph.carrier K ⊆ˢ S := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  let good (F x : V) := IsFieldGraphAlgebraicElement K F (fieldGraphIdentity K) x
  -- Record inclusion in the point condition so that propagation uses the
  -- base embedding even at a generic chain stage.
  let candidate (F x : V) := IsFieldGraphInclusion K F ∧ good F x
  have base : ∀ x, x ∈ˢ FieldGraph.carrier K → candidate K x :=
    fun x hx => ⟨IsFieldGraphInclusion.refl K, fieldGraphIdentity_isAlgebraic hK x hx⟩
  have advance : ∀ F G, IsFieldGraph F → IsFieldGraph G → IsFieldGraphInclusion F G →
      ∀ x, x ∈ˢ FieldGraph.carrier F → candidate F x → candidate G x := by
    intro F G hF hG hFG x hx h
    exact ⟨h.1.trans hFG, h.2.of_inclusion hK hF hG h.1 hFG hx⟩
  obtain ⟨F, hF, hKF, hFS, hAll, hmax⟩ :=
    exists_maximalFieldGraph_with_property hAC K hK S hKS candidate base advance
  have hAlg : IsFieldGraphAlgebraic K F (fieldGraphIdentity K) :=
    fun x hx => (hAll x hx).2
  have hKFe := hKF.identity_embedding hK hF
  refine ⟨F, hF, hKF, ⟨hKFe, hAlg, ?_⟩⟩
  intro p hp hpos
  apply Classical.byContradiction
  intro hNo
  obtain ⟨G, j, x, hG, hj, hAlgFG, hx, hRoot⟩ := hAdjoin hF hp hpos hNo
  have hxNew := new_root_not_in_image hF hG hj (mem_polynomialGraphSet.mp hp) hRoot hNo
  have hAlgKG := hTrans hF hG hKFe hj hAlg hAlgFG
  obtain ⟨H, l, hH, hFH, hHS, hAlgH, hl, hfix⟩ :=
    extend_algebraic_candidate hAC hK hF hG hKF hj hFS (hSize hF hKFe hAlg)
      (hSize hG (hj.comp hKFe) hAlgKG) hAlgKG
  have hKH := hKF.trans hFH
  have hHF := hmax H hH hKH hHS (fun x hx => ⟨hKH, hAlgH x hx⟩) hFH
  let el := hl.toIsFieldGraphEmbedding
  let y := value l x
  have hyF : y ∈ˢ FieldGraph.carrier F := hHF _ (el.value_mem hx)
  have heq : value j y = x :=
    el.isInjectionFrom.value_injective (hj.value_mem hyF) hx (hfix y hyF)
  exact hxNew (mem_ran.mpr ⟨y, heq ▸ hj.pair hyF⟩)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn,
p. 50. **Statement:** A field code has an algebraic closure extending it
by inclusion, with an embedding that fixes the members of the base.
**Proof:** Use the finite-fiber size bound, algebraicity in towers, and
the irreducible root quotient in the maximal-extension argument.
**Formalization:** The field, embedding and all extension candidates
are sets in the original universe.
**Axiom note:** The construction assumes the internal Axiom of Choice. -/
theorem exists_fieldGraphAlgebraicClosure (hAC : AxiomOfChoice V) {K : V} (hK : IsFieldGraph K) :
    ∃ F, IsFieldGraph F ∧ IsFieldGraphInclusion K F ∧
      IsFieldGraphAlgebraicClosure K F (fieldGraphIdentity K) :=
  exists_fieldGraphAlgebraicClosure_of_root_step (B := prod (finiteSequences (FieldGraph.carrier K)) omega)
    hAC hK
    (fun hF hG he hj ha hb => IsFieldGraphAlgebraic.comp hAC hK hF hG he hj ha hb)
    (fun hF hp hpos _ => exists_algebraicFieldGraph_extension_with_root hAC hF
      (mem_polynomialGraphSet.mp hp) hpos)
    (fun hF he ha => fieldGraphAlgebraic_cardinalLE_finiteSequences hAC hK hF he ha)

end Jech.Chapter05
