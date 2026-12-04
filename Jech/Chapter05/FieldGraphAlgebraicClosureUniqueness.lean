import Jech.Chapter05.FieldGraphSubfields
import Jech.Chapter05.PolynomialGraphTransportEvaluation
import Jech.Chapter05.PolynomialGraphMinimal
import Jech.Chapter05.PolynomialGraphAdjoinIrreducible
import Jech.Chapter05.FieldGraphAdjoinEvaluation

/-!
# Subfields and maximal embeddings in the set universe

A partial field graph embedding has a domain closed under the field
operations. Restricting the four operation graphs gives a field code on
that exact domain. This construction retains all the old graph pairs
when the partial embedding is viewed as a total embedding of the subfield.

For two extensions of a specified base field, the composite of the
inverse of the first base embedding with the second base embedding is
their initial partial graph. To obtain a total embedding, extend that
graph by an input at a time and use Zorn's lemma. Surjectivity is a
separate condition on the resulting graph and gives an isomorphism over
the base.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

namespace IsPartialFieldGraphEmbedding

variable {F G g : V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The domain set of a partial embedding is closed under the source operations and contains its constants.
**Proof:** Operations on any pair of domain members have graph pairs by preservation.
**Formalization:** This supplies the restricted field code on the graph's actual domain. -/
theorem domain_subcarrier (h : IsPartialFieldGraphEmbedding F G g) :
    FieldGraph.Subcarrier F (dom g) := by
  refine ⟨h.domain_subset, mem_dom.mpr ⟨_, h.zero⟩, mem_dom.mpr ⟨_, h.one⟩, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨a, ha⟩ := mem_dom.mp hx
    obtain ⟨b, hb⟩ := mem_dom.mp hy
    exact mem_dom.mpr ⟨_, h.add ha hb⟩
  · intro x y hx hy
    obtain ⟨a, ha⟩ := mem_dom.mp hx
    obtain ⟨b, hb⟩ := mem_dom.mp hy
    exact mem_dom.mpr ⟨_, h.mul ha hb⟩
  · intro x hx
    obtain ⟨a, ha⟩ := mem_dom.mp hx
    exact mem_dom.mpr ⟨_, h.neg ha⟩
  · intro x hx
    obtain ⟨a, ha⟩ := mem_dom.mp hx
    exact mem_dom.mpr ⟨_, h.inv ha⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A partial embedding is a total embedding of the field restricted to its domain.
**Proof:** Restriction agrees on all retained arguments, and graph evaluation preserves the source operations there.
**Formalization:** The embedding graph itself is unchanged, so its pairs can be reused in extensions. -/
theorem total_on_domain (h : IsPartialFieldGraphEmbedding F G g) (hF : IsFieldGraph F) :
    IsFieldGraphEmbedding (FieldGraph.restrictCarrier F (dom g)) G g := by
  let Di := FieldGraph.restrictCarrier F (dom g)
  have hD := h.domain_subcarrier.isFieldGraph_restrictCarrier hF
  have hinc := h.domain_subcarrier.inclusion_restrictCarrier hF
  have hd := FieldGraph.restrictCarrier_carrier F (dom g)
  have hpair {x : V} (hx : x ∈ˢ FieldGraph.carrier Di) : kpair x (value g x) ∈ˢ g :=
    pair_value_mem h.function (hd ▸ hx)
  have hval {x : V} (hx : x ∈ˢ FieldGraph.carrier Di) : value (graph (dom g) id) x = x :=
    value_graph_on _ id (hd ▸ hx)
  refine IsFieldGraphEmbedding.of_preserves hD ⟨⟨h.function, hd.symm, h.range_subset⟩, h.injective⟩
    ?_ ?_ ?_ ?_ ?_ ?_
  · have hz := hinc.map_zero
    rw [hval hD.zero_mem] at hz
    rw [hz]
    exact value_eq_of_pair h.function h.zero
  · have hu := hinc.map_one
    rw [hval hD.one_mem] at hu
    rw [hu]
    exact value_eq_of_pair h.function h.one
  · intro x y hx hy
    have he := hinc.map_add hx hy
    rw [hval (hD.add_closed hx hy), hval hx, hval hy] at he
    rw [he]
    exact value_eq_of_pair h.function (h.add (hpair hx) (hpair hy))
  · intro x y hx hy
    have he := hinc.map_mul hx hy
    rw [hval (hD.mul_closed hx hy), hval hx, hval hy] at he
    rw [he]
    exact value_eq_of_pair h.function (h.mul (hpair hx) (hpair hy))
  · intro x hx
    have he := hinc.map_neg hx
    rw [hval (hD.neg_closed hx), hval hx] at he
    rw [he]
    exact value_eq_of_pair h.function (h.neg (hpair hx))
  · intro x hx
    have he := hinc.map_inv hx
    rw [hval (hD.inv_closed hx), hval hx] at he
    rw [he]
    exact value_eq_of_pair h.function (h.inv (hpair hx))

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The graph identifying the two images of the base field is a partial field embedding.
**Proof:** Reverse the first base embedding's graph and compose it with the second base embedding's graph.
**Formalization:** Both operations are on graphs in the set universe. -/
theorem baseComparison {K i j : V} (hi : IsFieldGraphEmbedding K F i)
    (hj : IsFieldGraphEmbedding K G j) :
    IsPartialFieldGraphEmbedding F G (compose j (inverse i)) :=
  hj.toIsPartialFieldGraphEmbedding.comp hi.toIsPartialFieldGraphEmbedding.reverse

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The base comparison graph pairs the two images of every base member.
**Proof:** The intermediate input in the composition is the base element itself.
**Formalization:** The graph is defined only on the first base image at this stage. -/
theorem baseComparison_pair {K i j x : V} (hi : IsFieldGraphEmbedding K F i)
    (hj : IsFieldGraphEmbedding K G j) (hx : x ∈ˢ FieldGraph.carrier K) :
    kpair (value i x) (value j x) ∈ˢ compose j (inverse i) :=
  kpair_mem_compose.mpr ⟨x, kpair_mem_inverse.mpr (hi.pair hx), hj.pair hx⟩

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The one-element extension property for partial graphs over the base yields an embedding over the base.
**Proof:** Start from the graph comparing the two base images and apply the maximal graph argument. Evaluate its base pairs to get the commuting equality.
**Formalization:** The embedding and its composition with the source base map are internal set graphs. -/
theorem exists_embedding_over_of_extend (hAC : AxiomOfChoice V) {K i j : V}
    (hi : IsFieldGraphEmbedding K F i) (hj : IsFieldGraphEmbedding K G j)
    (extend : ∀ e, IsPartialFieldGraphEmbedding F G e → compose j (inverse i) ⊆ˢ e →
      ∀ x, x ∈ˢ FieldGraph.carrier F → ¬ x ∈ˢ dom e →
        ∃ f, IsPartialFieldGraphEmbedding F G f ∧ e ⊆ˢ f ∧ x ∈ˢ dom f) :
    ∃ e : V, IsFieldGraphEmbedding F G e ∧ compose e i = j := by
  obtain ⟨e, he, hb⟩ := exists_total_of_extend hAC (baseComparison hi hj) extend
  refine ⟨e, he, (he.comp hi).ext hj ?_⟩
  intro x hx
  rw [he.value_comp hi hx]
  exact value_eq_of_pair he.function (hb _ (baseComparison_pair hi hj hx))

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** A total base-preserving embedding obtained by the maximal graph argument is an isomorphism if it covers every target point.
**Proof:** Apply the extension theorem and use the assumed root exhaustion to obtain exact range.
**Formalization:** The isomorphism witness is the same internal graph as the total embedding. -/
theorem exists_iso_over_of_extend_of_onto (hAC : AxiomOfChoice V) {K i j : V}
    (hi : IsFieldGraphEmbedding K F i) (hj : IsFieldGraphEmbedding K G j)
    (extend : ∀ e, IsPartialFieldGraphEmbedding F G e → compose j (inverse i) ⊆ˢ e →
      ∀ x, x ∈ˢ FieldGraph.carrier F → ¬ x ∈ˢ dom e →
        ∃ f, IsPartialFieldGraphEmbedding F G f ∧ e ⊆ˢ f ∧ x ∈ˢ dom f)
    (onto : ∀ e, IsFieldGraphEmbedding F G e → compose e i = j → ran e = FieldGraph.carrier G) :
    ∃ e : V, IsFieldGraphIsomorphismOver K F G i j e := by
  obtain ⟨e, he, hb⟩ := exists_embedding_over_of_extend hAC hi hj extend
  exact ⟨e, hi, hj, ⟨he, onto e he hb⟩, hb⟩

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The first base map has its range in the partial domain whenever the partial graph contains the base comparison.
**Proof:** Each base image on the source side is paired with the corresponding target image.
**Formalization:** Codomain restriction keeps the base graph itself unchanged. -/
theorem base_into_domain {K i j : V} (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (hi : IsFieldGraphEmbedding K F i) (hj : IsFieldGraphEmbedding K G j)
    (hg : IsPartialFieldGraphEmbedding F G g) (hb : compose j (inverse i) ⊆ˢ g) :
    IsFieldGraphEmbedding K (FieldGraph.restrictCarrier F (dom g)) i := by
  have hD := hg.domain_subcarrier.isFieldGraph_restrictCarrier hF
  apply hi.corestrict hK hD
  · simpa only [FieldGraph.restrictCarrier_carrier] using hg.domain_subcarrier.inclusion_restrictCarrier hF
  · intro a ha
    rw [FieldGraph.restrictCarrier_carrier]
    obtain ⟨x, hx⟩ := mem_ran.mp ha
    have hxK := (kpair_mem_prod.mp (hi.bound _ hx)).1
    exact mem_dom.mpr ⟨value j x, value_eq_of_pair hi.function hx ▸ hb _ (baseComparison_pair hi hj hxK)⟩

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The matching graph of two embeddings of a common field extends any graph whose pairs are witnessed in that field.
**Proof:** Compose the inverse of the first embedding with the second. The shared point of the common field is the intermediate witness for a matching pair.
**Formalization:** The same construction supplies a new domain member from the distinguished point of a root extension. -/
theorem extend_from_common {Q l r a : V}
    (hl : IsFieldGraphEmbedding Q F l) (hr : IsFieldGraphEmbedding Q G r)
    (ha : a ∈ˢ FieldGraph.carrier Q) (hg : IsFunction g)
    (hkeep : ∀ {x y}, kpair x y ∈ˢ g → ∃ z, z ∈ˢ FieldGraph.carrier Q ∧
      value l z = x ∧ value r z = y) :
    ∃ f, IsPartialFieldGraphEmbedding F G f ∧ g ⊆ˢ f ∧ value l a ∈ˢ dom f := by
  refine ⟨compose r (inverse l), baseComparison hl hr, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, y, rfl⟩ := hg.1 p hp
    obtain ⟨z, hz, hx, hy⟩ := hkeep hp
    exact hx ▸ hy ▸ baseComparison_pair hl hr hz
  · exact mem_dom.mpr ⟨value r a, baseComparison_pair hl hr ha⟩

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** An element algebraic over the base is algebraic over the domain field of any partial embedding that already contains the base.
**Proof:** Regard the base map as taking values in the restricted domain field. The inclusion leaves those values unchanged, so transport the annihilating coefficients along this factorization.
**Formalization:** The intermediate field has carrier equal to the internal domain of the partial graph. -/
theorem algebraic_over_domain {K i j x : V} (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (hi : IsFieldGraphEmbedding K F i) (hj : IsFieldGraphEmbedding K G j)
    (hg : IsPartialFieldGraphEmbedding F G g) (hb : compose j (inverse i) ⊆ˢ g)
    (hx : x ∈ˢ FieldGraph.carrier F) (ha : IsFieldGraphAlgebraicElement K F i x) :
    IsFieldGraphAlgebraicElement (FieldGraph.restrictCarrier F (dom g)) F (graph (dom g) id) x := by
  have hi' := base_into_domain hK hF hi hj hg hb
  have hinc := hg.domain_subcarrier.inclusion_restrictCarrier hF
  have he : compose (graph (dom g) id) i = i := by
    apply (hinc.comp hi').ext hi
    intro y hy
    rw [hinc.value_comp hi' hy]
    exact value_graph_on _ id (by simpa only [FieldGraph.restrictCarrier_carrier] using hi'.value_mem hy)
  exact IsFieldGraphAlgebraicElement.enlarge_base hK hF hi' hinc hx (he.symm ▸ ha)

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** If two lifts of an adjoined point agree with the base maps and the first lift sends the point into the original source field, its second image already lies in the original embedding's range.
**Proof:** The first lift is injective and identifies the point with the base image of its first value. Apply the second lift to that equality.
**Formalization:** Every map appears as an internal graph, and range membership is witnessed by a source pair. -/
theorem in_range_of_common_lifts {Q l r i e a x : V}
    (he : IsFieldGraphEmbedding F G e) (hi : IsFieldGraphEmbedding F Q i)
    (hl : IsFieldGraphEmbedding Q F l)
    (ha : a ∈ˢ FieldGraph.carrier Q) (hx : x ∈ˢ FieldGraph.carrier F)
    (hfirst : value l a = x) (hbaseL : value l (value i x) = x)
    (hbaseR : value r (value i x) = value e x) :
    value r a ∈ˢ ran e := by
  have heq : a = value i x :=
    hl.isInjectionFrom.value_injective ha (hi.value_mem hx) (hfirst.trans hbaseL.symm)
  rw [heq, hbaseR]
  exact mem_ran.mpr ⟨x, he.pair hx⟩

end IsPartialFieldGraphEmbedding

private def HasGraphMinimalPolynomial (V : Type u) [SetTheory V] : Prop :=
  ∀ {D E d x : V}, IsFieldGraph D → IsFieldGraph E → IsFieldGraphEmbedding D E d →
    x ∈ˢ FieldGraph.carrier E → IsFieldGraphAlgebraicElement D E d x →
    ∃ p, IsIrreduciblePolynomialCode D p ∧ polynomialGraphEvaluate E d x p = FieldGraph.zero E

private def HasGraphCommonRootLift (V : Type u) [SetTheory V] : Prop :=
  ∀ {D E G d g x y p : V}, IsFieldGraph D → IsFieldGraph E → IsFieldGraph G →
    IsFieldGraphEmbedding D E d → IsFieldGraphEmbedding D G g →
    x ∈ˢ FieldGraph.carrier E → y ∈ˢ FieldGraph.carrier G →
    IsIrreduciblePolynomialCode D p →
    polynomialGraphEvaluate E d x p = FieldGraph.zero E →
    polynomialGraphEvaluate G g y p = FieldGraph.zero G →
    ∃ Q c l r a, IsFieldGraphEmbedding D Q c ∧ IsFieldGraphEmbedding Q E l ∧
      IsFieldGraphEmbedding Q G r ∧ a ∈ˢ FieldGraph.carrier Q ∧ value l a = x ∧ value r a = y ∧
      ∀ z, z ∈ˢ FieldGraph.carrier D →
        value l (value c z) = value d z ∧ value r (value c z) = value g z

private theorem graphMinPoly : HasGraphMinimalPolynomial V := by
  intro D E d x hD hE hd hx hAlg
  obtain ⟨p, hp, hne, hpx⟩ := hAlg
  obtain ⟨q, hq, hqx, _⟩ := exists_polynomialGraph_minimalAnnihilator hD hE hd hx
    ⟨p, mem_polynomialGraphSet.mp hp, hne, hpx⟩
  exact ⟨q, hq, hqx⟩

private theorem graphRootLifts : HasGraphCommonRootLift V := by
  intro D E G d g x y p hD hE hG hd hg hx hy hp hpx hpy
  have hdata := FieldGraph.PolynomialAdjoinData.of_irreducible hD hp
  obtain ⟨hl, hbaseL, hrootL⟩ := FieldGraph.adjoinRootLift_atRoot hD hdata hE hd hx hpx
  obtain ⟨hr, hbaseR, hrootR⟩ := FieldGraph.adjoinRootLift_atRoot hD hdata hG hg hy hpy
  exact ⟨FieldGraph.adjoinRoot D p, FieldGraph.adjoinRootBase D p, _, _, FieldGraph.adjoinedRoot D p,
    FieldGraph.adjoinRootBase_isEmbedding hD hdata, hl, hr, FieldGraph.adjoinedRoot_mem hD,
    hrootL, hrootR, fun z hz => ⟨hbaseL z hz, hbaseR z hz⟩⟩

private theorem partial_extend_with_root_lifts
    {K F G i j e x : V} (hK : IsFieldGraph K) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (hi : IsFieldGraphEmbedding K F i) (hj : IsFieldGraphEmbedding K G j)
    (hFalg : IsFieldGraphAlgebraic K F i) (hGclosed : IsFieldGraphAlgebraicallyClosed G)
    (he : IsPartialFieldGraphEmbedding F G e) (hb : compose j (inverse i) ⊆ˢ e)
    (hx : x ∈ˢ FieldGraph.carrier F) :
    ∃ e', IsPartialFieldGraphEmbedding F G e' ∧ e ⊆ˢ e' ∧ x ∈ˢ dom e' := by
  have hD := he.domain_subcarrier.isFieldGraph_restrictCarrier hF
  have hincl := he.domain_subcarrier.inclusion_restrictCarrier hF
  have he' := he.total_on_domain hF
  obtain ⟨p, hp, hpx⟩ := graphMinPoly hD hF hincl hx
    (he.algebraic_over_domain hK hF hi hj hb hx (hFalg x hx))
  have hq : IsPolynomialCode (FieldGraph.carrier G) (FieldGraph.zero G) (polynomialGraphMap e p) :=
    polynomialGraphMap_code hD he' hp.1
  obtain ⟨y, hy, hpy⟩ := hGclosed (polynomialGraphMap e p) (mem_polynomialGraphSet.mpr hq)
    ((polynomialGraphMap_function he' hp.1).2.1.symm ▸ hp.2.1)
  rw [polynomialGraphEvaluate_mapCoefficients_identity hG he' hy hp.1] at hpy
  obtain ⟨Q, c, l, r, a, hc, hl, hr, ha, hax, _, hagree⟩ :=
    graphRootLifts hD hF hG hincl he' hx hy hp hpx hpy
  obtain ⟨g, hg, heg, ha'⟩ := IsPartialFieldGraphEmbedding.extend_from_common hl hr ha he.function (by
    intro s t hst
    have hsdom : s ∈ˢ dom e := mem_dom.mpr ⟨t, hst⟩
    have hsD : s ∈ˢ FieldGraph.carrier (FieldGraph.restrictCarrier F (dom e)) := by
      simpa only [FieldGraph.restrictCarrier_carrier] using hsdom
    refine ⟨value c s, hc.value_mem hsD, ?_, ?_⟩
    · exact (hagree _ hsD).1.trans (value_graph_on _ id hsdom)
    · exact (hagree _ hsD).2.trans (value_eq_of_pair he.function hst))
  exact ⟨g, hg, heg, hax ▸ ha'⟩

private theorem algebraicGraphEmbedding_surjective_of_root_lifts
    {F G e : V} (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) (hFclosed : IsFieldGraphAlgebraicallyClosed F)
    (hGalg : IsFieldGraphAlgebraic F G e) : ran e = FieldGraph.carrier G := by
  apply Subset.antisymm he.range_subset
  intro y hy
  obtain ⟨p, hp, hpy⟩ := graphMinPoly hF hG he hy (hGalg y hy)
  obtain ⟨x, hx, hpx⟩ := hFclosed p (mem_polynomialGraphSet.mpr hp.1) hp.2.1
  obtain ⟨Q, c, l, r, a, hc, hl, _, ha, hlx, hry, hbase⟩ :=
    graphRootLifts hF hF hG (fieldGraphIdentity_embedding hF) he hx hy hp hpx hpy
  have h := IsPartialFieldGraphEmbedding.in_range_of_common_lifts he hc hl ha hx hlx
    ((hbase x hx).1.trans (fieldGraphIdentity_value hx)) (hbase x hx).2
  exact hry ▸ h


/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** Any two algebraic closures of one internal field admit a field isomorphism commuting with their specified base embeddings.
**Proof:** Order partial graph embeddings over the base by inclusion and apply Zorn. At an uncovered input, a minimal polynomial over the domain subfield supplies an actual single-root extension, whose two evaluations enlarge the graph. A minimal polynomial over the full source and two root lifts show that the resulting embedding meets every target point.
**Formalization:** Field codes, coefficient graphs, the adjunction carrier, all embedding graphs, and the commuting equality are all internal sets. -/
theorem fieldGraphAlgebraicClosure_isomorphic_over (hAC : AxiomOfChoice V) {K F G i j : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (hi : IsFieldGraphAlgebraicClosure K F i) (hj : IsFieldGraphAlgebraicClosure K G j) :
    ∃ e, IsFieldGraphIsomorphismOver K F G i j e := by
  apply IsPartialFieldGraphEmbedding.exists_iso_over_of_extend_of_onto hAC hi.embedding hj.embedding
  · intro e he hb x hx _
    exact partial_extend_with_root_lifts hK hF hG hi.embedding hj.embedding
      hi.algebraic hj.closed he hb hx
  · intro e he hb
    apply algebraicGraphEmbedding_surjective_of_root_lifts hF hG he hi.closed
    intro x hx
    exact IsFieldGraphAlgebraicElement.enlarge_base hK hG hi.embedding he hx
      (hb.symm ▸ hj.algebraic x hx)



end Jech.Chapter05
