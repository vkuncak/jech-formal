import Jech.Chapter05.FieldExtensionReservoir
import Jech.Chapter05.FieldGraphTransport
import Jech.Chapter05.FieldGraphExtensionPoset

/-!
# Relabeling an extension in a fixed set

Suppose the current carrier already lies in a reservoir and the larger
carrier injects into the prescribed size bound. Label each point in the
image of the old field by its original name, using the inverse of the
old embedding graph. Tag all other points with a single fresh tag.
The resulting labeling is a graph in a fixed Cartesian product.

Transporting the larger field along this labeling onto its image
keeps the original field's points fixed and puts the new field in the
same reservoir.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def reservoirLabel (i g tag x : V) : V := by
  classical
  exact if x ∈ˢ ran i then value (inverse i) x else kpair (value g x) tag

private theorem reservoirLabel_old {i g tag x : V} (hx : x ∈ˢ ran i) :
    reservoirLabel i g tag x = value (inverse i) x := by
  rw [reservoirLabel, ite_eq_left hx]

private theorem reservoirLabel_new {i g tag x : V} (hx : ¬ x ∈ˢ ran i) :
    reservoirLabel i g tag x = kpair (value g x) tag := by
  rw [reservoirLabel, ite_eq_right hx]

private theorem inverse_graph_value_mem {A E i x : V} (hi : IsInjectionFrom i A E)
    (hx : x ∈ˢ ran i) : value (inverse i) x ∈ˢ A := by
  obtain ⟨a, ha⟩ := mem_ran.mp hx
  rw [value_inverse_of_pair hi.2 ha]
  exact hi.1.2.1 ▸ mem_dom.mpr ⟨x, ha⟩

private theorem recover_graph_value {A E i x : V} (hi : IsInjectionFrom i A E)
    (hx : x ∈ˢ ran i) : value i (value (inverse i) x) = x := by
  obtain ⟨a, ha⟩ := mem_ran.mp hx
  rw [value_inverse_of_pair hi.2 ha]
  exact value_eq_of_pair hi.1.1 ha

private theorem reservoirLabel_mem {K A B E i g tag x : V}
    (hA : A ⊆ˢ extensionReservoir K B) (hi : IsInjectionFrom i A E)
    (hg : IsInjectionFrom g E B) (htag : tag ∈ˢ power B) (hx : x ∈ˢ E) :
    reservoirLabel i g tag x ∈ˢ extensionReservoir K B := by
  by_cases ho : x ∈ˢ ran i
  · rw [reservoirLabel_old ho]
    exact hA _ (inverse_graph_value_mem hi ho)
  · rw [reservoirLabel_new ho]
    exact mem_binUnion.mpr (Or.inr (kpair_mem_prod.mpr ⟨function_value_mem hg.1 hx, htag⟩))

private theorem old_and_new_labels_ne {A E i g tag x y : V}
    (hi : IsInjectionFrom i A E) (hnew : ∀ a, a ∈ˢ A → pairSecond a ≠ tag)
    (hx : x ∈ˢ ran i) (hy : ¬ y ∈ˢ ran i) :
    reservoirLabel i g tag x ≠ reservoirLabel i g tag y := by
  rw [reservoirLabel_old hx, reservoirLabel_new hy]
  intro he
  apply hnew _ (inverse_graph_value_mem hi hx)
  rw [he, pairSecond_kpair]

private theorem reservoirLabel_injective {A B E i g tag x y : V}
    (hi : IsInjectionFrom i A E) (hg : IsInjectionFrom g E B)
    (hnew : ∀ a, a ∈ˢ A → pairSecond a ≠ tag)
    (hx : x ∈ˢ E) (hy : y ∈ˢ E)
    (he : reservoirLabel i g tag x = reservoirLabel i g tag y) : x = y := by
  by_cases hxo : x ∈ˢ ran i <;> by_cases hyo : y ∈ˢ ran i
  · rw [reservoirLabel_old hxo, reservoirLabel_old hyo] at he
    exact (recover_graph_value hi hxo).symm.trans ((congrArg (value i) he).trans (recover_graph_value hi hyo))
  · exact (old_and_new_labels_ne hi hnew hxo hyo he).elim
  · exact (old_and_new_labels_ne hi hnew hyo hxo he.symm).elim
  · rw [reservoirLabel_new hxo, reservoirLabel_new hyo] at he
    exact hg.value_injective hx hy (kpair_inj he).1

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** An extension carrier with the given size bound injects into the
fixed reservoir by a map preserving the names of the original points.
**Proof:** Old names are recovered by the inverse of the supplied injection.
New labels are pairs with a fresh tag. The tag separates the two parts of the labeling.
**Formalization:** Both input maps and the resulting injection are actual graphs.
The output graph is a Separation subset of the product of its carriers. -/
theorem exists_fieldGraph_reservoir_labeling (hAC : AxiomOfChoice V) {K A B E i g : V}
    (hA : A ⊆ˢ extensionReservoir K B) (hAB : CardinalLE A B)
    (hi : IsInjectionFrom i A E) (hg : IsInjectionFrom g E B) :
    ∃ l, IsInjectionFrom l E (extensionReservoir K B) ∧
      ∀ x, x ∈ˢ A → value l (value i x) = x := by
  obtain ⟨tag, htag, hnew⟩ := exists_unused_field_tag hAC hAB
  let l := boundedGraph E (extensionReservoir K B) (reservoirLabel i g tag)
  have hm (x : V) (hx : x ∈ˢ E) : reservoirLabel i g tag x ∈ˢ extensionReservoir K B :=
    reservoirLabel_mem hA hi hg htag hx
  refine ⟨l, ⟨boundedGraph_isFunctionFrom hm, ?_⟩, ?_⟩
  · intro x y z hx hy
    obtain ⟨hxE, _, hxz⟩ := kpair_mem_boundedGraph.mp hx
    obtain ⟨hyE, _, hyz⟩ := kpair_mem_boundedGraph.mp hy
    exact reservoirLabel_injective hi hg hnew hxE hyE (hxz.symm.trans hyz)
  · intro x hx
    have hv := function_value_mem hi.1 hx
    have hdom : x ∈ˢ dom i := hi.1.2.1.symm ▸ hx
    rw [value_boundedGraph hv (hm _ hv),
      reservoirLabel_old (value_mem_ran hi.1.1 hdom),
      value_inverse_of_pair hi.2 (pair_value_mem hi.1.1 hdom)]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A small field extension can be copied into the fixed reservoir
so that its map on old points is the pointwise identity.
**Proof:** Build an injective labeling, regard it as a bijection onto its range, and
transport the field graphs along this bijection.
**Formalization:** The output includes the new field code, its actual
isomorphism graph from the given extension, and the equations on base points. -/
theorem exists_fieldGraph_transport_into_reservoir (hAC : AxiomOfChoice V) {K B F G j g : V}
    (hG : IsFieldGraph G) (hj : IsFieldGraphEmbedding F G j)
    (hF : FieldGraph.carrier F ⊆ˢ extensionReservoir K B)
    (hFB : CardinalLE (FieldGraph.carrier F) B)
    (hg : IsInjectionFrom g (FieldGraph.carrier G) B) :
    ∃ H l, IsFieldGraph H ∧ FieldGraph.carrier H ⊆ˢ extensionReservoir K B ∧
      IsFieldGraphIsomorphism G H l ∧
      ∀ x, x ∈ˢ FieldGraph.carrier F → value l (value j x) = x := by
  obtain ⟨l, hl, hfix⟩ := exists_fieldGraph_reservoir_labeling hAC hF hFB hj.isInjectionFrom hg
  have hBij : IsBijectionFrom l (FieldGraph.carrier G) (ran l) :=
    ⟨⟨hl.1.1, hl.1.2.1, fun _ h => h⟩, hl.2, rfl⟩
  refine ⟨FieldGraph.transport G (ran l) l, l, FieldGraph.transport_isFieldGraph hG hBij, ?_,
    FieldGraph.transport_isomorphism hG hBij, hfix⟩
  rw [FieldGraph.transport_carrier]
  exact hl.1.2.2

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** An embedding that keeps the old names gives an inclusion of field codes.
**Proof:** The embedding sends each old point to itself. Its preservation equations
therefore agree with the original field operations on every old argument.
**Formalization:** The inclusion compares each of the actual operation graphs. -/
theorem IsFieldGraphInclusion.of_embedding_fix {F G f : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (hf : IsFieldGraphEmbedding F G f)
    (hfix : ∀ x, x ∈ˢ FieldGraph.carrier F → value f x = x) :
    IsFieldGraphInclusion F G := by
  have hsub (x : V) (hx : x ∈ˢ FieldGraph.carrier F) : x ∈ˢ FieldGraph.carrier G :=
    hfix x hx ▸ hf.value_mem hx
  refine IsFieldGraphInclusion.of_values hF hG hsub ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hfix _ hF.zero_mem).symm.trans hf.map_zero
  · exact (hfix _ hF.one_mem).symm.trans hf.map_one
  · intro x y hx hy
    have h := hf.map_add hx hy
    rwa [hfix _ (hF.add_closed hx hy), hfix x hx, hfix y hy] at h
  · intro x y hx hy
    have h := hf.map_mul hx hy
    rwa [hfix _ (hF.mul_closed hx hy), hfix x hx, hfix y hy] at h
  · intro x hx
    have h := hf.map_neg hx
    rwa [hfix _ (hF.neg_closed hx), hfix x hx] at h
  · intro x hx
    have h := hf.map_inv hx
    rwa [hfix _ (hF.inv_closed hx), hfix x hx] at h

end Jech.Chapter05
