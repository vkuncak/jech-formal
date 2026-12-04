import Jech.Chapter05.Cardinality
import Jech.Chapter02.GeometricOrders

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u v
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** The reservoir consists of the base carrier and pairs of an
element of the size bound with a tag in its power set.
**Rationale:** A fresh tag permits a small extension to be relabeled without
moving any point of the field it extends.
**Formalization:** Union, product, and power set are the internal constructions. -/
noncomputable def extensionReservoir (K B : V) : V := binUnion K (prod B (power B))

/-- **Source:** Jech, Chapter 5, bounding the field extensions used with Zorn, p. 50.
**Statement:** A carrier of size at most $B$ omits a power-set tag in its second coordinates.
**Proof:** Its projected image has size at most $B$, so Cantor rules out covering the power set.
**Formalization:** The projection is total even away from ordered pairs. -/
theorem exists_unused_field_tag (hAC : AxiomOfChoice V) {A B : V} (hAB : CardinalLE A B) :
    ∃ t, t ∈ˢ power B ∧ ∀ a, a ∈ˢ A → pairSecond a ≠ t := by
  classical
  have h : ¬ power B ⊆ˢ image pairSecond A := by
    intro hsub
    have hle : CardinalLE (image pairSecond A) A :=
      (cardinality_le_iff hAC).mp (cardinality_image_le hAC A pairSecond)
    exact (cantor B).2 (cantor_bernstein (cantor B).1
      ((cardinalLE_of_subset hsub).trans (hle.trans hAB)))
  apply Classical.byContradiction
  intro hn
  apply h
  intro t ht
  apply Classical.byContradiction
  intro hm
  exact hn ⟨t, ht, fun a ha he => hm (mem_image.mpr ⟨a, ha, he.symm⟩)⟩

/-- **Source:** Jech, Chapter 5, bounded algebraic extensions, p. 50.
**Statement:** An injection between the types of members of two sets supplies
an internal cardinal comparison.
**Proof:** Extend the assignment by the empty set away from the domain
and form its restricted graph.
**Formalization:** The graph is an actual set obtained by Replacement. -/
theorem cardinalLE_of_pointInjection {A B : V} (f : {x : V // x ∈ˢ A} → {x : V // x ∈ˢ B})
    (hf : ∀ ⦃x y⦄, f x = f y → x = y) : CardinalLE A B := by
  classical
  let F (x : V) : V := if h : x ∈ˢ A then (f ⟨x,h⟩).val else empty
  refine ⟨graph A F, graph_isInjectionFrom (fun x hx => ?_) (fun x y hx hy he => ?_)⟩
  · simpa [F, hx] using (f ⟨x,hx⟩).property
  · have hxy : (f ⟨x,hx⟩).val = (f ⟨y,hy⟩).val := by simpa [F, hx, hy] using he
    exact congrArg Subtype.val (hf (Subtype.ext hxy))

/-- **Source:** Jech, Chapter 5, the algebraic-closure application of Zorn, p. 50.
**Statement:** An extension whose points inject into $B$ can be placed in the
reservoir with the names of all points of its old carrier unchanged.
**Proof:** Keep old points in place and use an unused tag for all new points.
**Formalization:** The extension map and the new labeling are injective.
The two cases have disjoint images by the choice of tag. -/
theorem exists_extensionLabeling (hAC : AxiomOfChoice V) {K A B : V} {E : Type v}
    (hA : A ⊆ˢ extensionReservoir K B) (hAB : CardinalLE A B)
    (f : {x : V // x ∈ˢ A} → E) (hf : ∀ ⦃x y⦄, f x = f y → x = y)
    (g : E → {x : V // x ∈ˢ B}) (hg : ∀ ⦃x y⦄, g x = g y → x = y) :
    ∃ l : E → {x : V // x ∈ˢ extensionReservoir K B},
      (∀ ⦃x y⦄, l x = l y → x = y) ∧ ∀ x, (l (f x)).val = x.val := by
  classical
  obtain ⟨tag,ht,hn⟩ := exists_unused_field_tag hAC hAB
  let Old (e : E) : Prop := ∃ a, f a = e
  let label (e : E) : {x : V // x ∈ˢ extensionReservoir K B} :=
    if h : Old e then ⟨(Classical.choose h).val, hA _ (Classical.choose h).property⟩
    else ⟨kpair (g e).val tag, mem_binUnion.mpr (Or.inr (kpair_mem_prod.mpr ⟨(g e).property,ht⟩))⟩
  have oldLabel (e : E) (he : Old e) : (label e).val = (Classical.choose he).val := by
    simp [label, he]
  have newLabel (e : E) (he : ¬ Old e) : (label e).val = kpair (g e).val tag := by
    simp [label, he]
  have distinct (x y : E) (hx : Old x) (hy : ¬ Old y) :
      (label x).val ≠ (label y).val := by
    intro h
    rw [oldLabel x hx, newLabel y hy] at h
    apply hn _ (Classical.choose hx).property
    rw [h, pairSecond_kpair]
  refine ⟨label, ?_, ?_⟩
  · intro x y he
    have he' := congrArg Subtype.val he
    by_cases hx : Old x <;> by_cases hy : Old y
    · rw [oldLabel x hx, oldLabel y hy] at he'
      exact (Classical.choose_spec hx).symm.trans
        ((congrArg f (Subtype.ext he')).trans (Classical.choose_spec hy))
    · exact (distinct x y hx hy he').elim
    · exact (distinct y x hy hx he'.symm).elim
    · rw [newLabel x hx, newLabel y hy] at he'
      exact hg (Subtype.ext (kpair_inj he').1)
  · intro a
    have h : Old (f a) := ⟨a,rfl⟩
    exact (oldLabel _ h).trans (congrArg Subtype.val (hf (Classical.choose_spec h)))

end Jech.Chapter05
