import Jech.Chapter10.FiniteNonnegativeSums

/-!
# Relabelling finite sums and discarding zero terms

Two elementary facts make the arbitrary-sum construction useful
for measures. First, an injective relabelling of a finite family
preserves its sum when corresponding values agree. Injectivity is
essential: it prevents two indices from being merged into one.
Second, deleting indices at which the value is zero preserves the
sum. Neither operation chooses a new ordering of the family.

<details class="proof" markdown="1">
<summary>Proof of the two finite-sum transport laws</summary>

Induct by adjoining a fresh index. Injectivity makes the image of the
new index fresh in the image of the earlier set. Both sums therefore
increase by the same amount, by the equality of corresponding values.

For deletion, if the new index is retained, both sums add its value.
Otherwise the intersection stays the same and the original sum adds
zero. The two facts follow for every finite set from the empty case
and these adjoining steps.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, relabelling finite subsums in (10.10) and Lemma 10.6, p.129.
**Statement:** An internal injection preserves a finite subsum when corresponding values agree.
**Proof:** Adjoin fresh indices by finite induction. Injectivity makes the image of every new index fresh, and the same term is added on both sides.
**Formalization:** The image is read from the injection's ordered pairs. -/
theorem ennFiniteSum_injective_directImage {f g p E I J : V} (hp : IsInjectionFrom p I J)
    (hE : FiniteSet E) (hEI : E ⊆ˢ I)
    (hvalues : ∀ x, x ∈ˢ E → value g (value p x) = value f x) :
    ennFiniteSum g (directImage p E) = ennFiniteSum f E := by
  refine finiteIndexSet_induction
    (fun E => E ⊆ˢ I → (∀ x, x ∈ˢ E → value g (value p x) = value f x) →
      ennFiniteSum g (directImage p E) = ennFiniteSum f E) ?_ ?_ hE hEI hvalues
  · intro _ _
    have h : directImage p empty = empty := eq_empty (fun _ hx => by
      obtain ⟨x, hx, _⟩ := mem_directImage.mp hx
      exact not_mem_empty x hx)
    rw [h, ennFiniteSum_ordinal_empty, ennFiniteSum_ordinal_empty]
  · intro E a hE ha ih hEI hv
    have hsub : E ⊆ˢ binUnion E (sing a) := fun x hx => mem_binUnion.mpr (Or.inl hx)
    have ha' : a ∈ˢ binUnion E (sing a) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have haI : a ∈ˢ I := hEI _ ha'
    have hnew : ¬ value p a ∈ˢ directImage p E := by
      intro h
      obtain ⟨x, hx, h⟩ := mem_directImage.mp h
      have he := hp.value_injective (hEI _ (hsub _ hx)) haI (value_eq_of_pair hp.1.1 h)
      exact ha (he ▸ hx)
    have hu : directImage p (binUnion E (sing a)) =
        binUnion (directImage p E) (sing (value p a)) := by
      apply ext
      intro y
      rw [mem_binUnion, mem_sing]
      constructor
      · intro h
        obtain ⟨x, hx, hxy⟩ := mem_directImage.mp h
        rcases mem_binUnion.mp hx with hx | hx
        · exact Or.inl (mem_directImage.mpr ⟨x, hx, hxy⟩)
        · obtain rfl := mem_sing.mp hx
          exact Or.inr (value_eq_of_pair hp.1.1 hxy).symm
      · rintro (h | rfl)
        · obtain ⟨x, hx, hxy⟩ := mem_directImage.mp h
          exact mem_directImage.mpr ⟨x, hsub x hx, hxy⟩
        · exact mem_directImage.mpr ⟨a, ha', pair_value_mem hp.1.1 (hp.1.2.1.symm ▸ haI)⟩
    rw [hu, ennFiniteSum_ordinal_adjoin (finiteSet_directImage hp.1.1 hE) hnew,
      ennFiniteSum_ordinal_adjoin hE ha, hv a ha',
      ih (fun x hx => hEI x (hsub x hx)) (fun x hx => hv x (hsub x hx))]

/-- **Source:** Jech, Chapter 10, relabelling finite subsums in (10.10) and Lemma 10.6, p.129.
**Statement:** An injective relabelling of a finite index set preserves its sum when corresponding values agree.
**Proof:** Construct the graph of the assignment on the index set and apply the direct-image law.
**Formalization:** This relates the external assignment formulation to the internal graph formulation. -/
theorem ennFiniteSum_injective_image {f g E : V} (F : V → V) (hE : FiniteSet E)
    (hinj : ∀ x, x ∈ˢ E → ∀ y, y ∈ˢ E → F x = F y → x = y)
    (hvalues : ∀ x, x ∈ˢ E → value g (F x) = value f x) :
    ennFiniteSum g (image F E) = ennFiniteSum f E := by
  let p := graph E F
  have hp : IsInjectionFrom p E (image F E) :=
    graph_isInjectionFrom (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩)
      (fun x y hx hy h => hinj x hx y hy h)
  have he : directImage p E = image F E := by
    apply ext
    intro y
    constructor
    · intro h
      obtain ⟨x, hx, hp⟩ := mem_directImage.mp h
      exact mem_image.mpr ⟨x, hx, (kpair_mem_graph.mp hp).2⟩
    · intro h
      obtain ⟨x, hx, hxy⟩ := mem_image.mp h
      exact mem_directImage.mpr ⟨x, hx, kpair_mem_graph.mpr ⟨hx, hxy⟩⟩
  rw [← he]
  apply ennFiniteSum_injective_directImage hp hE (Subset.refl _)
  intro x hx
  rw [show value p x = F x from value_graph_on E F hx]
  exact hvalues x hx

/-- **Source:** Jech, Chapter 10, deletion of zero terms in (10.10) and Lemma 10.6, p.129.
**Statement:** Intersecting a finite index set with a set containing all its nonzero terms preserves the finite sum.
**Proof:** Induct by adjoining a fresh index. If the new index is discarded by the intersection, adding its zero value leaves the original sum unchanged.
**Formalization:** Both sums use the original value graph and the internal intersection. -/
theorem ennFiniteSum_ordinal_inter_of_zero {f E J : V} (hE : FiniteSet E)
    (hv : ∀ x, x ∈ˢ E → value f x ∈ˢ (ennOrdinalSet : V))
    (hz : ∀ x, x ∈ˢ E → ¬ x ∈ˢ J → value f x = realOrdinalZero) :
    ennFiniteSum f E = ennFiniteSum f (inter E J) := by
  refine finiteIndexSet_induction
    (fun E => (∀ x, x ∈ˢ E → value f x ∈ˢ (ennOrdinalSet : V)) →
      (∀ x, x ∈ˢ E → ¬ x ∈ˢ J → value f x = realOrdinalZero) →
      ennFiniteSum f E = ennFiniteSum f (inter E J)) ?_ ?_ hE hv hz
  · intro _ _
    rw [eq_empty (fun x hx => not_mem_empty x (mem_inter.mp hx).1)]
  · intro E a hE ha ih hv hz
    have hsub : E ⊆ˢ binUnion E (sing a) := fun x hx => mem_binUnion.mpr (Or.inl hx)
    have ha' : a ∈ˢ binUnion E (sing a) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have hvE : ∀ x, x ∈ˢ E → value f x ∈ˢ (ennOrdinalSet : V) := fun x hx => hv x (hsub x hx)
    have he := ih hvE (fun x hx => hz x (hsub x hx))
    rw [ennFiniteSum_ordinal_adjoin hE ha]
    by_cases haJ : a ∈ˢ J
    · have hu : inter (binUnion E (sing a)) J = binUnion (inter E J) (sing a) := by
        apply ext
        intro x
        simp only [mem_inter, mem_binUnion, mem_sing]
        exact ⟨fun ⟨h, hj⟩ => h.elim (fun hx => Or.inl ⟨hx, hj⟩) Or.inr,
          fun h => h.elim (fun ⟨hx, hj⟩ => ⟨Or.inl hx, hj⟩) (fun e => ⟨Or.inr e, e.symm ▸ haJ⟩)⟩
      have hi : FiniteSet (inter E J) := finiteSet_subset hE (fun _ h => (mem_inter.mp h).1)
      rw [hu, ennFiniteSum_ordinal_adjoin hi (fun h => ha (mem_inter.mp h).1), he]
    · have hu : inter (binUnion E (sing a)) J = inter E J := by
        apply ext
        intro x
        simp only [mem_inter, mem_binUnion, mem_sing]
        exact ⟨fun ⟨h, hj⟩ => ⟨h.elim id (fun e => (haJ (e ▸ hj)).elim), hj⟩,
          fun ⟨hx, hj⟩ => ⟨Or.inl hx, hj⟩⟩
      rw [hu, hz a ha' haJ, ennOrdinalZero_add (ennFiniteSum_ordinal_mem hE hvE), he]


/-- **Source:** Jech, Chapter 10, deletion of zero terms in (10.10) and Lemma 10.6, p.129.
**Statement:** The finite sum is unchanged by deletion of zero terms in the original scalar presentation.
**Proof:** Compare the scalar carriers and zero cuts, then apply ordinal zero-deletion.
**Formalization:** The same actual graph and index set are used in the comparison. -/
theorem ennFiniteSum_inter_of_zero {f E J : V} (hE : FiniteSet E)
    (hv : ∀ x, x ∈ˢ E → value f x ∈ˢ (ennrealSet : V))
    (hz : ∀ x, x ∈ˢ E → ¬ x ∈ˢ J → value f x = realZero) :
    ennFiniteSum f E = ennFiniteSum f (inter E J) := by
  rw [← ennOrdinalSet_eq] at hv
  rw [← realOrdinalZero_eq] at hz
  exact ennFiniteSum_ordinal_inter_of_zero hE hv hz

end Jech.Chapter10
