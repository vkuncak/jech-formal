import Jech.Chapter10.SigmaSaturatedIdeals
import Jech.Chapter10.CompleteFilterTransport

/-!
# Transporting a sigma-saturated ideal

## Smallness is tested by inverse image

For $f:S\to T$ and an ideal $I$ on $S$, put

$$f_*(I)=\{B\subseteq T:f^{-1}[B]\in I\}.$$

This is the ideal construction used in Lemma 10.5(ii) and again in
Lemma 10.9(ii). It is the same bounded inverse-image family used for
filters, now interpreted as smallness. It is a proper ideal because
the inverse image of the whole target is the whole source. Countable
completeness, and likewise $\kappa$-completeness for a cardinal
$\kappa$, transfer through the inverse-image union identity.

To retain the source's sigma-saturation condition we must check
singletons and disjoint positive families. Singletons are small
exactly when all point fibres belong to $I$. For a disjoint family
of positive target subsets, the inverse images form a disjoint
positive family in $S$, hence an at most countable family.

There is one cardinality detail: different positive disjoint target
sets must have different inverse images, even if $f$ is not onto.
If two inverse images were equal, disjointness would make that
common inverse image empty. Both target sets would then be small,
contrary to positivity. Thus the inverse-image map is injective on
this family, and the original family is at most countable too.

<details class="proof" markdown="1">
<summary>Proof of ideal transport and sigma-saturation</summary>

Inverse images preserve empty sets, binary unions and inclusion;
these identities give the ideal laws. For a countable family of
new small sets, its family of inverse images is at most countable
and contained in $I$. Its union belongs to $I$, and that union is
the inverse image of the original union. For a family smaller than
an internal cardinal, the established small-image bound replaces
the countability argument.

For sigma-saturation, transport the stated small-fibre hypothesis
at each singleton. Pull a disjoint positive family back and apply
the old countability bound. The actual graph sending each target
member to its inverse image is injective by the empty-common-fibre
argument. Compose this injection with a counting injection for the
inverse-image family. No representatives of fibres and no additional
Choice are used.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, induced ideal in Lemmas 10.5(ii) and 10.9(ii), pp.129–130.
**Definition:** The ideal pushforward is the target-subset family whose inverse images belong to the old ideal.
**Rationale:** This transports smallness to the label carrier.
**Formalization:** Reuses the existing bounded inverse-image family from filter transport, with a local ideal-facing name. -/
noncomputable def pushforwardIdeal (f I T : V) : V := pushforwardFilter f I T

/-- **Source:** Jech, Chapter 10, exact induced-ideal membership, pp.129–130.
**Statement:** A target subset is small in the pushforward exactly when its inverse image is in the original ideal.
**Proof:** Expand the existing bounded family membership criterion.
**Formalization:** Retains target inclusion as part of membership even without ideal assumptions. -/
theorem mem_pushforwardIdeal {f I T B : V} :
    B ∈ˢ pushforwardIdeal f I T ↔ B ⊆ˢ T ∧ inverseImage f B ∈ˢ I := mem_pushforwardFilter

/-- **Source:** Jech, Chapter 10, ideal laws for the induced ideal, pp.129–130.
**Statement:** A function pushes a proper ideal to a proper ideal on its target.
**Proof:** Inverse images preserve the empty set, whole carrier, binary unions and inclusions.
**Formalization:** No surjectivity assumption is needed. -/
theorem pushforwardIdeal_isIdeal {I S T f : V} (hI : IsIdealOn I S)
    (hf : IsFunctionFrom f S T) : IsIdealOn (pushforwardIdeal f I T) T := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · have he : inverseImage f empty = (empty : V) :=
      eq_empty (fun x hx => not_mem_empty (value f x) ((preimage_mem_iff hf).mp hx).2)
    exact mem_pushforwardIdeal.mpr ⟨empty_subset T, he.symm ▸ hI.empty_mem⟩
  · intro h
    exact hI.whole_not_mem ((preimage_whole hf) ▸ (mem_pushforwardIdeal.mp h).2)
  · intro A B hA hB
    have ha := mem_pushforwardIdeal.mp hA
    have hb := mem_pushforwardIdeal.mp hB
    exact mem_pushforwardIdeal.mpr
      ⟨fun x hx => (mem_binUnion.mp hx).elim (ha.1 x) (hb.1 x),
        (preimage_binUnion hf A B).symm ▸ hI.union_mem ha.2 hb.2⟩
  · intro A B hA hBA
    have ha := mem_pushforwardIdeal.mp hA
    refine mem_pushforwardIdeal.mpr ⟨Subset.trans hBA ha.1, hI.downwards ha.2 ?_⟩
    intro x hx
    have hp := (preimage_mem_iff hf).mp hx
    exact (preimage_mem_iff hf).mpr ⟨hp.1, hBA _ hp.2⟩

/-- **Source:** Jech, Chapter 10, countable completeness of the induced ideal, pp.129–130.
**Statement:** Pushforward preserves countable completeness of a proper ideal.
**Proof:** Pull back the countable family, take its union in the old ideal and use the exact union identity.
**Formalization:** The image of an at most countable family is at most countable without additional Choice. -/
theorem pushforwardIdeal_countablyComplete {I S T f : V} (hI : IsCountablyCompleteIdealOn I S)
    (hf : IsFunctionFrom f S T) : IsCountablyCompleteIdealOn (pushforwardIdeal f I T) T := by
  refine ⟨pushforwardIdeal_isIdeal hI.toIsIdealOn hf, ?_⟩
  intro H hH hc
  refine mem_pushforwardIdeal.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact (mem_pushforwardIdeal.mp (hH A hA)).1 x hxA
  · rw [preimage_sUnion hf H]
    apply hI.countable_union_mem _ (atMostCountable_image hc (inverseImage f))
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    exact (mem_pushforwardIdeal.mp (hH B hB)).2

/-- **Source:** Jech, Chapter 10, kappa-complete induced ideals in Corollary 10.10, p.131.
**Statement:** For a cardinal kappa, pushforward preserves kappa-completeness of a proper ideal.
**Proof:** A family smaller than kappa has a smaller inverse-image family, and inverse image commutes with its union.
**Formalization:** No regularity, surjectivity or additional Choice is assumed. -/
theorem pushforwardIdeal_kappaComplete {I S T f k : V} (hk : IsCardinal k)
    (hI : IsKappaCompleteIdealOn I S k) (hf : IsFunctionFrom f S T) :
    IsKappaCompleteIdealOn (pushforwardIdeal f I T) T k := by
  refine ⟨pushforwardIdeal_isIdeal hI.toIsIdealOn hf, ?_⟩
  intro H hH hs
  refine mem_pushforwardIdeal.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact (mem_pushforwardIdeal.mp (hH A hA)).1 x hxA
  · rw [preimage_sUnion hf H]
    apply hI.small_union_mem _ (cardinalSmall_image hk hs (inverseImage f))
    intro A hA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    exact (mem_pushforwardIdeal.mp (hH B hB)).2

/-- **Source:** Jech, Chapter 10, sigma-saturation of the induced ideal, pp.129–130.
**Statement:** A sigma-saturated set ideal pushes forward to a sigma-saturated set ideal when every point fibre is small.
**Proof:** Transfer completeness and singletons; inverse images inject a disjoint positive target family into a disjoint positive source family, which is countable.
**Formalization:** Constructs the internal injection proving the countability transfer and retains literal disjointness throughout.
**Axiom note:** No additional Choice or surjectivity is needed. -/
theorem pushforwardIdeal_sigmaSaturated {I S T f : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hf : IsFunctionFrom f S T) (hfib : ∀ y, y ∈ˢ T → inverseImage f (sing y) ∈ˢ I) :
    IsSigmaSaturatedSetIdealOn (pushforwardIdeal f I T) T := by
  refine { (pushforwardIdeal_countablyComplete hI.toIsCountablyCompleteIdealOn hf) with
    singleton_mem := ?_, disjoint_countable := ?_ }
  · intro y hy
    exact mem_pushforwardIdeal.mpr ⟨fun _ hx => (mem_sing.mp hx).symm ▸ hy, hfib y hy⟩
  · intro W hW hp hd
    let H := image (inverseImage f) W
    have hHP : ∀ P, P ∈ˢ H → ¬ P ∈ˢ I := by
      intro P hP
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hP
      exact fun hAI => hp A hA (mem_pushforwardIdeal.mpr ⟨mem_power.mp (hW A hA), hAI⟩)
    have hHD : ∀ P, P ∈ˢ H → ∀ Q, Q ∈ˢ H → P ≠ Q → DisjointSets P Q := by
      intro P hP Q hQ hne
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hP
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hQ
      have hab : A ≠ B := fun he => hne (congrArg (inverseImage f) he)
      intro x hx hy
      exact hd A hA B hB hab _ ((preimage_mem_iff hf).mp hx).2 ((preimage_mem_iff hf).mp hy).2
    have hc : AtMostCountable H := hI.disjoint_countable H (by
      intro P hP
      obtain ⟨A, _hA, rfl⟩ := mem_image.mp hP
      exact mem_power.mpr (preimage_subset hf A)) hHP hHD
    have hinj : ∀ A B, A ∈ˢ W → B ∈ˢ W → inverseImage f A = inverseImage f B → A = B := by
      intro A B hA hB he
      apply Classical.byContradiction
      intro hne
      have hz : inverseImage f A = empty := by
        apply eq_empty
        intro x hx
        exact hd A hA B hB hne _ ((preimage_mem_iff hf).mp hx).2
          ((preimage_mem_iff hf).mp (he ▸ hx)).2
      exact hp A hA (mem_pushforwardIdeal.mpr
        ⟨mem_power.mp (hW A hA), hz.symm ▸ hI.empty_mem⟩)
    have hle : CardinalLE W H := ⟨graph W (inverseImage f), graph_isInjectionFrom
      (fun A hA => mem_image.mpr ⟨A, hA, rfl⟩) hinj⟩
    exact atMostCountable_iff_cardinalLE_omega.mpr (hle.trans hc.cardinalLE)

end Jech.Chapter10
