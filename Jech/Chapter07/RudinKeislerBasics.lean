import Jech.Chapter07.FilterMaps
import Jech.Chapter07.FreeUltrafilters

/-!
# Comparing ultrafilters by maps

## The Rudin–Keisler relation

For ultrafilters $D,E$ on $\omega$, write $D\le E$ when there is a
function $f:\omega\to\omega$ with $D=f_*(E)$. The image ultrafilter
regards $A$ as large precisely when $f^{-1}(A)$ was large. This is the
**Rudin–Keisler relation**. The identity and composition of actual
function graphs make it a preorder.

The equivalence $D\equiv E$ in the exercises has a stronger-looking
definition: a permutation of $\omega$ carries $D$ to $E$. Permutations
can be inverted and composed, so this is an equivalence relation.
Exercise 7.11 will show that mutual Rudin–Keisler reduction already
implies this permutation equivalence. The resulting partial order is
therefore an order on these equivalence classes.

A nonprincipal ultrafilter is **minimal** when every nonprincipal
ultrafilter below it is permutation-equivalent to it. Principal images
are excluded from this comparison, since a constant function always
produces one.

<details class="proof" markdown="1">
<summary>Pushforward identities and agreement on a large set</summary>

Inverse image under a composite is successive inverse image. This gives
the corresponding composition equation for pushforwards. The identity
graph fixes every carrier subset and hence every filter.

A second useful observation concerns two functions that agree on a
filter member $X$. For any target set, their inverse images agree after
intersection with $X$. If one inverse image is large, intersecting it
with $X$ gives a large subset of the other inverse image, so the other
is large too. The two pushforwards are therefore equal. In particular,
following a bijection by its internal inverse recovers the original
filter, giving symmetry of permutation equivalence.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, map composition underlying Exercises 7.10–7.12, pp.86–87.
**Statement:** Pushing a family through a composite equals the successive pushforwards.
**Proof:** Expand membership and use the exact inverse-image composition equation.
**Formalization:** All three function carriers are explicit; no filter assumption is needed for this identity. -/
theorem pushforwardFilter_compose {f g F S T W : V}
    (hf : IsFunctionFrom f S T) (hg : IsFunctionFrom g T W) :
    pushforwardFilter (compose g f) F W = pushforwardFilter g (pushforwardFilter f F T) W := by
  apply ext
  intro A
  rw [mem_pushforwardFilter,mem_pushforwardFilter,mem_pushforwardFilter,preimage_compose hf hg]
  exact ⟨fun h => ⟨h.1,preimage_subset hg A,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

private theorem identity_preimage {A S : V} (hAS : A ⊆ˢ S) :
    inverseImage (identityOrderMap S) A = A := by
  apply ext
  intro x
  constructor
  · intro hx
    have hh := (preimage_mem_iff (identityOrderMap_bijective S).1).mp hx
    have hm := hh.2
    rwa [value_identityOrderMap hh.1] at hm
  · intro hx
    refine (preimage_mem_iff (identityOrderMap_bijective S).1).mpr ⟨hAS x hx,?_⟩
    rwa [value_identityOrderMap (hAS x hx)]

/-- **Source:** Jech, Chapter 7, reflexivity of the Rudin–Keisler relation, p.86.
**Statement:** The identity graph preserves a filter under pushforward.
**Proof:** Its inverse image fixes every subset of the carrier.
**Formalization:** Filter membership supplies the necessary target-subset condition. -/
theorem pushforwardFilter_identity {F S : V} (hF : IsFilterOn F S) :
    pushforwardFilter (identityOrderMap S) F S = F := by
  apply ext
  intro A
  constructor
  · intro h
    have hh := mem_pushforwardFilter.mp h
    exact identity_preimage hh.1 ▸ hh.2
  · intro h
    have hs := hF.mem_subset h
    exact mem_pushforwardFilter.mpr ⟨hs,(identity_preimage hs).symm ▸ h⟩

/-- **Source:** Jech, Chapter 7, equality modulo an ultrafilter in Exercises 7.10–7.12, pp.86–87.
**Statement:** Two functions agreeing on a filter member have equal pushforwards.
**Proof:** Intersect either large inverse image with the agreement set and use upward closure for the other.
**Formalization:** The lemma works for proper filters on arbitrary internal carriers, not only ultrafilters. -/
theorem pushforwardFilter_eq_of_agree {F S T f g X : V}
    (hF : IsFilterOn F S) (hf : IsFunctionFrom f S T) (hg : IsFunctionFrom g S T)
    (hX : X ∈ˢ F) (he : ∀ x, x ∈ˢ X → value f x = value g x) :
    pushforwardFilter f F T = pushforwardFilter g F T := by
  have htransfer : ∀ a b, IsFunctionFrom a S T → IsFunctionFrom b S T →
      (∀ x, x ∈ˢ X → value a x = value b x) →
      ∀ A, inverseImage a A ∈ˢ F → inverseImage b A ∈ˢ F := by
    intro a b ha hb hab A hA
    apply hF.upwards (hF.inter_mem hA hX) (preimage_subset hb A)
    intro x hx
    have hh := mem_inter.mp hx
    have hp := (preimage_mem_iff ha).mp hh.1
    exact (preimage_mem_iff hb).mpr ⟨hp.1,hab x hh.2 ▸ hp.2⟩
  apply ext
  intro A
  rw [mem_pushforwardFilter,mem_pushforwardFilter]
  exact ⟨fun h => ⟨h.1,htransfer f g hf hg he A h.2⟩,
    fun h => ⟨h.1,htransfer g f hg hf (fun x hx => (he x hx).symm) A h.2⟩⟩

/-- **Source:** Jech, Chapter 7, inverse permutations in ultrafilter equivalence, p.86.
**Statement:** Pushing a filter through a bijection and then its internal inverse recovers it.
**Proof:** The composite agrees with the identity on the whole carrier.
**Formalization:** Uses the actual inverse and composition graphs, without choosing representatives. -/
theorem pushforwardFilter_inverse {F S T f : V} (hF : IsFilterOn F S)
    (hf : IsBijectionFrom f S T) :
    pushforwardFilter (inverse f) (pushforwardFilter f F T) S = F := by
  rw [← pushforwardFilter_compose hf.1 (inverse_isBijectionFrom hf).1]
  have he := pushforwardFilter_eq_of_agree hF
    (compose_isFunctionFrom (inverse_isBijectionFrom hf).1 hf.1)
    (identityOrderMap_bijective S).1 hF.whole_mem
    (fun x hx => by rw [value_compose_from (inverse_isBijectionFrom hf).1 hf.1 hx,
      bijection_inverse_value hf hx,value_identityOrderMap hx])
  exact he.trans (pushforwardFilter_identity hF)

/-- **Source:** Jech, Chapter 7, Rudin–Keisler relation before Exercise 7.10, p.86.
**Definition:** D is below E when an actual natural-valued function pushes E to D.
**Rationale:** Maps compare the information retained by the two ultrafilters.
**Formalization:** Ultrafilter assumptions belong to the theorems; the relation itself records the exact function witness and family equality. -/
def RudinKeislerLE (D E : V) : Prop :=
  ∃ f, IsFunctionFrom f omega omega ∧ D = pushforwardFilter f E omega

/-- **Source:** Jech, Chapter 7, permutation equivalence before Exercise 7.10, p.86.
**Definition:** Two natural ultrafilters are permutation-equivalent when a bijection carries the first to the second.
**Rationale:** This is the source's equivalence used when forming the partial order.
**Formalization:** The permutation is an internal bijective graph on omega. -/
def UltrafilterPermutationEquivalent (D E : V) : Prop :=
  ∃ f, IsBijectionFrom f omega omega ∧ E = pushforwardFilter f D omega

/-- **Source:** Jech, Chapter 7, reflexivity of Rudin–Keisler reduction, p.86.
**Statement:** A filter on omega reduces to itself.
**Proof:** Use the identity graph and its pushforward equation.
**Formalization:** No Choice premise is involved. -/
theorem RudinKeislerLE.refl {D : V} (hD : IsFilterOn D omega) : RudinKeislerLE D D :=
  ⟨identityOrderMap omega,(identityOrderMap_bijective omega).1,(pushforwardFilter_identity hD).symm⟩

/-- **Source:** Jech, Chapter 7, transitivity of Rudin–Keisler reduction, p.86.
**Statement:** Two successive reductions compose to a reduction.
**Proof:** Compose the actual witnessing graphs and their pushforward equations.
**Formalization:** The existential witnesses have exact internal natural domain and codomain. -/
theorem RudinKeislerLE.trans {D E F : V} (hDE : RudinKeislerLE D E)
    (hEF : RudinKeislerLE E F) : RudinKeislerLE D F := by
  obtain ⟨f,hf,he⟩ := hDE
  obtain ⟨g,hg,he'⟩ := hEF
  refine ⟨compose f g,compose_isFunctionFrom hf hg,?_⟩
  rw [he,he',pushforwardFilter_compose hg hf]

/-- **Source:** Jech, Chapter 7, reflexivity of permutation equivalence, p.86.
**Statement:** A filter is permutation-equivalent to itself.
**Proof:** The identity graph is bijective and preserves the filter.
**Formalization:** This is an actual permutation witness. -/
theorem UltrafilterPermutationEquivalent.refl {D : V} (hD : IsFilterOn D omega) :
    UltrafilterPermutationEquivalent D D :=
  ⟨identityOrderMap omega,identityOrderMap_bijective omega,(pushforwardFilter_identity hD).symm⟩

/-- **Source:** Jech, Chapter 7, symmetry of permutation equivalence, p.86.
**Statement:** A permutation equivalence can be reversed.
**Proof:** Push through the inverse permutation and cancel the original bijection.
**Formalization:** Inversion constructs the reverse witness as an internal set graph. -/
theorem UltrafilterPermutationEquivalent.symm {D E : V} (hD : IsFilterOn D omega)
    (h : UltrafilterPermutationEquivalent D E) : UltrafilterPermutationEquivalent E D := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨inverse f,inverse_isBijectionFrom hf,?_⟩
  rw [he,pushforwardFilter_inverse hD hf]

/-- **Source:** Jech, Chapter 7, transitivity of permutation equivalence, p.86.
**Statement:** Two permutation equivalences compose.
**Proof:** Compose the two internal bijections and use pushforward composition.
**Formalization:** The definition's orientation is preserved explicitly. -/
theorem UltrafilterPermutationEquivalent.trans {D E F : V}
    (hDE : UltrafilterPermutationEquivalent D E) (hEF : UltrafilterPermutationEquivalent E F) :
    UltrafilterPermutationEquivalent D F := by
  obtain ⟨f,hf,he⟩ := hDE
  obtain ⟨g,hg,he'⟩ := hEF
  refine ⟨compose g f,compose_isBijectionFrom hg hf,?_⟩
  rw [he',he,pushforwardFilter_compose hf.1 hg.1]

/-- **Source:** Jech, Chapter 7, minimal nonprincipal ultrafilters before Exercise 7.12, p.87.
**Definition:** A minimal ultrafilter is nonprincipal and every nonprincipal ultrafilter below it is permutation-equivalent to it.
**Rationale:** Constant functions always produce principal images, so minimality is taken among nonprincipal objects.
**Formalization:** Proper ultrafilter and nonprincipality hypotheses are included in the predicate. -/
def IsRudinKeislerMinimal (D : V) : Prop :=
  IsUltrafilterOn D omega ∧ ¬ IsPrincipalFilterOn D omega ∧
    ∀ E, IsUltrafilterOn E omega → ¬ IsPrincipalFilterOn E omega →
      RudinKeislerLE E D → UltrafilterPermutationEquivalent D E

end Jech.Chapter07
