import Jech.Chapter07.RudinKeislerEquivalence
import Jech.Chapter07.SelectiveUltrafilters

/-!
# Minimal nonprincipal ultrafilters

## Exercise 7.12: minimality is the Ramsey property

**Statement.** A nonprincipal ultrafilter on $\omega$ is minimal in
the Rudin–Keisler order if and only if it is a Ramsey ultrafilter.
Here minimal means that every nonprincipal ultrafilter below it is
permutation-equivalent to it.

For a Ramsey ultrafilter, every map becomes constant or injective
after restriction to a large set. These are exactly the two possibilities
that minimality allows: a constant restriction produces a principal
image, whereas an injective restriction preserves the permutation type.
Conversely, returning from a nonprincipal image to the original
ultrafilter forces injectivity on a large set by Exercise 7.10.

<details class="proof" markdown="1">
<summary>Solution to Exercise 7.12</summary>

Suppose first that $D$ is Ramsey and $E=f_*(D)$ is nonprincipal.
Select a large set on which $f$ is constant or injective. The constant
case would put a singleton in $E$, making it principal. In the other
case, extend the injective large restriction to a permutation without
changing its pushforward. Thus $D\equiv E$.

Now suppose $D$ is minimal and consider any $f:\omega\to\omega$.
If $f_*(D)$ is principal at $a$, the fibre $f^{-1}\{a\}$ is large,
so $f$ is constant there. If the image is nonprincipal, minimality
gives a permutation equivalence and hence a map back to $D$.
The composite fixes $D$; its fixed-point large set makes $f$ injective.
This is the functional selectivity criterion of Exercise 7.9, which
gives the Ramsey property, including exact one-point transversals.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, principal-image alternative in Exercise 7.12, p.87.
**Statement:** A map constant on an ultrafilter member has a principal pushforward.
**Proof:** Its constant value lies in omega, and the inverse image of that singleton contains the large member.
**Formalization:** Derives principality from the actual singleton in the actual image ultrafilter. -/
theorem principal_pushforward_of_constant_large_set {D f X a : V}
    (hD : IsUltrafilterOn D omega) (hf : IsFunctionFrom f omega omega)
    (hX : X ∈ˢ D) (hc : ∀ x, x ∈ˢ X → value f x = a) :
    IsPrincipalFilterOn (pushforwardFilter f D omega) omega := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (hD.member_ne_empty hX)
  have ha : a ∈ˢ omega := hc x hx ▸ function_value_mem hf (hD.mem_subset hX x hx)
  have hs : sing a ⊆ˢ omega := fun z hz => (mem_sing.mp hz).symm ▸ ha
  have hpre : inverseImage f (sing a) ∈ˢ D := by
    apply hD.upwards hX (preimage_subset hf (sing a))
    intro z hz
    exact (preimage_mem_iff hf).mpr ⟨hD.mem_subset hX z hz,mem_sing.mpr (hc z hz)⟩
  have hE := exercise_7_5 hD hf
  exact hE.principal_iff_point.mpr
    ⟨a,ha,hE.eq_pointFilter_of_singleton (mem_pushforwardFilter.mpr ⟨hs,hpre⟩)⟩

/-- **Source:** Jech, Chapter 7, the other principal-image implication in Exercise 7.12, p.87.
**Statement:** A natural map with principal image ultrafilter is constant on a large set.
**Proof:** The singleton generating the image has a large inverse image.
**Formalization:** Supplies the exact fibre as the large subset, without a Choice hypothesis. -/
theorem constant_large_set_of_principal_pushforward {D f : V}
    (hD : IsUltrafilterOn D omega) (hf : IsFunctionFrom f omega omega)
    (hp : IsPrincipalFilterOn (pushforwardFilter f D omega) omega) :
    ∃ X, X ∈ˢ D ∧ ∃ a, ∀ x, x ∈ˢ X → value f x = a := by
  have hE := exercise_7_5 hD hf
  obtain ⟨a,ha,he⟩ := hE.principal_iff_point.mp hp
  have hs : sing a ∈ˢ pushforwardFilter f D omega := by
    rw [he]
    exact mem_principalFilter.mpr
      ⟨fun z hz => (mem_sing.mp hz).symm ▸ ha,Subset.refl _⟩
  refine ⟨inverseImage f (sing a),(mem_pushforwardFilter.mp hs).2,a,?_⟩
  intro x hx
  exact mem_sing.mp ((preimage_mem_iff hf).mp hx).2

/-- **Source:** Jech, Chapter 7, forward direction of Exercise 7.12, p.87.
**Statement:** Every Ramsey ultrafilter on omega is Rudin–Keisler minimal among nonprincipal ultrafilters.
**Proof:** Functional selectivity excludes the constant case for a nonprincipal image and turns the injective case into a permutation equivalence.
**Formalization:** Both principality and permutation equivalence refer to the original internal filter families. -/
theorem IsRamseyUltrafilterOn.rudinKeislerMinimal {D : V}
    (hD : IsRamseyUltrafilterOn D omega) : IsRudinKeislerMinimal D := by
  refine ⟨hD.toIsUltrafilterOn,hD.nonprincipal,?_⟩
  intro E _hE hnon hED
  obtain ⟨f,hf,he⟩ := hED
  obtain ⟨X,hX,hchoice⟩ := hD.selective_functions f hf
  rcases hchoice with ⟨a,hc⟩ | hi
  · exact (hnon (he.symm ▸ principal_pushforward_of_constant_large_set hD.toIsUltrafilterOn hf hX hc)).elim
  · obtain ⟨p,hp,hep⟩ := hD.toIsUltrafilterOn.permutation_of_injective_large_set hf hX hi
    exact ⟨p,hp,he.trans hep.symm⟩

/-- **Source:** Jech, Chapter 7, converse argument in Exercise 7.12, p.87.
**Statement:** A Rudin–Keisler minimal nonprincipal ultrafilter has selective functions.
**Proof:** A principal image gives a large constant fibre; a nonprincipal image has a reverse reduction whose composite yields a large injective restriction.
**Formalization:** Uses the checked fixed-point theorem and actual inverse permutation, with no additional set-theoretic Choice. -/
theorem IsRudinKeislerMinimal.selective_functions {D : V}
    (hD : IsRudinKeislerMinimal D) : HasSelectiveFunctions D := by
  classical
  intro f hf
  have hE := exercise_7_5 hD.1 hf
  by_cases hp : IsPrincipalFilterOn (pushforwardFilter f D omega) omega
  · obtain ⟨X,hX,a,hc⟩ := constant_large_set_of_principal_pushforward hD.1 hf hp
    exact ⟨X,hX,Or.inl ⟨a,hc⟩⟩
  · have he := hD.2.2 _ hE hp ⟨f,hf,rfl⟩
    obtain ⟨g,hg,hreturn⟩ := (he.mutual_reductions hD.1.toIsFilterOn).1
    obtain ⟨X,hX,hi⟩ := injective_large_set_of_inverse_pushforward hD.1 hf hg hreturn
    exact ⟨X,hX,Or.inr hi⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.12, p.87.
**Statement:** Rudin–Keisler minimality among nonprincipal ultrafilters is exactly the Ramsey property.
**Proof:** Combine minimality's selective-function consequence with Exercise 7.9 and the Ramsey-to-minimality implication.
**Formalization:** Each predicate includes the source's nonprincipality requirement, so the equivalence also specifies the carrier and ultrafilter laws. -/
theorem exercise_7_12 {D : V} :
    IsRudinKeislerMinimal D ↔ IsRamseyUltrafilterOn D omega :=
  ⟨fun h => ramsey_of_selective_functions h.1 h.2.1 h.selective_functions,
    fun h => h.rudinKeislerMinimal⟩

end Jech.Chapter07
