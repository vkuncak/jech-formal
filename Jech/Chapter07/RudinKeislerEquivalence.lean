import Jech.Chapter07.InvariantUltrafilters
import Jech.Chapter07.PermutationExtensions

/-!
# When two reductions give the same ultrafilter type

## Exercise 7.11: mutual reducibility

**Statement.** If $D$ and $E$ are ultrafilters on $\omega$, and
$D\le E$ and $E\le D$ in the Rudin–Keisler relation, prove that
$D\equiv E$: some permutation of $\omega$ carries $D$ to $E$.

The converse follows directly from the inverse permutation. Thus the
two descriptions of an ultrafilter type agree: being mutually obtainable
by maps and being carried to one another by a permutation. The order
becomes antisymmetric after passage to these types.

<details class="proof" markdown="1">
<summary>Solution to Exercise 7.11</summary>

Write $D=f_*(E)$ and $E=g_*(D)$. Then $(f\circ g)_*(D)=D$.
Exercise 7.10 gives a large set $X$ on which $f(g(x))=x$. If two
members of $X$ have the same $g$-image, applying $f$ shows that they
are equal. Therefore $g$ is injective on $X$.

The preceding permutation-extension result supplies a permutation
with the same pushforward as $g$. Its pushforward of $D$ is exactly
$E$, as required. The construction also works for principal ultrafilters.
In particular, the proof has not silently discarded them from the
equivalence relation.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, fixed-point argument in Exercises 7.11–7.12, p.87.
**Statement:** If a second pushforward returns a function's image ultrafilter to the original ultrafilter, the first function is injective on a large set.
**Proof:** On the large fixed-point set of the composite, the second map is a left inverse of the first.
**Formalization:** The conclusion names the actual internal large subset and its exact value-injectivity property. -/
theorem injective_large_set_of_inverse_pushforward {D f g : V}
    (hD : IsUltrafilterOn D omega)
    (hf : IsFunctionFrom f omega omega) (hg : IsFunctionFrom g omega omega)
    (he : D = pushforwardFilter g (pushforwardFilter f D omega) omega) :
    ∃ X, X ∈ˢ D ∧
      ∀ x y, x ∈ˢ X → y ∈ˢ X → value f x = value f y → x = y := by
  have hcomp : D = pushforwardFilter (compose g f) D omega := by
    rw [pushforwardFilter_compose hf hg]
    exact he
  refine ⟨sep omega (fun x => value (compose g f) x = x),
    exercise_7_10 hD (compose_isFunctionFrom hg hf) hcomp,?_⟩
  intro x y hx hy hxy
  have hx' : value g (value f x) = x := by
    rw [← value_compose_from hg hf (mem_sep.mp hx).1]
    exact (mem_sep.mp hx).2
  have hy' : value g (value f y) = y := by
    rw [← value_compose_from hg hf (mem_sep.mp hy).1]
    exact (mem_sep.mp hy).2
  exact hx'.symm.trans ((congrArg (value g) hxy).trans hy')

/-- **Source:** Jech, Chapter 7, Exercise 7.11, p.87.
**Statement:** Mutually Rudin–Keisler reducible ultrafilters on omega are permutation-equivalent.
**Proof:** A composite fixes the first ultrafilter; its fixed-point large set makes one factor injective, and that restriction extends modulo the filter to a permutation.
**Formalization:** Produces the actual bijective graph, with no nonprincipality or additional Choice premise. -/
theorem exercise_7_11 {D E : V} (hD : IsUltrafilterOn D omega)
    (hDE : RudinKeislerLE D E) (hED : RudinKeislerLE E D) :
    UltrafilterPermutationEquivalent D E := by
  obtain ⟨f,hf,heD⟩ := hDE
  obtain ⟨g,hg,heE⟩ := hED
  have hreturn : D = pushforwardFilter f (pushforwardFilter g D omega) omega := by
    rw [← heE,← heD]
  obtain ⟨X,hX,hi⟩ := injective_large_set_of_inverse_pushforward hD hg hf hreturn
  obtain ⟨p,hp,hep⟩ := hD.permutation_of_injective_large_set hg hX hi
  exact ⟨p,hp,heE.trans hep.symm⟩

/-- **Source:** Jech, Chapter 7, order on permutation-equivalence classes following Exercise 7.11, p.87.
**Statement:** A permutation equivalence gives Rudin–Keisler reductions in both directions.
**Proof:** Use the permutation for one direction and its inverse for the other.
**Formalization:** Both reduction witnesses are actual internal functions on omega. -/
theorem UltrafilterPermutationEquivalent.mutual_reductions {D E : V}
    (hD : IsFilterOn D omega) (he : UltrafilterPermutationEquivalent D E) :
    RudinKeislerLE D E ∧ RudinKeislerLE E D := by
  obtain ⟨f,hf,heE⟩ := he
  refine ⟨⟨inverse f,(inverse_isBijectionFrom hf).1,?_⟩,⟨f,hf.1,heE⟩⟩
  rw [heE,pushforwardFilter_inverse hD hf]

/-- **Source:** Jech, Chapter 7, the Rudin–Keisler ordering after Exercise 7.11, p.87.
**Statement:** For ultrafilters, permutation equivalence is exactly mutual Rudin–Keisler reducibility.
**Proof:** Combine the inverse-permutation construction with Exercise 7.11.
**Formalization:** This identifies the equivalence used to turn the preorder into an order. -/
theorem permutationEquivalent_iff_mutual_reductions {D E : V}
    (hD : IsUltrafilterOn D omega) :
    UltrafilterPermutationEquivalent D E ↔ RudinKeislerLE D E ∧ RudinKeislerLE E D :=
  ⟨fun h => h.mutual_reductions hD.toIsFilterOn,
    fun h => exercise_7_11 hD h.1 h.2⟩

end Jech.Chapter07
