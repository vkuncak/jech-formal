import Jech.Chapter10.CompleteFilterTransport
import Jech.Chapter07.FreeUltrafilters

/-!
# Injective transport preserves nonprincipality

The pushforward of an ultrafilter can become principal when a map
collapses a large set to one point. An injection cannot do that.
If a singleton were large in the pushforward, its inverse image
would be a large set in the original ultrafilter. That inverse
image has at most one point, and a large set is nonempty, so it
would be a large singleton. The original ultrafilter would then
be principal as well.

We will use this observation when moving an ultrafilter on a
measure atom back to the original carrier by inclusion. It also
justifies transport along counting bijections without losing the
nontriviality needed in measurable-cardinal arguments.

<details class="proof" markdown="1">
<summary>Proof by the inverse image of a singleton</summary>

Write the proposed principal pushforward as the point ultrafilter
at $y$. Its large singleton has large inverse image. Pick one
$x$ in that nonempty inverse image. Injectivity makes every other
member of the fibre equal to $x$, so the fibre is exactly
$\{x\}$. The original ultrafilter is therefore the point
ultrafilter at $x$, contradicting nonprincipality. This uses one
witness from a proved nonempty set, not a simultaneous Choice
principle.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, inclusion and bijection transports in the measure constructions, pp.126–128.
**Statement:** Pushing a nonprincipal ultrafilter forward along an internal injection preserves nonprincipality.
**Proof:** A large singleton in the pushforward has a nonempty singleton fibre, which would make the original ultrafilter principal.
**Formalization:** The actual injection and the exact inverse-image family are used; no additional Choice is required. -/
theorem injective_pushforward_nonprincipal {U S T f : V} (hU : IsUltrafilterOn U S)
    (hnp : ¬ IsPrincipalFilterOn U S) (hf : IsInjectionFrom f S T) :
    ¬ IsPrincipalFilterOn (pushforwardFilter f U T) T := by
  intro hp
  have hP := exercise_7_5 hU hf.1
  obtain ⟨y, hy, he⟩ := hP.principal_iff_point.mp hp
  have hsing : sing y ∈ˢ pushforwardFilter f U T := he.symm ▸ mem_principalFilter.mpr
    ⟨fun _ hx => (mem_sing.mp hx).symm ▸ hy, Subset.refl _⟩
  have hlarge := (mem_pushforwardFilter.mp hsing).2
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hlarge)
  have hxF := (preimage_mem_iff hf.1).mp hx
  have heq : inverseImage f (sing y) = sing x := by
    apply ext
    intro z
    constructor
    · intro hz
      have hzF := (preimage_mem_iff hf.1).mp hz
      exact mem_sing.mpr (hf.value_injective hzF.1 hxF.1
        ((mem_sing.mp hzF.2).trans (mem_sing.mp hxF.2).symm))
    · intro hz
      exact (mem_sing.mp hz).symm ▸ hx
  have hs : sing x ∈ˢ U := heq ▸ hlarge
  exact hnp (hU.principal_iff_point.mpr ⟨x, hxF.1, hU.eq_pointFilter_of_singleton hs⟩)

end Jech.Chapter10
