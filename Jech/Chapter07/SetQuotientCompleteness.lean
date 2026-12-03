import Jech.Chapter07.SetIdealQuotients
import Jech.Chapter07.BooleanQuotientCompleteness
import Jech.Chapter07.BooleanSetCompleteness
import Jech.Chapter07.FilterCompleteness

/-!
# Small unions and intersections modulo an ideal

## The power-set quotient needed for stationary sets

Let $I$ be a $\kappa$-complete ideal of subsets of $S$. The power
set is already a complete Boolean algebra, and the ideal's union
closure is exactly closure under its small Boolean sums. Thus the
preceding quotient theorem applies directly to
$\mathcal P(S)/I$.

For an actual small family $F$ of subsets of $S$, it gives

$$\sup\{[A]:A\in F\}=[\bigcup F],\qquad
  \inf\{[A]:A\in F\}=[\bigcap_S F].$$

The intersection is relative to $S$, so the empty family gives
the unit class $[S]$. These formulas use no arbitrary selection:
the representatives are already supplied as the family $F$.
With explicit AC, every small family of quotient classes admits
such a representative family, proving actual
$\kappa$-completeness of the quotient algebra.

Chapter 8 will apply this interface to a nonstationary ideal. Its
proof that the ideal is $\kappa$-complete supplies exactly the
hypothesis below; no special stationary-set property is built into
the Boolean quotient construction.

<details class="proof" markdown="1">
<summary>Proof of the specialization</summary>

The union of a family in the ideal belongs to the ideal by its
given completeness. In the full power-set algebra that union is
the Boolean supremum. Uniqueness identifies any other specified
supremum with it, verifying the generic Boolean-ideal completeness
condition. The generic quotient sum and product theorems now
give both displayed formulas, and the generic representative
selection theorem gives the arbitrary-class-family result under AC.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, k-complete Boolean ideals, p.82,
specialized to the set ideals of p.77.
**Statement:** A k-complete set ideal is a k-complete Boolean ideal
in the actual power-set Boolean algebra.
**Proof:** Every small family supremum equals its union, which belongs
to the ideal by the given set-ideal completeness.
**Formalization:** Reuses the established IsKappaCompleteIdealOn predicate. -/
theorem IsKappaCompleteIdealOn.booleanKappaIdeal {I S k : V}
    (hI : IsKappaCompleteIdealOn I S k) :
    IsKappaCompleteBooleanIdeal
      (setAlgebra_isBoolean (power_isSetAlgebra S) hI.toIsIdealOn.carrier_ne_empty) I k := by
  refine ⟨hI.toIsIdealOn.booleanIdeal, ?_⟩
  intro F a hF hs ha
  have hFP : F ⊆ˢ power S := Subset.trans hF hI.subset_power
  rw [ha.unique (power_booleanSupremum hI.toIsIdealOn.carrier_ne_empty hFP)]
  exact hI.small_union_mem hF hs

/-- **Source:** Jech, Chapter 7, quotient sum formula, p.82;
Chapter 8, power-set quotients, p.93.
**Statement:** The class of a small union is the supremum of the
classes of the family members.
**Proof:** Specialize the generic quotient-supremum theorem and the
power-set union description.
**Formalization:** Uses the actual class image and union; the supplied
family needs no simultaneous representative selection. -/
theorem IsKappaCompleteIdealOn.quotient_supremum {I S k F : V}
    (hI : IsKappaCompleteIdealOn I S k) (hk : IsOrdinal k)
    (hF : F ⊆ˢ power S) (hs : CardinalLT F k) :
    IsBooleanSupremum hI.toIsIdealOn.quotientAlgebra
      (image (setIdealClass S I) F) (setIdealClass S I (sUnion F)) :=
  hI.booleanKappaIdeal.quotient_supremum hk hs
    (power_booleanSupremum hI.toIsIdealOn.carrier_ne_empty hF)

/-- **Source:** Jech, Chapter 7, quotient product formula, p.82;
Chapter 8, power-set quotients, p.93.
**Statement:** The class of a small relative intersection is the
infimum of the classes of the family members.
**Proof:** Apply the generic quotient-product theorem and the
power-set intersection description.
**Formalization:** The empty relative intersection is the actual carrier S. -/
theorem IsKappaCompleteIdealOn.quotient_infimum {I S k F : V}
    (hI : IsKappaCompleteIdealOn I S k) (hk : IsOrdinal k)
    (hF : F ⊆ˢ power S) (hs : CardinalLT F k) :
    IsBooleanInfimum hI.toIsIdealOn.quotientAlgebra
      (image (setIdealClass S I) F) (setIdealClass S I (familyInter S F)) :=
  hI.booleanKappaIdeal.quotient_infimum hk hs
    (power_booleanInfimum hI.toIsIdealOn.carrier_ne_empty hF)

/-- **Source:** Jech, Chapter 7, quotient completeness, p.82;
Chapter 8, completeness of power-set quotients, p.93.
**Statement:** The actual quotient P(S)/I by a k-complete ideal
is a k-complete Boolean algebra.
**Proof:** The full power-set algebra is complete, and the ideal's
set-union closure is the required Boolean-ideal closure.
**Formalization:** Concerns the actual carrier, operations, and
all small internal families of classes.
**Axiom note:** Explicit AC selects representatives for an arbitrary
family of quotient classes; the preceding supplied-family formulas avoid it. -/
theorem IsKappaCompleteIdealOn.quotient_complete {I S k : V}
    (hI : IsKappaCompleteIdealOn I S k) (hk : IsOrdinal k)
    (hAC : AxiomOfChoice V) :
    IsKappaCompleteBooleanAlgebra hI.toIsIdealOn.quotientAlgebra k := by
  apply hI.booleanKappaIdeal.quotient_complete hk
  · intro F hF _
    exact power_completeBooleanAlgebra hI.toIsIdealOn.carrier_ne_empty F hF
  · exact hAC

end Jech.Chapter07
