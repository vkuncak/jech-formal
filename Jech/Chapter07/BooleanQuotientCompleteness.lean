import Jech.Chapter07.BooleanIdealQuotients
import Jech.Chapter07.BooleanInfinitary
import Jech.Chapter05.ChoicePrinciple

/-!
# Completeness passes to a quotient

## Taking the sum before taking its class

Suppose $B$ is $\kappa$-complete and $I$ is a
$\kappa$-complete ideal: the sum of fewer than $\kappa$ members
of $I$ again belongs to $I$. Then the quotient is
$\kappa$-complete, with the expected rule

$$\sum\{[x]:x\in F\}=\left[\sum F\right]
   \qquad(|F|<\kappa).$$

The algebraic point is to check leastness modulo $I$. If $[z]$
bounds all the $[x]$, each difference $x-z$ belongs to $I$.
The preceding distributive theorem says that their sum is
$(\sum F)-z$. Ideal completeness puts that sum in $I$, which is
exactly the desired quotient comparison.

There are two logically different existence assertions here.
For a supplied family $F$ of representatives, this calculation
uses no new choice principle. For an arbitrary small family of
quotient classes, we first choose one representative from each
nonempty class. The general existence theorem below states the
Axiom of Choice explicitly at that step. All the classes, the
selection function, and its image are internal sets and graphs.
Complements then supply the products as well as the sums.

<details class="proof" markdown="1">
<summary>Proof of quotient completeness</summary>

Let $a=\sum F$. Since $x\le a$ for $x\in F$, the class
$[a]$ is an upper bound. Given another upper bound $[z]$, the
family $D=\{x-z:x\in F\}$ lies in $I$. Its cardinality remains
less than $\kappa$, by the least-preimage comparison for the
already well-orderable family $F$. Its sum is $a-z$, so
$a-z\in I$ and $[a]\le[z]$.

For a family of classes, choose one member from each class. Distinct
classes are disjoint, so this selection is injective. Its image
therefore has the same size as the class family, and projecting
that image recovers precisely the original family. Apply the
established representative-family calculation. Finally use
complement to convert the equally small complement family into
the required infimum.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one I k : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, k-complete Boolean ideals, p.82.
**Definition:** A proper Boolean ideal contains every existing sum
of fewer than k of its members.
**Rationale:** Expresses closure under the infinite sums provided by
a k-complete ambient algebra.
**Formalization:** Existence of ambient sums is a separate hypothesis
in the quotient theorem, so the closure law does not silently assert it. -/
structure IsKappaCompleteBooleanIdeal
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I k : V) : Prop
    extends IsBooleanIdeal hB I where
  small_sup_mem : ∀ {F a : V}, F ⊆ˢ I → CardinalLT F k →
    IsBooleanSupremum hB F a → a ∈ˢ I

/-- **Source:** Jech, Chapter 7, class membership for quotient
completeness, p.82.
**Statement:** A carrier member's ideal class belongs to the actual quotient.
**Proof:** Use that member as the quotient representative.
**Formalization:** Does not require a representative selector. -/
theorem booleanIdealClass_mem {x : V} (hx : x ∈ˢ B) :
    booleanIdealClass B I join meet neg x ∈ˢ booleanIdealQuotient B I join meet neg :=
  mem_quotient.mpr ⟨x, hx, rfl⟩

/-- **Source:** Jech, Chapter 7, sum formula for quotient classes, p.82.
**Statement:** For a family smaller than an ordinal bound, the class
of its supremum is the supremum of its classes modulo a correspondingly complete ideal.
**Proof:** A competing upper class makes all directed differences ideal members;
their small sum is the difference of the original sum and that representative.
**Formalization:** Proves the representative-family rule without AxiomOfChoice. -/
theorem IsKappaCompleteBooleanIdeal.quotient_supremum
    (hI : IsKappaCompleteBooleanIdeal hB I k) (hk : IsOrdinal k)
    {F a : V} (hsmall : CardinalLT F k) (ha : IsBooleanSupremum hB F a) :
    IsBooleanSupremum hI.toIsBooleanIdeal.quotientAlgebra
      (image (booleanIdealClass B I join meet neg) F)
      (booleanIdealClass B I join meet neg a) := by
  refine ⟨?_, booleanIdealClass_mem ha.2.1, ?_, ?_⟩
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hU
    exact booleanIdealClass_mem (ha.1 x hx)
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hU
    apply (hI.toIsBooleanIdeal.quotient_le_iff (ha.1 x hx) ha.2.1).mpr
    have he : booleanDifference meet neg x a = zero := ha.2.2.1 x hx
    rw [he]
    exact hI.zero_mem
  · intro U hU hu
    obtain ⟨z, hz, rfl⟩ := mem_quotient.mp hU
    apply (hI.toIsBooleanIdeal.quotient_le_iff ha.2.1 hz).mpr
    apply hI.small_sup_mem (F := image (fun x => booleanDifference meet neg x z) F)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (hI.toIsBooleanIdeal.quotient_le_iff (ha.1 x hx) hz).mp
        (hu (booleanIdealClass B I join meet neg x) (mem_image.mpr ⟨x, hx, rfl⟩))
    · exact image_cardinalLT_of_ordinal_bound hk hsmall _
    · exact ha.difference_right hz

/-- **Source:** Jech, Chapter 7, product formula for quotient classes, p.82.
**Statement:** The class of a small family's infimum is the infimum
of its classes modulo a correspondingly complete ideal.
**Proof:** Apply the sum formula to the complement family, then
complement in the quotient and use the checked class-operation equations.
**Formalization:** Proves the source product rule on actual families;
no arbitrary representative selection is involved. -/
theorem IsKappaCompleteBooleanIdeal.quotient_infimum
    (hI : IsKappaCompleteBooleanIdeal hB I k) (hk : IsOrdinal k)
    {F a : V} (hsmall : CardinalLT F k) (ha : IsBooleanInfimum hB F a) :
    IsBooleanInfimum hI.toIsBooleanIdeal.quotientAlgebra
      (image (booleanIdealClass B I join meet neg) F)
      (booleanIdealClass B I join meet neg a) := by
  have hsmallN := image_cardinalLT_of_ordinal_bound hk hsmall neg
  have hs := hI.quotient_supremum hk hsmallN ha.complement_supremum
  have himage : image (booleanIdealNeg B I join meet neg)
      (image (booleanIdealClass B I join meet neg) F) =
      image (booleanIdealClass B I join meet neg) (image neg F) := by
    apply ext
    intro U
    constructor
    · intro hU
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hU
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hW
      refine mem_image.mpr ⟨neg x, mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      exact hI.toIsBooleanIdeal.congruence.neg_class (ha.1 x hx)
    · intro hU
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hU
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨booleanIdealClass B I join meet neg x,
        mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      exact (hI.toIsBooleanIdeal.congruence.neg_class (ha.1 x hx)).symm
  rw [← himage] at hs
  have hFQ : image (booleanIdealClass B I join meet neg) F ⊆ˢ
      booleanIdealQuotient B I join meet neg := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hU
    exact booleanIdealClass_mem (ha.1 x hx)
  have hi := hs.complement_infimum hFQ
  have he : booleanIdealNeg B I join meet neg (booleanIdealClass B I join meet neg (neg a)) =
      booleanIdealClass B I join meet neg a := by
    change booleanQuotientUnary _ B neg (equivClass _ B (neg a)) = equivClass _ B a
    rw [hI.toIsBooleanIdeal.congruence.neg_class (hB.neg_closed ha.2.1),
      hB.neg_neg ha.2.1]
  rw [he] at hi
  exact hi

/-- **Source:** Jech, Chapter 7, representatives in the quotient
completeness assertion, p.82.
**Statement:** Every quotient family has an equinumerous representative
family whose class image is exactly the original family.
**Proof:** Choose a member of every nonempty class; equality of
selected representatives forces equality of the original classes.
**Formalization:** Both the selection graph and its image are internal.
**Axiom note:** AxiomOfChoice is explicit for this simultaneous
representative selection. -/
theorem IsBooleanIdeal.representative_family (hI : IsBooleanIdeal hB I)
    (hAC : AxiomOfChoice V) {H : V}
    (hH : H ⊆ˢ booleanIdealQuotient B I join meet neg) :
    ∃ F, F ⊆ˢ B ∧ EquinumerousSets H F ∧
      image (booleanIdealClass B I join meet neg) F = H := by
  have hne : ¬ (empty : V) ∈ˢ H := by
    intro he
    obtain ⟨x, hx, he⟩ := mem_quotient.mp (hH empty he)
    have hm := mem_own_equivClass hI.congruence.equivalence hx
    rw [← he] at hm
    exact not_mem_empty x hm
  obtain ⟨g, hg⟩ := hAC H hne
  have hselected : ∀ U, U ∈ˢ H →
      value g U ∈ˢ B ∧ booleanIdealClass B I join meet neg (value g U) = U := by
    intro U hU
    obtain ⟨x, hx, he⟩ := mem_quotient.mp (hH U hU)
    have hm : value g U ∈ˢ equivClass (booleanIdealRelation B I join meet neg) B x := by
      rw [← he]
      exact hg.2.2 U hU
    have hc := mem_equivClass.mp hm
    refine ⟨hc.1, ?_⟩
    change equivClass _ B (value g U) = U
    exact (equivClass_eq_of_related hI.congruence.equivalence hc.1 hx hc.2).trans he.symm
  refine ⟨image (value g) H, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
    exact (hselected U hU).1
  · refine ⟨graph H (value g), graph_isBijectionFrom
      (fun U hU => mem_image.mpr ⟨U, hU, rfl⟩) ?_ ?_⟩
    · intro U W hU hW he
      rw [← (hselected U hU).2, ← (hselected W hW).2, he]
    · intro x hx
      obtain ⟨U, hU, he⟩ := mem_image.mp hx
      exact ⟨U, hU, he.symm⟩
  · apply ext
    intro U
    constructor
    · intro hU
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hU
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hx
      rw [(hselected W hW).2]
      exact hW
    · intro hU
      exact mem_image.mpr ⟨value g U, mem_image.mpr ⟨U, hU, rfl⟩,
        (hselected U hU).2.symm⟩

/-- **Source:** Jech, Chapter 7, quotient k-completeness, p.82.
**Statement:** The quotient of a k-complete Boolean algebra by a
k-complete ideal is k-complete.
**Proof:** Select an equally small representative family, take its
sum in the original algebra, and apply the checked quotient-sum rule;
complement then supplies products.
**Formalization:** Uses the constructed quotient carrier and operations.
**Axiom note:** AxiomOfChoice is exposed only for the arbitrary
family's simultaneous representative selection. -/
theorem IsKappaCompleteBooleanIdeal.quotient_complete
    (hI : IsKappaCompleteBooleanIdeal hB I k) (hk : IsOrdinal k)
    (hcomplete : IsKappaCompleteBooleanAlgebra hB k) (hAC : AxiomOfChoice V) :
    IsKappaCompleteBooleanAlgebra hI.toIsBooleanIdeal.quotientAlgebra k := by
  apply kappaCompleteBooleanAlgebra_of_suprema
  intro H hH hs
  obtain ⟨F, hF, he, himage⟩ := hI.toIsBooleanIdeal.representative_family hAC hH
  have hsmall : CardinalLT F k := by
    apply cardinalLT_iff.mpr
    exact ⟨he.symm.cardinalLE.trans hs.1,
      fun h => (cardinalLT_iff.mp hs).2 (h.trans he.symm.cardinalLE)⟩
  obtain ⟨a, ha⟩ := (hcomplete F hF hsmall).1
  refine ⟨booleanIdealClass B I join meet neg a, ?_⟩
  rw [← himage]
  exact hI.quotient_supremum hk hsmall ha

end Jech.Chapter07
