import Jech.Chapter07.BooleanUltrafilters
import Jech.Chapter07.BooleanIdealQuotients

/-!
# A prime ideal leaves exactly two quotient classes

The source characterizes a prime ideal by its quotient: $B/I$
has only zero and one. Here these are the two distinct classes
$[0]$ and $[1]$, not equal constants in a one-element algebra.
Properness of $I$ already proves that they remain distinct.

We know $[x]=[0]$ exactly when $x\in I$. The complementary
criterion is $[x]=[1]$ exactly when $-x\in I$: the symmetric
difference of $x$ and one is $-x$. Thus deciding each element
against its complement says precisely that every quotient class
is one of the two endpoint classes.

<details class="proof" markdown="1">
<summary>Proof of the quotient characterization</summary>

The difference $x-1$ is zero, while $1-x=-x$. Their join is
$-x$, so the general class-equality theorem gives the unit-class
criterion. If $I$ is prime, apply its decision to a representative
of each quotient class, producing either the zero class or the
unit class. Conversely, if those are all the classes, apply the
zero or unit criterion to $[x]$ for each carrier member $x$.
This proves the decision property without a choice principle.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one I : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, prime ideals and two-element quotients, p.81.
**Statement:** A carrier element has the quotient unit class exactly
when its complement belongs to the ideal.
**Proof:** Its symmetric difference from one simplifies to its complement.
**Formalization:** Uses the constructed quotient classes and proved Boolean identities. -/
theorem IsBooleanIdeal.class_one_iff (hI : IsBooleanIdeal hB I)
    {x : V} (hx : x ∈ˢ B) :
    booleanIdealClass B I join meet neg x = booleanIdealClass B I join meet neg one ↔
      neg x ∈ˢ I := by
  have h := hI.class_eq_iff hx hB.one_mem
  unfold booleanSymmetricDifference booleanDifference at h
  rw [hB.neg_one, hB.meet_zero hx, hB.one_meet (hB.neg_closed hx),
    hB.zero_join (hB.neg_closed hx)] at h
  exact h

/-- **Source:** Jech, Chapter 7, quotient characterization following (7.19), p.81.
**Statement:** A proper Boolean ideal is prime exactly when its actual
quotient carrier consists of the zero and unit classes.
**Proof:** Apply the zero-class and unit-class criteria to each representative;
conversely these two class alternatives decide every complementary pair.
**Formalization:** States exact equality with the unordered pair of the two
distinct endpoint classes, not an assumed two-valued quotient type. -/
theorem booleanPrimeIdeal_iff_twoElementQuotient (hI : IsBooleanIdeal hB I) :
    IsBooleanPrimeIdeal hB I ↔
      booleanIdealQuotient B I join meet neg =
        upair (booleanIdealClass B I join meet neg zero)
          (booleanIdealClass B I join meet neg one) := by
  constructor
  · intro hp
    apply ext
    intro U
    constructor
    · intro hU
      obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
      apply mem_upair.mpr
      rcases hp.decides hx with hi | hn
      · exact Or.inl ((hI.class_zero_iff hx).mpr hi)
      · exact Or.inr ((hI.class_one_iff hx).mpr hn)
    · intro hU
      rcases mem_upair.mp hU with he | he
      · exact he.symm ▸ hI.quotientAlgebra.zero_mem
      · exact he.symm ▸ hI.quotientAlgebra.one_mem
  · intro he
    refine ⟨hI, ?_⟩
    intro x hx
    have hmem : booleanIdealClass B I join meet neg x ∈ˢ
        booleanIdealQuotient B I join meet neg := mem_quotient.mpr ⟨x, hx, rfl⟩
    rw [he] at hmem
    rcases mem_upair.mp hmem with hz | ho
    · exact Or.inl ((hI.class_zero_iff hx).mp hz)
    · exact Or.inr ((hI.class_one_iff hx).mp ho)

end Jech.Chapter07
