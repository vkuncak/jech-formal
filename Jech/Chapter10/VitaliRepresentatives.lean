import Jech.Chapter10.RealTranslations
import Jech.Chapter04.UnitInterval
import Jech.Chapter05.Zorn

/-!
# Choosing one point from each rational-difference class

## The set in Exercise 10.1

Two real numbers are related when their difference is rational.
Within the unit interval, a set of representatives contains at
most one point from each such class. Equivalently, the difference
of any two distinct points of the set is irrational.

The Vitali exercise begins with a subset $M$ of $[0,1]$ that
is maximal with this property. Maximality means that no further
unit-interval point can be adjoined while preserving separation;
it does not mean that $M$ has greatest cardinality among the
separated sets. Under AC such a maximal set exists by Zorn's
lemma, applied to the actual family of separated subsets of
$[0,1]$.

Maximality supplies the complementary coverage property:

$$\forall x\in[0,1]\ \exists y\in M\quad x-y\in\mathbb Q.$$

Thus every unit-interval point is a rational translate of a point
of $M$. Separation will make the distinct rational translates
disjoint. These two facts are the geometric input to the measure
contradiction; the next steps will also bound the translation
parameters and the whole translated union.

The construction and the later measure argument use Choice in
different places. Selecting a maximal representative set uses
the explicit AC hypothesis through Zorn's lemma. Once such an
$M$ is supplied, its coverage property follows directly from
maximality, with no additional Choice. The exercise's conditional
claim therefore applies to every set with the stated maximality
property, independently of how that set was obtained.

<details class="proof" markdown="1">
<summary>Proof of existence and rational coverage</summary>

Order the separated unit-interval subsets by proper inclusion.
The empty set is a member. The union of a chain is again inside
the interval. If two points of that union have rational difference,
each lies in some chain member; comparability puts both in one
member, where separation identifies them. The union is therefore
an upper bound. Zorn's lemma gives a maximal member.

Now suppose a unit-interval point $x$ has rational difference
from no member of $M$. It cannot already belong to $M$, since
$x-x=0$ is rational. Adjoining $x$ preserves separation: pairs
from the old set are handled by its separation, and a pair using
the new point would contradict the supposed absence of a rational
difference. Reversing a difference negates it, and the rationals
are closed under negation. This gives a proper extension of $M$,
contrary to maximality. Hence the required related representative
exists for every $x$.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p.137.
**Statement:** Negating an embedded rational real gives another embedded rational real.
**Proof:** Decode its rational code and use preservation of rational negation.
**Formalization:** Closure concerns the existing internal rational-real image. -/
theorem rationalRealImage_neg {x : V} (hx : x ∈ˢ (rationalRealImage : V)) :
    realNeg x ∈ˢ rationalRealImage := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  obtain ⟨r, rfl⟩ := mem_rationalSet.mp hq
  change realNeg (realOfRat r : V) ∈ˢ rationalRealImage
  rw [realNeg_realOfRat]
  exact mem_image.mpr ⟨rationalCode (-r), rationalCode_mem (-r), rfl⟩

/-- **Source:** Jech, Chapter 10, rational-difference relation in Exercise 10.1, p.137.
**Statement:** Rationality of a difference is symmetric in its two real inputs.
**Proof:** The reversed difference is the negative of the original and the rational image is closed under negation.
**Formalization:** Uses the actual cut subtraction and rational image, not an assumed equivalence relation. -/
theorem rational_difference_symm {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ realSet) (h : realSub x y ∈ˢ rationalRealImage) :
    realSub y x ∈ˢ rationalRealImage := by
  have hn := rationalRealImage_neg h
  rwa [realNeg_sub hx hy] at hn

/-- **Source:** Jech, Chapter 10, separation property in Exercise 10.1, p.137.
**Definition:** A rationally separated set identifies any two of its points whose difference is rational.
**Rationale:** This is equivalent to requiring irrational difference for every distinct pair.
**Formalization:** A property of the actual internal point set. -/
def IsRationallySeparated (M : V) : Prop :=
  ∀ x, x ∈ˢ M → ∀ y, y ∈ˢ M → realSub x y ∈ˢ rationalRealImage → x = y

/-- **Source:** Jech, Chapter 10, the maximal set in Exercise 10.1, p.137.
**Definition:** A Vitali representative set is a maximal rationally separated subset of the unit interval.
**Rationale:** Maximality, rather than an enumeration or a prescribed cardinal size, supplies rational coverage.
**Formalization:** Quantifies over actual interval subsets and exact internal inclusion. -/
def IsVitaliRepresentative (M : V) : Prop :=
  M ⊆ˢ unitInterval ∧ IsRationallySeparated M ∧
    ∀ N, N ⊆ˢ unitInterval → IsRationallySeparated N → M ⊆ˢ N → N = M

/-- **Source:** Jech, Chapter 10, existence of the maximal set used in Exercise 10.1, p.137.
**Statement:** Under AC an actual Vitali representative subset of the unit interval exists.
**Proof:** Apply the proved Zorn theorem to the bounded family of separated subsets; unions of chains preserve separation.
**Formalization:** Supplies the internal representative-set witness and checks the full chain upper-bound condition.
**Axiom note:** The explicit AC hypothesis is consumed by Zorn's lemma. -/
theorem exists_vitaliRepresentative (hAC : AxiomOfChoice V) :
    ∃ M : V, IsVitaliRepresentative M := by
  classical
  let P := sep (power (unitInterval : V)) IsRationallySeparated
  let r := fun A B : V => A ⊆ˢ B ∧ A ≠ B
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro A B C _ _ _ hAB hBC
    refine ⟨Subset.trans hAB.1 hBC.1, ?_⟩
    intro he
    exact hAB.2 (Subset.antisymm hAB.1 (he.symm ▸ hBC.1))
  have hne : ∃ A, A ∈ˢ P := by
    refine ⟨empty, mem_sep.mpr ⟨mem_power.mpr (empty_subset _), ?_⟩⟩
    intro x hx
    exact (not_mem_empty x hx).elim
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hU : sUnion C ⊆ˢ unitInterval := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      exact mem_power.mp (mem_sep.mp (hC.1 A hA)).1 x hxA
    have hsep : IsRationallySeparated (sUnion C) := by
      intro x hx y hy hxy
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨B, hB, hyB⟩ := mem_sUnion.mp hy
      rcases hC.2.2.trichotomy hA hB with hAB | hAB | hBA
      · exact (mem_sep.mp (hC.1 B hB)).2 x (hAB.1 x hxA) y hyB hxy
      · exact (mem_sep.mp (hC.1 B hB)).2 x (hAB ▸ hxA) y hyB hxy
      · exact (mem_sep.mp (hC.1 A hA)).2 x hxA y (hBA.1 y hyB) hxy
    refine ⟨sUnion C, mem_sep.mpr ⟨mem_power.mpr hU, hsep⟩, ?_⟩
    intro A hA
    by_cases he : A = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨subset_union_of_mem hA, he⟩
  obtain ⟨M, hMP, hmax⟩ := zorn hAC hr hne hchains
  refine ⟨M, mem_power.mp (mem_sep.mp hMP).1, (mem_sep.mp hMP).2, ?_⟩
  intro N hN hs hMN
  apply Classical.byContradiction
  intro hne
  exact hmax N (mem_sep.mpr ⟨mem_power.mpr hN, hs⟩) ⟨hMN, fun he => hne he.symm⟩

/-- **Source:** Jech, Chapter 10, rational coverage in the hint to Exercise 10.1, p.137.
**Statement:** Every unit-interval point has rational difference from a member of any Vitali representative set.
**Proof:** Otherwise adjoining that point preserves separation, giving a forbidden proper extension.
**Formalization:** Proves coverage from maximality instead of assuming a selector for each class.
**Axiom note:** No additional Choice is used once the maximal set is supplied. -/
theorem IsVitaliRepresentative.rational_cover {M : V} (hM : IsVitaliRepresentative M)
    {x : V} (hx : x ∈ˢ unitInterval) :
    ∃ y, y ∈ˢ M ∧ realSub x y ∈ˢ rationalRealImage := by
  classical
  apply Classical.byContradiction
  intro hn
  have hxR := unitInterval_subset x hx
  have hnotx : ¬ x ∈ˢ M := by
    intro hxM
    apply hn
    refine ⟨x, hxM, ?_⟩
    change realAdd x (realNeg x) ∈ˢ rationalRealImage
    rw [realAdd_neg_cancel hxR]
    exact mem_image.mpr ⟨rationalCode 0, rationalCode_mem 0, rfl⟩
  let N := binUnion M (sing x)
  have hN : N ⊆ˢ unitInterval := by
    intro y hy
    rcases mem_binUnion.mp hy with hy | hy
    · exact hM.1 y hy
    · exact (mem_sing.mp hy).symm ▸ hx
  have hs : IsRationallySeparated N := by
    intro a ha b hb hab
    rcases mem_binUnion.mp ha with ha | ha
    · rcases mem_binUnion.mp hb with hb | hb
      · exact hM.2.1 a ha b hb hab
      · have he := mem_sing.mp hb
        subst b
        exact (hn ⟨a, ha, rational_difference_symm (unitInterval_subset a (hM.1 a ha)) hxR hab⟩).elim
    · have he := mem_sing.mp ha
      subst a
      rcases mem_binUnion.mp hb with hb | hb
      · exact (hn ⟨b, hb, hab⟩).elim
      · exact (mem_sing.mp hb).symm
  have he := hM.2.2 N hN hs (fun a ha => mem_binUnion.mpr (Or.inl ha))
  exact hnotx (he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))

end Jech.Chapter10
