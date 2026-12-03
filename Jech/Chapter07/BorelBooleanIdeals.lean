import Jech.Chapter07.NullIdeals
import Jech.Chapter07.MeagerIdeals
import Jech.Chapter07.BooleanSetCompleteness
import Jech.Chapter07.BooleanQuotientCompleteness
import Jech.Chapter07.CompleteFilterExamples
import Jech.Chapter04.RealBorel

/-!
# Smallness inside the Borel Boolean algebra

## The two examples on page 82

The null and meager ideals already contain arbitrary small subsets of
the real line. The source's Boolean examples have a more specific
ambient algebra: the algebra of **Borel** sets. Restrict each ideal to
that algebra. Its members are respectively the Borel sets of Lebesgue
measure zero and the meager Borel sets.

This restriction is an intersection of two actual internal families.
It is a proper Boolean ideal because the Boolean order on sets is
inclusion, joins are unions, and the whole real line belongs to
neither smallness ideal. It is a sigma-ideal because a countable union
is both Borel and small. The actual union is the Boolean supremum, so
closure under set unions is exactly closure under the required Boolean
sums; the bridge is proved below rather than left implicit.

The countable formulation needs only the CountableChoice assumptions
already stated in the null and meager constructions. The equivalence
with the source's aleph-one-completeness terminology is also recorded,
using the previously proved cardinal comparison under explicit AC.

<details class="proof" markdown="1">
<summary>Restricting a sigma-ideal to a sigma-algebra</summary>

Let $\mathcal A$ be a sigma-algebra on $S$ and $I$ a proper sigma-ideal
of subsets of $S$. The family $\mathcal A\cap I$ contains the empty
set, excludes $S$, and is closed under binary unions. If one of its
members contains another member of $\mathcal A$, hereditary closure
of $I$ puts that smaller set in the intersection as well.

For an at most countable family $H\subseteq\mathcal A\cap I$, the
union belongs to both families by their countable closure laws. It
is the least upper bound in the Boolean algebra of sets. Uniqueness
of suprema therefore identifies every supplied Boolean sum of $H$
with this union, proving the abstract sigma-ideal clause. Apply the
argument to the Borel sigma-algebra and the two previously constructed
real smallness ideals.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, sigma-ideals in Boolean algebras,
p.82. **Definition:** A proper Boolean ideal contains every existing
supremum of an at most countable family of its members.
**Rationale:** This is the countable instance of the source's completeness
definition. **Formalization:** Existence of the ambient suprema is separate. -/
structure IsCountablyCompleteBooleanIdeal
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I : V) : Prop
    extends IsBooleanIdeal hB I where
  countable_sup_mem : ∀ {F a : V}, F ⊆ˢ I → AtMostCountable F →
    IsBooleanSupremum hB F a → a ∈ˢ I

/-- **Source:** Jech, Chapter 7, restricting subset ideals to an
algebra of sets, p.82. **Statement:** Intersecting a proper subset ideal
with a set algebra gives a proper Boolean ideal on that algebra.
**Proof:** Boolean order is inclusion and Boolean join is union.
**Formalization:** The restricted family is the actual internal intersection. -/
theorem IsIdealOn.restrict_boolean {I A S : V} (hI : IsIdealOn I S)
    (hA : IsSetAlgebra A S) :
    IsBooleanIdeal (setAlgebra_isBoolean hA hI.carrier_ne_empty) (inter A I) := by
  refine ⟨inter_subset_left _ _, mem_inter.mpr ⟨hA.empty_mem, hI.empty_mem⟩,
    fun h => hI.whole_not_mem (mem_inter.mp h).2, ?_, ?_⟩
  · intro X Y hX hY
    have hx := mem_inter.mp hX
    have hy := mem_inter.mp hY
    exact mem_inter.mpr ⟨hA.union_mem hx.1 hy.1, hI.union_mem hx.2 hy.2⟩
  · intro X Y hX hY hyx
    exact mem_inter.mpr ⟨hY, hI.downwards (mem_inter.mp hX).2
      ((booleanLE_set_iff_subset (hA.member_subset hY)).mp hyx)⟩

/-- **Source:** Jech, Chapter 7, Borel sigma-ideal examples, p.82.
**Statement:** Restricting a countably complete subset ideal to a
sigma-algebra gives a countably complete Boolean ideal.
**Proof:** The actual family union lies in both families and is its
Boolean supremum. **Formalization:** Includes finite and empty families;
no additional selections are needed for the restriction. -/
theorem IsCountablyCompleteIdealOn.restrict_boolean {I A S : V}
    (hI : IsCountablyCompleteIdealOn I S) (hA : IsSigmaAlgebra A S) :
    IsCountablyCompleteBooleanIdeal
      (setAlgebra_isBoolean hA.toIsSetAlgebra hI.carrier_ne_empty) (inter A I) := by
  refine ⟨hI.toIsIdealOn.restrict_boolean hA.toIsSetAlgebra, ?_⟩
  intro F a hF hc ha
  have hFA : F ⊆ˢ A := Subset.trans hF (inter_subset_left _ _)
  have hFI : F ⊆ˢ I := Subset.trans hF (inter_subset_right _ _)
  have hu := hA.atMostCountable_union_mem hc hFA
  have hs := setAlgebra_supremum_union hA.toIsSetAlgebra hI.carrier_ne_empty hFA hu
  rw [ha.unique hs]
  exact mem_inter.mpr ⟨hu, hI.countable_union_mem hFI hc⟩

/-- **Source:** Jech, Chapter 7, aleph-one terminology for Boolean
sigma-ideals, p.82. **Statement:** Countable completeness of a Boolean
ideal is equivalent to aleph-one completeness under AC.
**Proof:** Replace the family-size condition by the proved countability
equivalence. **Formalization:** AC is explicit only in this cardinal-terminology bridge. -/
theorem countablyCompleteBooleanIdeal_iff_alephOne (hAC : AxiomOfChoice V)
    {hB : IsBooleanAlgebraOn B zero one join meet neg} {I : V} :
    IsCountablyCompleteBooleanIdeal hB I ↔
      IsKappaCompleteBooleanIdeal hB I (aleph (vnat 1)) := by
  have he : cardinalSuccessor (omega : V) = aleph (vnat 1) := by
    change cardinalSuccessor (omega : V) = aleph (vsucc empty)
    rw [aleph_succ ordinal_empty, aleph_zero]
  rw [← he]
  constructor
  · intro h
    exact ⟨h.toIsBooleanIdeal, fun hF hs ha => h.countable_sup_mem hF
      ((small_omegaSuccessor_iff_countable hAC).mp hs) ha⟩
  · intro h
    exact ⟨h.toIsBooleanIdeal, fun hF hc ha => h.small_sup_mem hF
      ((small_omegaSuccessor_iff_countable hAC).mpr hc) ha⟩

/-- **Source:** Jech, Chapter 7, the ambient Borel algebra on p.82.
**Statement:** The actual Borel family on the real line is a
nontrivial Boolean algebra of sets.
**Proof:** It is a sigma-algebra and the real line contains zero.
**Formalization:** All operations are the actual set operations on the real carrier. -/
theorem real_borel_booleanAlgebra :
    IsBooleanAlgebraOn (borelSets (realTopology : V) realSet) empty realSet
      binUnion inter (diff realSet) := by
  apply setAlgebra_isBoolean real_borel_sigma.toIsSetAlgebra
  intro he
  exact not_mem_empty realZero (he ▸ real_zero_one_mem.1)

/-- **Source:** Jech, Chapter 7, completeness of the Borel Boolean
algebra in the p.82 examples. **Statement:** The Borel algebra is
countably complete. **Proof:** Countable set unions and relative
intersections are its Boolean bounds.
**Formalization:** Every supplied at most countable internal family has both bounds. -/
theorem real_borel_boolean_countablyComplete :
    IsCountablyCompleteBooleanAlgebra (real_borel_booleanAlgebra (V := V)) := by
  apply sigmaAlgebra_countablyComplete real_borel_sigma
  intro he
  exact not_mem_empty realZero (he ▸ real_zero_one_mem.1)

/-- **Source:** Jech, Chapter 7, Borel null sigma-ideal, p.82.
**Definition:** Intersect the actual Borel family with the actual
Lebesgue-null ideal. **Rationale:** The ambient algebra consists only
of Borel sets. **Formalization:** This is an internal family of internal real subsets. -/
noncomputable def borelLebesgueNullIdeal : V :=
  inter (borelSets realTopology realSet) lebesgueNullIdeal

/-- **Source:** Jech, Chapter 7, Borel meager sigma-ideal, p.82.
**Definition:** Intersect the actual Borel family with the actual
meager family. **Rationale:** This is the category analogue of the
Borel null ideal. **Formalization:** Uses the previously constructed real topology. -/
noncomputable def borelMeagerIdeal : V :=
  inter (borelSets realTopology realSet) (meagerFamily realTopology realSet)

/-- **Source:** Jech, Chapter 7, exact Borel-null family, p.82.
**Statement:** Membership means Borelness and zero value of the
constructed Lebesgue measure.
**Proof:** Borel sets are measurable; use the exact null-measure bridge.
**Formalization:** CountableChoice is inherited from the verified measure construction. -/
theorem mem_borelLebesgueNullIdeal (hCC : CountableChoice V) {A : V} :
    A ∈ˢ (borelLebesgueNullIdeal : V) ↔
      IsBorel realTopology realSet A ∧ value (lebesgueMeasure : V) A = realZero := by
  constructor
  · intro h
    have hh := mem_inter.mp h
    exact ⟨hh.1, ((mem_lebesgueNullIdeal_iff_measure hCC).mp hh.2).2⟩
  · rintro ⟨hB, hz⟩
    exact mem_inter.mpr ⟨hB, (mem_lebesgueNullIdeal_iff_measure hCC).mpr
      ⟨borel_lebesgue_measurable hCC hB, hz⟩⟩

/-- **Source:** Jech, Chapter 7, exact Borel-meager family, p.82.
**Statement:** Membership means Borelness and first category in the
actual real topology. **Proof:** Unpack the intersection and the
separated meager family.
**Formalization:** Retains the actual nowhere-dense sequence definition of first category. -/
theorem mem_borelMeagerIdeal {A : V} :
    A ∈ˢ (borelMeagerIdeal : V) ↔ IsBorel realTopology realSet A ∧
      IsFirstCategory realTopology realSet A := by
  constructor
  · intro h
    have hh := mem_inter.mp h
    exact ⟨hh.1, (mem_sep.mp hh.2).2⟩
  · rintro ⟨hB, hc⟩
    exact mem_inter.mpr ⟨hB, mem_sep.mpr ⟨mem_power.mpr (firstCategory_subset_carrier hc), hc⟩⟩

/-- **Source:** Jech, Chapter 7, the two Borel sigma-ideal examples,
p.82. **Statement:** Borel null sets and meager Borel sets are proper
countably complete Boolean ideals on the actual Borel algebra.
**Proof:** Restrict the checked real sigma-ideals to the Borel sigma-algebra.
**Formalization:** This is the exact source ambient algebra and ideal families;
CountableChoice is explicit in both underlying constructions. -/
theorem real_borel_sigmaIdeals (hCC : CountableChoice V) :
    IsCountablyCompleteBooleanIdeal (real_borel_booleanAlgebra (V := V)) borelLebesgueNullIdeal ∧
      IsCountablyCompleteBooleanIdeal (real_borel_booleanAlgebra (V := V)) borelMeagerIdeal :=
  ⟨(exercise_7_14 hCC).restrict_boolean real_borel_sigma,
    (exercise_7_15 hCC).restrict_boolean real_borel_sigma⟩

end Jech.Chapter07
