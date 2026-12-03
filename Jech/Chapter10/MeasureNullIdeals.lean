import Jech.Chapter10.TotalMeasures
import Jech.Chapter07.NullIdeals
import Jech.Chapter07.SingularIdeals

/-!
# Null sets and sets of full measure

## Two complementary ways to record a measure

Given a nontrivial measure $\mu$ on $S$, collect its null sets:

$$I_\mu=\{X\subseteq S:\mu(X)=0\}. \tag{10.7}$$

This is a proper **countably complete ideal**. A subset of a null
set is null, a union of two null sets is null, and the same remains
true for any at most countable family of null sets. The carrier is
not null, since its measure is one. Every singleton is in the ideal,
by the nontriviality condition on the measure.

The ideal is nonprincipal. If all its members were the subsets of
one fixed proper set $A\subsetneq S$, the nullness of every
singleton would force every point of $S$ into $A$. This contradiction
explains why null singletons matter to the large-cardinal argument.

There is a dual description using sets of full measure:

$$U_\mu=\{X\subseteq S:\mu(X)=1\}. \tag{10.3}$$

For any probability measure on the full power set, $X$ has measure
one exactly when $S\setminus X$ is null. Consequently $U_\mu$ is
a countably complete filter, dual to $I_\mu$. For a general measure
it need not decide every subset. When all values are zero or one,
it does decide every subset and is an ultrafilter. The next module
will prove this last assertion and its converse by constructing
the zero-one measure graph explicitly.

<details class="proof" markdown="1">
<summary>Proof of the ideal and complementary filter properties</summary>

The same total measure graph is an outer measure, as already proved.
Its null family is therefore a countably complete ideal by the
null-union theorem from Chapter 7. The union of all null sets is
$S$, because it contains each null singleton. A principal ideal
contains its own union; this ideal cannot, since $S$ has mass one.

The disjoint decomposition $S=X\cup(S\setminus X)$ gives
$1=\mu(X)+\mu(S\setminus X)$. All the values are finite reals.
Thus a zero complement gives full measure, and cancellation of a
full-measure summand forces the complement's measure to be zero.
The exact equality between the full-measure family and the dual
ideal transfers all the filter and countable-completeness clauses.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, equation (10.7), p.128.
**Definition:** The measure-null ideal is the internal family of carrier subsets with measure zero.
**Rationale:** This records the measure's negligible sets for completeness arguments.
**Formalization:** Uses the existing outer-null family on the identical measure graph. -/
noncomputable def measureNullIdeal (m S : V) : V := outerNullFamily m S

/-- **Source:** Jech, Chapter 10, equation (10.7), p.128.
**Statement:** Membership in the null family means carrier inclusion and zero measure.
**Proof:** Expand the separated outer-null family.
**Formalization:** Retains the carrier condition even before measure laws are assumed. -/
theorem mem_measureNullIdeal {m S A : V} :
    A ∈ˢ measureNullIdeal m S ↔ A ⊆ˢ S ∧ value m A = realZero := mem_outerNullFamily

/-- **Source:** Jech, Chapter 10, the sigma-ideal observation after (10.7), p.128.
**Statement:** A nontrivial measure's null family is a proper countably complete ideal.
**Proof:** Regard the same graph as an outer measure and apply its null-ideal theorem; mass one makes the whole carrier nonnull.
**Formalization:** Closure uses actual at most countable internal families.
**Axiom note:** No additional Choice is required. -/
theorem IsNontrivialMeasure.nullIdeal {m S : V} (hm : IsNontrivialMeasure m S) :
    IsCountablyCompleteIdealOn (measureNullIdeal m S) S := by
  apply outerNullFamily_countablyComplete (total_measure_isOuterMeasure hm.toIsMeasureOn)
  rw [hm.whole_eq]
  exact fun he => realZero_lt_one.2 he.symm

/-- **Source:** Jech, Chapter 10, equation (10.8)(i), p.128.
**Statement:** Every singleton of the carrier belongs to the measure-null ideal.
**Proof:** Use the nontriviality clause of the measure.
**Formalization:** The singleton is an actual internal subset. -/
theorem IsNontrivialMeasure.singleton_mem_nullIdeal {m S a : V}
    (hm : IsNontrivialMeasure m S) (ha : a ∈ˢ S) : sing a ∈ˢ measureNullIdeal m S :=
  mem_measureNullIdeal.mpr ⟨fun _ hx => (mem_sing.mp hx).symm ▸ ha, hm.singleton_eq a ha⟩

/-- **Source:** Jech, Chapter 10, nonprincipality after (10.7), p.128.
**Statement:** The union of all null sets is the whole carrier.
**Proof:** Every null set stays inside the carrier, and every carrier point lies in its null singleton.
**Formalization:** This union is generally not itself null. -/
theorem IsNontrivialMeasure.nullIdeal_union {m S : V} (hm : IsNontrivialMeasure m S) :
    sUnion (measureNullIdeal m S) = S := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact (mem_measureNullIdeal.mp hA).1 x hxA
  · intro x hx
    exact mem_sUnion.mpr ⟨sing x, hm.singleton_mem_nullIdeal hx, mem_sing.mpr rfl⟩

/-- **Source:** Jech, Chapter 10, nonprincipal null ideal after (10.7), p.128.
**Statement:** The measure-null ideal is not principal.
**Proof:** A principal ideal contains its union, which here is the nonnull whole carrier.
**Formalization:** Uses the exact internal power-set definition of a principal ideal. -/
theorem IsNontrivialMeasure.nullIdeal_nonprincipal {m S : V} (hm : IsNontrivialMeasure m S) :
    ¬ IsPrincipalIdealOn (measureNullIdeal m S) S := by
  intro hp
  have hu := hm.nullIdeal.toIsIdealOn.principal_iff_union_mem.mp hp
  rw [hm.nullIdeal_union] at hu
  exact hm.nullIdeal.whole_not_mem hu

/-- **Source:** Jech, Chapter 10, probability complement identity underlying (10.3), p.126.
**Statement:** A carrier subset has full measure exactly when its complement is null.
**Proof:** Apply finite additivity to the complementary pair and cancel finite real summands.
**Formalization:** Works for every total probability measure, without assuming zero-one values or null singletons. -/
theorem probability_full_iff_complement_null {m S A : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hA : A ⊆ˢ S) :
    value m A = realOne ↔ value m (diff S A) = realZero := by
  have hd : diff S A ⊆ˢ S := sep_subset
  have hdR := probability_value_real hm (mem_power.mpr hd)
  have hdis : DisjointSets A (diff S A) :=
    fun x hx hxd => (mem_diff.mp hxd).2 hx
  have hu : binUnion A (diff S A) = S := by
    apply ext
    intro x
    constructor
    · intro hx
      exact (mem_binUnion.mp hx).elim (hA x) (fun h => (mem_diff.mp h).1)
    · intro hx
      by_cases hxa : x ∈ˢ A
      · exact mem_binUnion.mpr (Or.inl hxa)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxa⟩))
  have he := measure_binary_add hm.1 (mem_power.mpr hA) (mem_power.mpr hd) hdis
  rw [hu, hm.2] at he
  constructor
  · intro hfull
    rw [hfull] at he
    apply realAdd_right_cancel hdR real_zero_one_mem.1 real_zero_one_mem.2
    calc
      realAdd (value m (diff S A)) realOne = realAdd realOne (value m (diff S A)) := realAdd_comm _ _
      _ = realOne := he.symm
      _ = realAdd realZero realOne := (realZero_add real_zero_one_mem.2).symm
  · intro hnull
    rw [hnull, ennAdd_zero (function_value_mem hm.1.function (mem_power.mpr hA))] at he
    exact he.symm

/-- **Source:** Jech, Chapter 10, equation (10.3), p.126.
**Definition:** The full-measure family contains precisely the carrier subsets of measure one.
**Rationale:** It is a countably complete filter and becomes an ultrafilter for zero-one measures.
**Formalization:** Separation produces an actual family of subsets. -/
noncomputable def fullMeasureFamily (m S : V) : V :=
  sep (power S) (fun A => value m A = realOne)

/-- **Source:** Jech, Chapter 10, equation (10.3), p.126.
**Statement:** Full-measure membership means carrier inclusion and mass one.
**Proof:** Expand Separation and power-set membership.
**Formalization:** No measure laws are needed for this identity. -/
theorem mem_fullMeasureFamily {m S A : V} :
    A ∈ˢ fullMeasureFamily m S ↔ A ⊆ˢ S ∧ value m A = realOne := by
  rw [fullMeasureFamily, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 10, duality of (10.3) and (10.7), pp.126–128.
**Statement:** The full-measure family is exactly the filter dual to the measure-null ideal.
**Proof:** The complementary-pair identity equates full measure with a null complement.
**Formalization:** Equality is of the actual internal families. -/
theorem fullMeasureFamily_eq_dual {m S : V} (hm : IsProbabilityMeasureOn m (power S) S) :
    fullMeasureFamily m S = dualFamily S (measureNullIdeal m S) := by
  apply ext
  intro A
  constructor
  · intro h
    have ha := mem_fullMeasureFamily.mp h
    exact mem_dualFamily.mpr ⟨ha.1, mem_measureNullIdeal.mpr
      ⟨sep_subset, (probability_full_iff_complement_null hm ha.1).mp ha.2⟩⟩
  · intro h
    have ha := mem_dualFamily.mp h
    exact mem_fullMeasureFamily.mpr ⟨ha.1,
      (probability_full_iff_complement_null hm ha.1).mpr (mem_measureNullIdeal.mp ha.2).2⟩

/-- **Source:** Jech, Chapter 10, countable completeness of the mass-one family, p.126.
**Statement:** A nontrivial measure's full-measure family is a countably complete filter.
**Proof:** Transfer the proved countable completeness of the null ideal through exact duality.
**Formalization:** Does not yet assume that the measure has only two values. -/
theorem IsNontrivialMeasure.fullMeasure_countablyComplete {m S : V}
    (hm : IsNontrivialMeasure m S) : IsCountablyCompleteFilterOn (fullMeasureFamily m S) S := by
  rw [fullMeasureFamily_eq_dual hm.probability]
  exact hm.nullIdeal.dual

end Jech.Chapter10
