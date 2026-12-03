import Jech.Chapter10.MeasureAtoms
import Jech.Chapter10.TwoValuedMeasures
import Jech.Chapter10.NonprincipalTransport

/-!
# Concentrating a measure on an atom

## From an atom to a two-valued measure

Suppose $A$ is an atom of a nontrivial measure $\mu$ on $S$.
Inside $A$, every subset has either zero mass or all the mass
of $A$. Thus the null sets of the restriction form a prime
ideal. Its dual is a countably complete ultrafilter on $A$.
It is nonprincipal because all singletons remain null and
$A$ has positive measure.

The source formulates the resulting ultrafilter on the original
carrier $S$:

$$U=\{X\subseteq S:\mu(X\cap A)=\mu(A)\}. \tag{10.5}$$

This is exactly the pushforward of the ultrafilter on $A$ by
the inclusion $A\hookrightarrow S$. Its members are the sets
that capture all the mass inside the atom; their behavior
outside the atom does not affect membership. Inclusion is
injective, so this transport retains nonprincipality as well
as countable completeness.

The zero-one graph associated with $U$ now gives a nontrivial
two-valued measure on the same original carrier. Consequently,
when proving the alternative in Ulam's theorem, the atomic
case already reduces to the two-valued case. Only the atomless
case needs the later splitting-tree construction.

<details class="proof" markdown="1">
<summary>Proof of equation (10.5) and the two-valued consequence</summary>

The restricted graph is a measure with total mass $\mu(A)>0$.
Its null sets therefore form a proper countably complete ideal.
For $C\subseteq A$, the atom condition gives $\mu(C)=0$ or
$\mu(C)=\mu(A)$. In the latter case the remainder
$A\setminus C$ is null. Hence the ideal decides every
complementary pair and its dual is an ultrafilter.

A principal dual ultrafilter would contain a singleton. Its
complement in $A$ would then be null, forcing that singleton
to have mass $\mu(A)$. This contradicts null singletons and
positivity of the atom.

For a subset $X$ of $S$, the inverse image of $X$ under inclusion
is exactly $X\cap A$. It belongs to the dual filter precisely
when its remainder in $A$ is null, equivalently when its mass
is $\mu(A)$. This proves literal equality between the
pushforward family and the family in (10.5). The established
transport theorems give countable completeness and
nonprincipality, and the explicit indicator construction gives
the claimed two-valued measure. No additional Choice is used.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, null sets inside an atom in (10.5), p.126.
**Statement:** The null family of the restriction to an atom is a proper countably complete ideal.
**Proof:** Restriction is a total measure and the atom's positive mass makes its whole carrier nonnull.
**Formalization:** Uses the actual restriction graph without normalizing its mass. -/
theorem measureAtom_nullIdeal_countablyComplete {m S A : V}
    (hm : IsNontrivialMeasure m S) (ha : IsMeasureAtom m S A) :
    IsCountablyCompleteIdealOn (measureNullIdeal (measureRestriction m A) A) A := by
  apply outerNullFamily_countablyComplete
    (total_measure_isOuterMeasure (measureRestriction_isMeasure hm.toIsMeasureOn ha.1))
  rw [measureRestriction_whole]
  exact fun he => ha.2.1.2 he.symm

/-- **Source:** Jech, Chapter 10, atom ultrafilter construction (10.5), p.126.
**Statement:** The null ideal inside an atom is prime.
**Proof:** A subpart has zero or full atom mass; full mass makes its complement null by finite cancellation.
**Formalization:** Proves the complementary-pair decision on every actual subset of the atom. -/
theorem measureAtom_nullIdeal_prime {m S A : V}
    (hm : IsNontrivialMeasure m S) (ha : IsMeasureAtom m S A) :
    IsPrimeIdealOn (measureNullIdeal (measureRestriction m A) A) A := by
  refine ⟨(measureAtom_nullIdeal_countablyComplete hm ha).toIsIdealOn, ?_⟩
  intro C hC
  rcases ha.2.2 C hC with hz | hmass
  · left
    apply mem_measureNullIdeal.mpr
    exact ⟨hC, (measureRestriction_value hC).trans hz⟩
  · right
    apply mem_measureNullIdeal.mpr
    refine ⟨sep_subset, ?_⟩
    rw [measureRestriction_value (show diff A C ⊆ˢ A from sep_subset)]
    exact (probability_same_mass_iff_null_remainder hm.probability ha.1 hC).mp hmass

/-- **Source:** Jech, Chapter 10, nonprincipality of the atom ultrafilter in (10.5), p.126.
**Statement:** The ultrafilter dual to the null ideal inside an atom is nonprincipal.
**Proof:** A large singleton would have the atom's positive mass, contradicting null singletons.
**Formalization:** Positivity is used explicitly to rule out a zero-mass atom. -/
theorem measureAtom_nullUltrafilter_nonprincipal {m S A : V}
    (hm : IsNontrivialMeasure m S) (ha : IsMeasureAtom m S A) :
    ¬ IsPrincipalFilterOn (dualFamily A (measureNullIdeal (measureRestriction m A) A)) A := by
  intro hp
  have hU := (measureAtom_nullIdeal_prime hm ha).dual
  obtain ⟨a, hAa, he⟩ := hU.principal_iff_point.mp hp
  have hsA : sing a ⊆ˢ A := fun _ hx => (mem_sing.mp hx).symm ▸ hAa
  have hs : sing a ∈ˢ dualFamily A (measureNullIdeal (measureRestriction m A) A) :=
    he.symm ▸ mem_principalFilter.mpr ⟨hsA, Subset.refl _⟩
  have hz := (mem_measureNullIdeal.mp (mem_dualFamily.mp hs).2).2
  rw [measureRestriction_value (show diff A (sing a) ⊆ˢ A from sep_subset)] at hz
  have hmass := (probability_same_mass_iff_null_remainder hm.probability ha.1 hsA).mpr hz
  rw [hm.singleton_eq a (ha.1 a hAa)] at hmass
  exact ha.2.1.2 hmass

/-- **Source:** Jech, Chapter 10, equation (10.5), p.126.
**Definition:** The atom full-measure family contains exactly the original carrier subsets capturing all of the atom's mass.
**Rationale:** It expresses concentration on the atom while keeping the original carrier.
**Formalization:** This is the literal separated family from the displayed equation. -/
noncomputable def atomFullMeasureFamily (m S A : V) : V :=
  sep (power S) (fun X => value m (inter X A) = value m A)

/-- **Source:** Jech, Chapter 10, membership in (10.5), p.126.
**Statement:** Atom-full membership is carrier inclusion and equality of the intersection's mass with the atom's mass.
**Proof:** Expand the separated power-set family.
**Formalization:** The identity does not assume atomhood or measure laws. -/
theorem mem_atomFullMeasureFamily {m S A X : V} :
    X ∈ˢ atomFullMeasureFamily m S A ↔ X ⊆ˢ S ∧ value m (inter X A) = value m A := by
  rw [atomFullMeasureFamily, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 10, interpretation of the atom family (10.5), p.126.
**Statement:** The full-mass-inside-a-part family is exactly the inclusion pushforward of the dual null family on that part.
**Proof:** Inclusion preimages are intersections with the part; a subpart has full mass exactly when its remainder is null.
**Formalization:** Gives equality of actual families using the explicit internal inclusion graph; atomhood is unnecessary for this identity. -/
theorem atomFullMeasureFamily_eq_pushforward {m S A : V} (hm : IsNontrivialMeasure m S)
    (hA : A ⊆ˢ S) :
    atomFullMeasureFamily m S A = pushforwardFilter (graph A (fun x => x))
      (dualFamily A (measureNullIdeal (measureRestriction m A) A)) S := by
  let f := graph A (fun x => x)
  have hf : IsFunctionFrom f A S := graph_isFunctionFrom hA
  have hpre : ∀ X, inverseImage f X = inter X A := by
    intro X
    apply ext
    intro x
    constructor
    · intro hx
      have h := (preimage_mem_iff hf).mp hx
      have hv : value f x = x := value_graph_on _ _ h.1
      exact mem_inter.mpr ⟨hv ▸ h.2, h.1⟩
    · intro hx
      have h := mem_inter.mp hx
      apply (preimage_mem_iff hf).mpr
      exact ⟨h.2, (value_graph_on _ _ h.2).symm ▸ h.1⟩
  apply ext
  intro X
  constructor
  · intro hx
    have h := mem_atomFullMeasureFamily.mp hx
    apply mem_pushforwardFilter.mpr
    refine ⟨h.1, mem_dualFamily.mpr ⟨preimage_subset hf X, ?_⟩⟩
    apply mem_measureNullIdeal.mpr
    refine ⟨sep_subset, ?_⟩
    rw [measureRestriction_value (show diff A (inverseImage f X) ⊆ˢ A from sep_subset)]
    apply (probability_same_mass_iff_null_remainder hm.probability hA (preimage_subset hf X)).mp
    rw [hpre X]
    exact h.2
  · intro hx
    have h := mem_pushforwardFilter.mp hx
    have hd := mem_dualFamily.mp h.2
    have hz := (mem_measureNullIdeal.mp hd.2).2
    rw [measureRestriction_value (show diff A (inverseImage f X) ⊆ˢ A from sep_subset)] at hz
    have hmass := (probability_same_mass_iff_null_remainder hm.probability hA (preimage_subset hf X)).mpr hz
    rw [hpre X] at hmass
    exact mem_atomFullMeasureFamily.mpr ⟨h.1, hmass⟩

/-- **Source:** Jech, Chapter 10, ultrafilter assertion for (10.5), p.126.
**Statement:** The full-mass-inside-an-atom family is an ultrafilter on the original carrier.
**Proof:** Push the dual prime null ideal along inclusion and use the exact family identity.
**Formalization:** Retains the source's original carrier rather than replacing it by the atom. -/
theorem atomFullMeasureFamily_ultrafilter {m S A : V}
    (hm : IsNontrivialMeasure m S) (ha : IsMeasureAtom m S A) :
    IsUltrafilterOn (atomFullMeasureFamily m S A) S := by
  rw [atomFullMeasureFamily_eq_pushforward hm ha.1]
  exact exercise_7_5 (measureAtom_nullIdeal_prime hm ha).dual (graph_isFunctionFrom ha.1)

/-- **Source:** Jech, Chapter 10, countable completeness in (10.5), p.126.
**Statement:** The atom full-measure ultrafilter is countably complete on the original carrier.
**Proof:** The restricted null ideal is countably complete; duality and inclusion pushforward preserve this property.
**Formalization:** Closure concerns actual countable internal families. -/
theorem atomFullMeasureFamily_countablyComplete {m S A : V}
    (hm : IsNontrivialMeasure m S) (ha : IsMeasureAtom m S A) :
    IsCountablyCompleteFilterOn (atomFullMeasureFamily m S A) S := by
  rw [atomFullMeasureFamily_eq_pushforward hm ha.1]
  exact countablyCompleteFilter_pushforward (measureAtom_nullIdeal_countablyComplete hm ha).dual
    (graph_isFunctionFrom ha.1)

/-- **Source:** Jech, Chapter 10, nontrivial atom concentration in (10.5), p.126.
**Statement:** The atom full-measure ultrafilter on the original carrier is nonprincipal.
**Proof:** Its ultrafilter on the atom is nonprincipal and the inclusion graph is injective.
**Formalization:** Uses proved preservation under actual injective transport. -/
theorem atomFullMeasureFamily_nonprincipal {m S A : V}
    (hm : IsNontrivialMeasure m S) (ha : IsMeasureAtom m S A) :
    ¬ IsPrincipalFilterOn (atomFullMeasureFamily m S A) S := by
  rw [atomFullMeasureFamily_eq_pushforward hm ha.1]
  exact injective_pushforward_nonprincipal (measureAtom_nullIdeal_prime hm ha).dual
    (measureAtom_nullUltrafilter_nonprincipal hm ha)
    (graph_isInjectionFrom ha.1 (fun _ _ _ _ he => he))

/-- **Source:** Jech, Chapter 10, atomic alternative leading to Theorem 10.1, p.126.
**Statement:** A nontrivial measure with an atom gives a nontrivial two-valued measure on the same carrier, whose full-measure family is exactly (10.5).
**Proof:** Apply the explicit zero-one measure construction to the atom's nonprincipal countably complete ultrafilter.
**Formalization:** Constructs the new measure graph and identifies its full-measure family exactly.
**Axiom note:** No additional Choice is required. -/
theorem twoValuedMeasure_of_atom {m S A : V} (hm : IsNontrivialMeasure m S)
    (ha : IsMeasureAtom m S A) :
    ∃ n, IsTwoValuedMeasure n S ∧ fullMeasureFamily n S = atomFullMeasureFamily m S A := by
  have hU := atomFullMeasureFamily_ultrafilter hm ha
  exact ⟨ultrafilterMeasure (atomFullMeasureFamily m S A) S,
    ultrafilterMeasure_twoValued hU (atomFullMeasureFamily_countablyComplete hm ha)
      (atomFullMeasureFamily_nonprincipal hm ha), fullMeasureFamily_ultrafilterMeasure hU⟩

end Jech.Chapter10
