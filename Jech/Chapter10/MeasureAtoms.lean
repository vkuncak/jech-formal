import Jech.Chapter10.MeasureRestrictions

/-!
# Atoms and positive splittings

## A piece that cannot divide its mass

An **atom** of a measure $\mu$ is a subset $A$ of positive
measure such that every $X\subseteq A$ has either measure zero
or measure $\mu(A)$. The definition concerns mass, not the
number of points. In particular, an atom of a nontrivial measure
cannot be a singleton, since every singleton is null.

A measure is **atomless** when it has no atoms. This has a
useful concrete meaning: every positive set can be split into
two disjoint positive pieces. If $A$ is not an atom, some
$C\subseteq A$ has measure different both from zero and from
$\mu(A)$. Its measure is positive, and the remainder
$A\setminus C$ is positive as well. A null remainder would
force $\mu(C)=\mu(A)$, contradicting the choice of $C$.

Conversely, a positive splitting of a proposed atom would give
a positive subpart with a positive remainder. The atom property
would assign that subpart the whole mass, forcing the remainder
to be null. Thus absence of atoms and positive splitting are
equivalent conditions on the actual measure graph.

This dichotomy begins Ulam's proof. An atom will give a
two-valued measure by concentrating on the atom. In the absence
of atoms, repeated splitting will produce the tree of positive
pieces used in Lemma 10.9. The latter construction must keep
track of all stages and branches; the splitting theorem here
provides its local step.

<details class="proof" markdown="1">
<summary>Proof of the splitting equivalence</summary>

Negating the atom condition for a positive $A$ gives a subset
$C$ whose value is neither endpoint. Nonnegativity makes its
nonzero value positive. Finite additivity identifies the mass
of the disjoint remainder. The previously proved equal-mass
criterion shows that this remainder cannot have value zero.
The two actual sets $C$ and $A\setminus C$ are disjoint and
have union exactly $A$.

For the converse, take positive pieces $C,D\subseteq A$ in a
proposed atom. Its atom condition forces $\mu(C)=\mu(A)$,
so $A\setminus C$ is null. Disjointness puts $D$ inside that
null remainder, making $D$ null as well. This contradicts its
strictly positive measure. No simultaneous choice of pieces is
made in either implication.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, measure atoms before (10.5), p.126.
**Definition:** An atom is a positive carrier subset whose every subpart has zero or the whole atom's mass.
**Rationale:** It has no division into two positive measure pieces.
**Formalization:** Positive mass is strict order of the actual internal real cuts; singleton and point assumptions are not substituted. -/
def IsMeasureAtom (m S A : V) : Prop :=
  A ⊆ˢ S ∧ RealLT realZero (value m A) ∧
    ∀ X, X ⊆ˢ A → value m X = realZero ∨ value m X = value m A

/-- **Source:** Jech, Chapter 10, atomless measures after (10.5), p.126.
**Definition:** An atomless measure is a nontrivial total probability measure with no atoms.
**Rationale:** Every positive portion remains divisible in measure.
**Formalization:** Retains the full-domain, countable-additivity and null-singleton conditions of the chapter. -/
structure IsAtomlessMeasure (m S : V) : Prop extends IsNontrivialMeasure m S where
  /-- No carrier subset satisfies the positive atom condition. -/
  no_atom : ∀ A, ¬ IsMeasureAtom m S A

/-- **Source:** Jech, Chapter 10, positive splitting after (10.5), p.126.
**Statement:** A positive non-atom has two actual disjoint positive subparts whose union is the original set.
**Proof:** A failure of the atom condition gives a subpart of neither zero nor full mass; its complement inside the original set is positive by finite cancellation.
**Formalization:** Returns both internal subsets, their exact disjoint-union identity and strict real positivity.
**Axiom note:** No additional Choice is required. -/
theorem measure_nonatom_positive_split {m S A : V} (hm : IsNontrivialMeasure m S)
    (hA : A ⊆ˢ S) (hpos : RealLT realZero (value m A)) (hnot : ¬ IsMeasureAtom m S A) :
    ∃ C D, C ⊆ˢ A ∧ D ⊆ˢ A ∧ DisjointSets C D ∧ binUnion C D = A ∧
      RealLT realZero (value m C) ∧ RealLT realZero (value m D) := by
  classical
  have hex : ∃ C, C ⊆ˢ A ∧ value m C ≠ realZero ∧ value m C ≠ value m A := by
    apply Classical.byContradiction
    intro hn
    apply hnot
    refine ⟨hA, hpos, ?_⟩
    intro C hC
    by_cases hz : value m C = realZero
    · exact Or.inl hz
    · exact Or.inr (Classical.byContradiction (fun hne => hn ⟨C, hC, hz, hne⟩))
  obtain ⟨C, hC, hc0, hca⟩ := hex
  have hdS : diff A C ⊆ˢ S := Subset.trans sep_subset hA
  refine ⟨C, diff A C, hC, sep_subset, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx hd => (mem_diff.mp hd).2 hx
  · apply ext
    intro x
    constructor
    · intro hx
      exact (mem_binUnion.mp hx).elim (hC x) (fun h => (mem_diff.mp h).1)
    · intro hx
      by_cases hc : x ∈ˢ C
      · exact mem_binUnion.mpr (Or.inl hc)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hc⟩))
  · exact ⟨(probability_value_bounds hm.probability (mem_power.mpr (Subset.trans hC hA))).1,
      fun he => hc0 he.symm⟩
  · refine ⟨(probability_value_bounds hm.probability (mem_power.mpr hdS)).1, ?_⟩
    intro he
    exact hca ((probability_same_mass_iff_null_remainder hm.probability hA hC).mpr he.symm)

/-- **Source:** Jech, Chapter 10, positive-splitting characterization of atomlessness, p.126.
**Statement:** A nontrivial measure is atomless exactly when every positive carrier subset admits a disjoint splitting into two positive parts.
**Proof:** Apply the local splitting construction in one direction; an atom's positive subpart has full mass and hence a null remainder in the other.
**Formalization:** The splitting property includes exact carrier bounds, disjointness and equality of the union. -/
theorem atomlessMeasure_iff_positive_splits {m S : V} (hm : IsNontrivialMeasure m S) :
    IsAtomlessMeasure m S ↔
      ∀ A, A ⊆ˢ S → RealLT realZero (value m A) →
        ∃ C D, C ⊆ˢ A ∧ D ⊆ˢ A ∧ DisjointSets C D ∧ binUnion C D = A ∧
          RealLT realZero (value m C) ∧ RealLT realZero (value m D) := by
  constructor
  · intro ha A hA hp
    exact measure_nonatom_positive_split hm hA hp (ha.no_atom A)
  · intro hs
    refine ⟨hm, ?_⟩
    intro A ha
    obtain ⟨C, D, hC, hD, hdis, _hu, hcpos, hdpos⟩ := hs A ha.1 ha.2.1
    rcases ha.2.2 C hC with hc0 | hca
    · exact hcpos.2 hc0.symm
    · have hnull := (probability_same_mass_iff_null_remainder hm.probability ha.1 hC).mp hca
      have hDdiff : D ⊆ˢ diff A C :=
        fun x hx => mem_diff.mpr ⟨hD x hx, fun hc => hdis x hc hx⟩
      have hz := ((total_measure_isOuterMeasure hm.toIsMeasureOn).null_subset
        (Subset.trans sep_subset ha.1) hnull hDdiff).2
      exact hdpos.2 hz.symm

end Jech.Chapter10
