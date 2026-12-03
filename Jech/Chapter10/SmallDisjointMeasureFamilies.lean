import Jech.Chapter10.MeasureSaturation
import Jech.Chapter10.CountableMeasureFamilies
import Jech.Chapter10.IndexedSumSupport

/-!
# From complete null ideals to small-family additivity

We can now prove the central argument of Lemma 10.6 in its
actual-family form. Suppose the null ideal of a nontrivial measure
is $\kappa$-complete, and $W$ is a pairwise disjoint family of
subsets with $|W|<\kappa$. Split it into its positive members $P$
and its null members $N$.

The positive family is at most countable by sigma-saturation.
Countable additivity, in the family form just established, gives

$$\mu\!\left(\bigcup P\right)=\sum_{A\in P}\mu(A).$$

The null family has size less than $\kappa$, since it is a subset
of $W$. Completeness of the null ideal makes its union null. Adding
that union does not change measure, so $\bigcup W$ and $\bigcup P$
have equal measure. Finally the two indexed sums over $W$ and $P$
are equal because the removed terms are zero. Combining these
equalities proves

$$\mu\!\left(\bigcup W\right)=\sum_{A\in W}\mu(A).$$

The next step translates this family equality into the source's
ordinal-indexed formulation (10.11), taking care that an indexed
disjoint family may repeat the empty set. Positive members cannot
be repeated, and zero terms can be discarded, so that translation
will preserve the exact sum.

The decomposition itself only needs the positive subfamily to be
at most countable. We state that form separately: for a two-valued
measure the positive subfamily has at most one member, so the
same argument will work without Countable Choice.

<details class="proof" markdown="1">
<summary>Proof of additivity for a small disjoint family</summary>

Use Separation to form the nonzero support of the measure graph
on $W$ and its complement in $W$. Nonnegativity makes each support
member positive. The proved disjoint-positive-family theorem makes
the support at most countable under Countable Choice. Each member
of the complementary family is null, and its injection into $W$
preserves the strict cardinal bound. The null ideal's small-union
law therefore makes the complementary union null.

An elementwise union calculation splits the original union into
the positive union and the null union. The previously proved
null-union invariance of outer measure identifies the first two
measure values. Countable family additivity computes the positive
union's measure, and restriction to the positive support computes
the original indexed sum. All sets, unions and sums used in these
equalities are the existing internal constructions.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem family_union_inside {W S : V} (hW : W ⊆ˢ power S) : sUnion W ⊆ˢ S := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  exact mem_power.mp (hW A hA) x hxA

/-- **Source:** Jech, Chapter 10, the positive/null decomposition in Lemma 10.6, p.129.
**Statement:** A nontrivial measure with kappa-complete null ideal is additive on a small disjoint family whose positive support is at most countable.
**Proof:** Apply countable additivity to the positive subfamily, null completeness to the remaining union, and deletion of zero terms to the sum.
**Formalization:** Isolates the exact countability input needed by the decomposition.
**Axiom note:** No additional Choice, cardinalhood or regularity of the bound is needed once the support countability is supplied. -/
theorem nullIdeal_complete_family_add_of_countable_support {m S k W : V}
    (hm : IsNontrivialMeasure m S) (hI : IsKappaCompleteIdealOn (measureNullIdeal m S) S k)
    (hW : W ⊆ˢ power S) (hsmall : CardinalLT W k) (hd : PairwiseDisjoint W)
    (hPcount : AtMostCountable (nonzeroIndices m W)) :
    value m (sUnion W) = ennIndexedSum m W := by
  classical
  let P := nonzeroIndices m W
  let N := diff W P
  have hPW : P ⊆ˢ W := sep_subset
  have hNW : N ⊆ˢ W := sep_subset
  have hPpower : P ⊆ˢ power S := Subset.trans hPW hW
  have hdP : PairwiseDisjoint P :=
    fun A B hA hB hne => hd A B (hPW A hA) (hPW B hB) hne
  have hNI : N ⊆ˢ measureNullIdeal m S := by
    intro A hA
    have hparts := mem_diff.mp hA
    refine mem_measureNullIdeal.mpr ⟨mem_power.mp (hW A hparts.1), ?_⟩
    apply Classical.byContradiction
    intro hn
    exact hparts.2 (mem_nonzeroIndices.mpr ⟨hparts.1, hn⟩)
  have hNsmall : CardinalLT N k := by
    apply cardinalLT_iff.mpr
    refine ⟨(cardinalLE_of_subset hNW).trans hsmall.1, ?_⟩
    intro hrev
    exact (cardinalLT_iff.mp hsmall).2 (hrev.trans (cardinalLE_of_subset hNW))
  have hnull := mem_measureNullIdeal.mp (hI.small_union_mem hNI hNsmall)
  have hsplit : binUnion (sUnion P) (sUnion N) = sUnion W := by
    apply ext
    intro x
    constructor
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
        exact mem_sUnion.mpr ⟨A, hPW A hA, hxA⟩
      · obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
        exact mem_sUnion.mpr ⟨A, hNW A hA, hxA⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      by_cases hAP : A ∈ˢ P
      · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨A, hAP, hxA⟩))
      · exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr
          ⟨A, mem_diff.mpr ⟨hA, hAP⟩, hxA⟩))
  have hsame := (total_measure_isOuterMeasure hm.toIsMeasureOn).union_null
    (family_union_inside hPpower) hnull.1 hnull.2
  rw [hsplit] at hsame
  calc
    value m (sUnion W) = value m (sUnion P) := hsame
    _ = ennIndexedSum m P := measure_countable_family_add hm.toIsMeasureOn hPcount hPpower hdP
    _ = ennIndexedSum m W :=
      (ennIndexedSum_support (fun A hA => function_value_mem hm.function (hW A hA))).symm

/-- **Source:** Jech, Chapter 10, the actual-family form of Lemma 10.6, p.129.
**Statement:** A nontrivial measure with kappa-complete null ideal is additive on every disjoint family of size less than kappa under Countable Choice.
**Proof:** Countability of the disjoint positive support supplies the input to the positive/null decomposition theorem.
**Formalization:** This is the family equality used to derive the exact ordinal-indexed law.
**Axiom note:** CountableChoice is used only to count the positive support. -/
theorem kappaCompleteNullIdeal_family_add (hCC : CountableChoice V) {m S k W : V}
    (hm : IsNontrivialMeasure m S) (hI : IsKappaCompleteIdealOn (measureNullIdeal m S) S k)
    (hW : W ⊆ˢ power S) (hsmall : CardinalLT W k) (hd : PairwiseDisjoint W) :
    value m (sUnion W) = ennIndexedSum m W := by
  apply nullIdeal_complete_family_add_of_countable_support hm hI hW hsmall hd
  apply probability_disjoint_positive_countable hCC hm.probability (Subset.trans sep_subset hW)
    (fun A B hA hB hne => hd A B (mem_nonzeroIndices.mp hA).1 (mem_nonzeroIndices.mp hB).1 hne)
  intro A hA
  refine ⟨(probability_value_bounds hm.probability (hW A (mem_nonzeroIndices.mp hA).1)).1, ?_⟩
  intro he
  exact (mem_nonzeroIndices.mp hA).2 he.symm

end Jech.Chapter10
