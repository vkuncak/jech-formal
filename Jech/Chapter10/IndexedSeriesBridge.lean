import Jech.Chapter10.IndexedNonnegativeSums
import Jech.Chapter04.NonnegativeSeries
import Jech.Chapter04.CompactCovers
import Jech.Chapter04.OrdinalNonnegativeSeriesBridge

/-!
# Arbitrary sums agree with the earlier nonnegative series

The measure interface in Chapter 4 expresses countable additivity
using a series indexed by $\omega$. Equation (10.10) instead takes
the supremum over all finite subsets of an arbitrary index set.
Before using that equation in the measure laws, we must show that
the two constructions agree when the index set is $\omega$.

For a natural ordinal $n$, its members are exactly the indices
before $n$. The finite sum on this internal set is therefore the
earlier $n$th partial sum. Every such initial segment is a finite
subset of $\omega$, giving one comparison of suprema. For the
other comparison, every finite subset of $\omega$ is contained in
some natural initial segment. Nonnegativity bounds its subsum by
that segment's partial sum. Thus the two families have the same
supremum, including when it is infinite.

This is an equality of the actual constructed values. It permits
the established countable-additivity theorem to be used with the
new indexed-sum notation without a second notion of convergence.

<details class="proof" markdown="1">
<summary>Proof of the finite-initial-segment and series identities</summary>

Use natural induction for the finite identity. Both empty sums
are zero. A natural successor adjoins exactly one new member, the
previous natural ordinal, which is not a member of itself. The
finite-adjunction formula and the series successor formula add the
same value; commutativity aligns their order of addition.

For the supremum identity, a finite subset of $\omega$ has a natural
upper bound by the earlier finite-index theorem. The finite-sum
monotonicity theorem puts its value below the corresponding partial
sum and hence below the series. Conversely, each partial sum is the
finite subsum on its own natural initial segment, so it lies below
the arbitrary indexed sum. The two supremum characterizations give
equality. No additional Choice is needed.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the finite/series compatibility needed for (10.10)–(10.11), p.129.
**Statement:** Summing over a natural ordinal gives exactly the corresponding previously defined partial sum.
**Proof:** Natural induction identifies empty sums and the two one-term adjunction recurrences.
**Formalization:** The finite index set is the internal natural ordinal itself. -/
theorem ennFiniteSum_ordinal_natural {f n : V} (hn : n ∈ˢ (omega : V)) :
    ennFiniteSum f n = ennOrdinalPartialSum f n := by
  apply natural_induction (fun n => ennFiniteSum f n = ennOrdinalPartialSum f n) _ _ hn
  · rw [ennFiniteSum_ordinal_empty, ennOrdinalPartialSum_zero]
  · intro m hm ih
    rw [ennOrdinalPartialSum_succ f hm]
    change ennFiniteSum f (binUnion m (sing m)) = _
    rw [ennFiniteSum_ordinal_adjoin (natural_finiteSet hm) (natural_not_mem_self hm), ih,
      ennOrdinalAdd_comm]

/-- **Source:** Jech, Chapter 10, countable-sum meaning of (10.10), p.129; Chapter 4, nonnegative series.
**Statement:** On omega, the arbitrary indexed sum equals the established nonnegative series.
**Proof:** Initial segments are finite subsets, and every finite subset is contained in an initial segment; compare the two suprema.
**Formalization:** An exact equality connects the newly constructed value with the value used by countable measure additivity.
**Axiom note:** No additional Choice or finite-total hypothesis is required. -/
theorem ennIndexedSum_eq_ordinalSeries {f : V} (hf : IsFunctionFrom f omega ennOrdinalSet) :
    ennIndexedSum f omega = ennOrdinalSum f := by
  apply Subset.antisymm
  · apply (ennIndexedSum_ordinal_subset_iff (ennOrdinalSum_mem hf)).mpr
    intro E hEω hE
    obtain ⟨n, hn, hEn⟩ := finite_naturals_bounded hE hEω
    have hcompare := ennFiniteSum_ordinal_mono (natural_finiteSet hn) hEn
      (fun i hi => function_value_mem hf (omega_transitive n i hn hi))
    rw [ennFiniteSum_ordinal_natural hn] at hcompare
    exact Subset.trans hcompare (ennOrdinalPartialSum_subset_sum hn)
  · apply (ennOrdinalSum_subset_iff (ennIndexedSum_ordinal_mem (fun i hi => function_value_mem hf hi))).mpr
    intro n hn
    rw [← ennFiniteSum_ordinal_natural hn]
    exact ennFiniteSum_subset_indexedSum (natural_finiteSet hn)
      (fun i hi => omega_transitive n i hn hi)


/-- **Source:** Jech, Chapter 10, finite subsums in (10.10), p.129.
**Statement:** The finite sum at a natural index agrees with the earlier partial sum.
**Proof:** Compare the two partial-sum graphs at that index.
**Formalization:** The original series API is retained. -/
theorem ennFiniteSum_natural {f n : V} (hn : n ∈ˢ (omega : V)) :
    ennFiniteSum f n = ennPartialSum f n :=
  (ennFiniteSum_ordinal_natural hn).trans (ennOrdinalPartialSum_eq f n)

/-- **Source:** Jech, Chapter 10, countable-sum meaning of (10.10), p.129.
**Statement:** On omega the arbitrary sum agrees with the earlier nonnegative series.
**Proof:** Apply the ordinal series identification and compare the two series values.
**Formalization:** Gives the exact compatibility theorem for countable measure additivity. -/
theorem ennIndexedSum_eq_series {f : V} (hf : IsFunctionFrom f omega ennrealSet) :
    ennIndexedSum f omega = ennSum f :=
  (ennIndexedSum_eq_ordinalSeries ((ennOrdinalSet_eq (V := V)).symm ▸ hf)).trans (ennOrdinalSum_eq f)

end Jech.Chapter10
