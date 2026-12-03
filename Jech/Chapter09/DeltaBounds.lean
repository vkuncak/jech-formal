import Jech.Chapter09.DeltaSystems
import Jech.Chapter09.StationaryAlmostDisjoint
import Jech.Chapter05.CardinalArithmeticSmallSubsets
import Jech.Chapter05.AdvancedCardinalExercises

/-!
# Cardinal bounds for the generalized delta lemma

Theorem 9.19 assumes an infinite cardinal $\kappa$ satisfying
$\kappa^{<\kappa}=\kappa$. This hypothesis does two jobs.

First, it forces regularity. If $\operatorname{cf}(\kappa)<\kappa$,
König's cofinality inequality would make
$\kappa^{\operatorname{cf}(\kappa)}>\kappa$, while this power
is one of the terms bounded by $\kappa^{<\kappa}=\kappa$.
Thus $\operatorname{cf}(\kappa)=\kappa$.

Second, a set of size at most $\kappa$ has at most $\kappa$
subsets of size below $\kappa$. Inject the carrier into
$\kappa$ and transport the small subsets. Chapter 5 counted
the latter family exactly as $\kappa^{<\kappa}$, so the
assumption bounds the transported family. This is the bound
on possible roots in the later stationary thinning.

At $\kappa=\omega$, the power assumption holds because all
finite powers of an infinite cardinal are no larger than the
cardinal, and the first power supplies the reverse bound.
This will recover the finite-set delta lemma from the more
general construction and connect it to Exercise 9.10.

<details class="proof" markdown="1">
<summary>The two uses of the bounded-power assumption</summary>

The regularity argument compares the actual cofinality cardinal
with $\kappa$. If it were strictly below $\kappa$, its
power would lie inside the bounded-power supremum and would
also strictly exceed $\kappa$, an impossible ordinal cycle.

For small subsets of a carrier $A$ injecting into $\kappa$,
direct image under that injection preserves each subset's
cardinality and distinguishes different subsets. The resulting
family lies inside the actual small-subset carrier of $\kappa$.
Its already proved cardinality is exactly the bounded power,
which equals $\kappa$ by assumption. Composing the internal
injections gives the desired bound.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the hypothesis of Theorem 9.19, p.118, with Chapter 5's cofinality inequality.
**Statement:** An infinite cardinal whose bounded self-power equals itself is regular.
**Proof:** A smaller cofinality would supply a power strictly above the cardinal that is nevertheless included in the assumed bounded self-power.
**Formalization:** Uses actual ordinal comparison and the already proved internal cardinal-power/cofinality results; infinitude is explicit. -/
theorem selfPowerBelow_eq_implies_regular (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hpow : cardinalPowBelow hAC k k = k) : IsRegularCardinal k := by
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hne : k ≠ empty := ne_empty_of_mem (hω empty empty_mem_omega)
  have hcf := cofinality_isCardinal hlim hne
  refine ⟨hk, hω, ?_⟩
  rcases (hcf.ordinal.subset_iff hk.ordinal).mp (cofinality_le hlim hne) with he | hlt
  · exact he
  · have hle := cardinalPow_le_below hAC (k := k) hcf hlt
    rw [hpow] at hle
    exact (hk.ordinal.not_mem_self
      (hle k (cardinalPow_gt_of_cofinality_le hAC hk hω (CardinalLE.refl _)))).elim

/-- **Source:** Jech, Chapter 9, finite specialization of Theorem 9.19 and Exercise 9.10, pp.118,123.
**Statement:** The bounded self-power of omega equals omega under AC.
**Proof:** Every finite-exponent term is bounded by omega, while bounded continuum and hence bounded self-power contain omega.
**Formalization:** The supremum is over actual cardinal exponents, including the zero-exponent boundary. -/
theorem omega_selfPowerBelow (hAC : AxiomOfChoice V) :
    cardinalPowBelow hAC (omega : V) omega = omega := by
  apply Subset.antisymm
  · apply cardinalPowBelow_le hAC
    intro m _ hm
    exact cardinalPow_finite_exponent_le hAC omega_isCardinal (Subset.refl omega) hm
  · exact Subset.trans (ordinal_subset_continuumBelow hAC ordinal_omega)
      (continuumBelow_le_selfPowerBelow hAC (Subset.refl omega))

/-- **Source:** Jech, Chapter 9, counting possible roots in Theorem 9.19, p.118.
**Statement:** If the bounded self-power of an infinite cardinal is itself, the family of smaller subsets of any carrier injecting into that cardinal also injects into it.
**Proof:** Image under the carrier injection embeds the subset family into the small-subset family of the cardinal, whose size is the bounded self-power.
**Formalization:** The proof uses actual images, exact cardinality preservation, and an actual family-bijection graph. -/
theorem smallSubsets_cardinalLE_of_selfPowerBelow (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hpow : cardinalPowBelow hAC k k = k) (hA : CardinalLE A k) :
    CardinalLE (smallCardinalSubsets hAC A k) k := by
  obtain ⟨e, he⟩ := hA
  let S := smallCardinalSubsets hAC A k
  have hSA : S ⊆ˢ power A := sep_subset
  have hfamily := subsetFamily_image_equinumerous he hSA
  have himage : image (fun X => image (value e) X) S ⊆ˢ smallCardinalSubsets hAC k k := by
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hY
    have hx := (mem_smallCardinalSubsets hAC).mp hX
    refine (mem_smallCardinalSubsets hAC).mpr ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨x, hxm, rfl⟩ := mem_image.mp hy
      exact function_value_mem he.1 (hx.1 x hxm)
    · have hcard := cardinality_congr hAC (image_equinumerous_of_injection he hx.1)
      exact hcard ▸ hx.2
  have hc : cardinality hAC (smallCardinalSubsets hAC k k) = k :=
    (cardinality_smallCardinalSubsets hAC hk hω (CardinalLE.refl k)).trans hpow
  have hs : EquinumerousSets (smallCardinalSubsets hAC k k) k := by
    have h := cardinality_equinumerous hAC (smallCardinalSubsets hAC k k)
    rw [hc] at h
    exact h
  exact hfamily.cardinalLE.trans ((cardinalLE_of_subset himage).trans hs.cardinalLE)

/-- **Source:** Jech, Chapter 9, bounded root possibilities below the successor in Theorem 9.19, p.118.
**Statement:** Below the cardinal successor, the family of subsets of an initial ordinal interval of size below k has cardinality at most k under the bounded self-power hypothesis.
**Proof:** Hartogs supplies an injection of the initial interval into k, and the preceding small-subset bound applies.
**Formalization:** The carrier may have size smaller than k; no equality-of-cardinality premise is silently imposed. -/
theorem initialSmallSubsets_cardinalLE (hAC : AxiomOfChoice V) {k a : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hpow : cardinalPowBelow hAC k k = k) (ha : a ∈ˢ cardinalSuccessor k) :
    CardinalLE (smallCardinalSubsets hAC a k) k :=
  smallSubsets_cardinalLE_of_selfPowerBelow hAC hk hω hpow (mem_hartogs_iff.mp ha).2

end Jech.Chapter09
