import Jech.Chapter05.CardinalArithmeticExercises
import Jech.Chapter05.BoundedPowers
import Jech.Chapter02.ArithmeticExercises

/-!
# Products indexed by an ordinal sum

## An infinite cardinal index followed by omega

An ordinal index need not itself be a cardinal. In particular,
$\omega+\omega$ and $\omega_1+\omega$ have a final countable
tail, while their cardinalities are respectively $\aleph_0$ and
$\aleph_1$. Lemma 5.9 cannot simply be applied to either ordinal
as if it were an initial ordinal.

We prove a uniform statement that explains both exercises below.
For every infinite cardinal $\lambda$,

$$\prod_{\alpha<\lambda+\omega}\aleph_\alpha
  =\aleph_{\lambda+\omega}^{\lambda}.$$

There are two useful subproducts. The initial $\lambda$ coordinates
have size $p=\aleph_\lambda^\lambda$. The final countable tail
has size $q=\aleph_{\lambda+\omega}^{\aleph_0}$. The full
product bounds both. Every factor is at most
$\kappa=\aleph_{\lambda+\omega}$, and the index set has size
$\lambda$, giving the easy upper bound $\kappa^\lambda$.

<details class="proof" markdown="1">
<summary>Why the two subproducts supply the opposite bound</summary>

Write $\kappa_n=\aleph_{\lambda+n}$. Iterating the Hausdorff
formula through the finite successors shows
$\kappa_n^\lambda\leq\max(p,\kappa_n)$.
The tail product is $q=\prod_n\kappa_n$, so

$$\kappa^\lambda\leq q^\lambda
 =\prod_n\kappa_n^\lambda
 \leq\max(p,q)^{\aleph_0}.$$

Both $p$ and $q$ absorb a further countable exponent:
$(\aleph_\lambda^\lambda)^{\aleph_0}
=\aleph_\lambda^{\lambda\cdot\aleph_0}=p$, and
$(\kappa^{\aleph_0})^{\aleph_0}=q$.
Their maximum therefore also absorbs that exponent. The displayed
upper bound is at most the full product, since both subproducts
inject into it by filling the remaining coordinates with a fixed
tuple. This proves the required opposite inequality.

The index comparison is also explicit: the ordinal-sum isomorphism
identifies $\lambda+\omega$ with a tagged disjoint sum, whose
cardinality is $\lambda$. Every subproduct embedding, relabeling,
and cardinal-power comparison thus uses an actual internal graph.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem add_omega_equinumerous {l : V} (hl : IsCardinal l)
    (hω : (omega : V) ⊆ˢ l) : EquinumerousSets (ordinalAdd l omega) l := by
  have he : EquinumerousSets (cardinalSumCarrier l omega) (ordinalAdd l omega) :=
    ⟨ordinalSumMap l omega, (ordinalSumMap_isomorphism hl.ordinal ordinal_omega).1⟩
  have h := (infinite_cardinal_sum_product hl omega_isCardinal hω (Subset.refl omega)).1
  rw [ordinalMax_eq_left hω] at h
  exact he.symm.trans h

private theorem aleph_tail_product (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    indexedCardinalProduct hAC omega (graph omega (fun n => aleph (ordinalAdd a n))) =
      cardinalPow hAC (aleph (ordinalAdd a omega)) omega := by
  have hnormal := aleph_normal.comp (ordinalAdd_normal ha)
  have h := indexedCardinalProduct_nondecreasing hAC omega_isCardinal (Subset.refl omega)
    (F := graph omega (fun n => aleph (ordinalAdd a n)))
    (fun n hn => (value_graph_on omega _ hn).symm ▸
      aleph_cardinal (ordinal_add ha (ordinal_natural hn)))
    (fun n hn => (value_graph_on omega _ hn).symm ▸
      aleph_ne_zero (ordinal_add ha (ordinal_natural hn))) (by
      intro n hn m hm hnm
      rw [value_graph_on omega _ hn, value_graph_on omega _ hm]
      exact hnormal.monotone (ordinal_natural hn) (ordinal_natural hm)
        ((ordinal_natural hm).subset_of_mem hnm))
  rw [indexedUnion_graph, ← hnormal.continuous omega limit_omega omega_ne_zero] at h
  exact h

private theorem cardinalPow_absorb_omega (hAC : AxiomOfChoice V) (A : V) {l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    cardinalPow hAC (cardinalPow hAC A l) omega = cardinalPow hAC A l := by
  rw [cardinalPow_power]
  have h := (infinite_cardinalAdd_cardinalMul hAC hl omega_isCardinal hω (Subset.refl omega)).2
  rw [ordinalMax_eq_left hω] at h
  rw [h]

private theorem finite_tail_power_bound (hAC : AxiomOfChoice V) {l n : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) (hn : n ∈ˢ (omega : V)) :
    cardinalPow hAC (aleph (ordinalAdd l n)) l ⊆ˢ
      ordinalMax (cardinalPow hAC (aleph l) l) (aleph (ordinalAdd l n)) := by
  have hln : l ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  apply natural_induction (fun n => cardinalPow hAC (aleph (ordinalAdd l n)) l ⊆ˢ
      ordinalMax (cardinalPow hAC (aleph l) l) (aleph (ordinalAdd l n))) _ _ hn
  · rw [ordinalAdd_zero]
    exact fun _ hx => mem_binUnion.mpr (Or.inl hx)
  · intro m hm ih
    let a := ordinalAdd l m
    have ha : IsOrdinal a := ordinal_add hl.ordinal (ordinal_natural hm)
    have hk := aleph_cardinal ha
    have hωk := omega_subset_aleph ha
    have hp : IsCardinal (cardinalPow hAC (aleph a) l) := cardinality_isCardinal hAC _
    have hkp := cardinal_base_le_power hAC hk hln
    have hks : aleph a ⊆ˢ cardinalSuccessor (aleph a) :=
      (cardinalSuccessor_isCardinal (aleph a)).ordinal.subset_of_mem (cardinalSuccessor_gt hk.ordinal)
    rw [ordinalAdd_succ l (ordinal_natural hm), aleph_succ ha,
      hausdorff_cardinalPower hAC hk hl hωk hω,
      (infinite_cardinalAdd_cardinalMul hAC hp (cardinalSuccessor_isCardinal (aleph a))
        (Subset.trans hωk hkp) (Subset.trans hωk hks)).2]
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · rcases mem_binUnion.mp (ih x hx) with hx | hx
      · exact mem_binUnion.mpr (Or.inl hx)
      · exact mem_binUnion.mpr (Or.inr (hks x hx))
    · exact mem_binUnion.mpr (Or.inr hx)

/-- **Source:** Jech, Chapter 5, common argument for Exercises 5.13 and 5.16, p.60.
**Statement:** For any infinite cardinal l, the aleph product indexed by l plus omega is aleph at that ordinal index raised to l.
**Proof:** Bound the full product by the constant power, retain its initial and tail subproducts, and apply the finite Hausdorff bounds to the tail raised to l.
**Formalization:** Distinguishes the ordinal index l plus omega from its cardinality l and supplies actual coordinate embeddings. -/
theorem indexedCardinalProduct_aleph_add_omega (hAC : AxiomOfChoice V) {l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    indexedCardinalProduct hAC (ordinalAdd l omega) (graph (ordinalAdd l omega) aleph) =
      cardinalPow hAC (aleph (ordinalAdd l omega)) l := by
  let J := ordinalAdd l omega
  let F := graph J aleph
  let K := aleph J
  let p := cardinalPow hAC (aleph l) l
  let q := cardinalPow hAC K omega
  let M := ordinalMax p q
  let t := indexedCardinalProduct hAC J F
  have hJ : IsOrdinal J := ordinal_add hl.ordinal ordinal_omega
  have hK : IsCardinal K := aleph_cardinal hJ
  have hp : IsCardinal p := cardinality_isCardinal hAC _
  have hq : IsCardinal q := cardinality_isCardinal hAC _
  have hKq : K ⊆ˢ q := cardinal_base_le_power hAC hK omega_ne_zero
  have hFne : ∀ i, i ∈ˢ J → value F i ≠ empty := by
    intro i hi
    change value (graph J aleph) i ≠ empty
    rw [value_graph_on J _ hi]
    exact aleph_ne_zero (hJ.mem hi)
  have htail : indexedCardinalProduct hAC omega
      (graph omega (fun n => aleph (ordinalAdd l n))) = q := aleph_tail_product hAC hl.ordinal
  have hpt : p ⊆ˢ t := by
    have he : IsInjectionFrom (graph l (fun i => i)) l J := graph_isInjectionFrom
      (fun _ hi => ordinalAdd_left_subset hl.ordinal ordinal_omega _ hi)
      (fun _ _ _ _ he => he)
    have heq : indexedProduct l (graph l (fun i => value F (value (graph l (fun j => j)) i))) =
        indexedProduct l (graph l aleph) := by
      apply indexedProduct_eq_of_values
      intro i hi
      rw [value_graph_on l _ hi, value_graph_on l _ hi, value_graph_on l _ hi]
      change value (graph J aleph) i = aleph i
      exact value_graph_on J _ (ordinalAdd_left_subset hl.ordinal ordinal_omega _ hi)
    have h := (cardinality_le_iff hAC).mpr (indexedProduct_pullback_le hAC he hFne)
    rw [heq] at h
    change indexedCardinalProduct hAC l (graph l aleph) ⊆ˢ t at h
    rwa [indexedCardinalProduct_aleph hAC hl hω] at h
  have hqt : q ⊆ˢ t := by
    have he : IsInjectionFrom (graph omega (ordinalAdd l)) omega J := graph_isInjectionFrom
      (fun _ hn => ordinalAdd_strictMono hl.ordinal ordinal_omega hn)
      (fun _ _ hn hm he => ordinalAdd_left_cancel hl.ordinal (ordinal_natural hn) (ordinal_natural hm) he)
    have heq : indexedProduct omega
        (graph omega (fun n => value F (value (graph omega (ordinalAdd l)) n))) =
        indexedProduct omega (graph omega (fun n => aleph (ordinalAdd l n))) := by
      apply indexedProduct_eq_of_values
      intro n hn
      rw [value_graph_on omega _ hn, value_graph_on omega _ hn, value_graph_on omega _ hn]
      change value (graph J aleph) (ordinalAdd l n) = aleph (ordinalAdd l n)
      exact value_graph_on J _ (ordinalAdd_strictMono hl.ordinal ordinal_omega hn)
    have h := (cardinality_le_iff hAC).mpr (indexedProduct_pullback_le hAC he hFne)
    rw [heq] at h
    change indexedCardinalProduct hAC omega
      (graph omega (fun n => aleph (ordinalAdd l n))) ⊆ˢ t at h
    rwa [htail] at h
  have hMt : M ⊆ˢ t := fun _ hx => (mem_binUnion.mp hx).elim (hpt _) (hqt _)
  have hstable : cardinalPow hAC M omega = M := by
    rcases ordinalMax_eq_either hp.ordinal hq.ordinal with he | he
    · change cardinalPow hAC (ordinalMax p q) omega = ordinalMax p q
      rw [he]
      exact cardinalPow_absorb_omega hAC (aleph l) hl hω
    · change cardinalPow hAC (ordinalMax p q) omega = ordinalMax p q
      rw [he]
      exact cardinalPow_absorb_omega hAC K omega_isCardinal (Subset.refl omega)
  have hfibre : ∀ n, n ∈ˢ (omega : V) →
      cardinalPow hAC (aleph (ordinalAdd l n)) l ⊆ˢ M := by
    intro n hn x hx
    rcases mem_binUnion.mp (finite_tail_power_bound hAC hl hω hn x hx) with hx | hx
    · exact mem_binUnion.mpr (Or.inl hx)
    · have hkK : aleph (ordinalAdd l n) ⊆ˢ K :=
        hK.ordinal.subset_of_mem (aleph_strict (ordinal_add hl.ordinal (ordinal_natural hn)) hJ
          (ordinalAdd_strictMono hl.ordinal ordinal_omega hn))
      exact mem_binUnion.mpr (Or.inr (hKq _ (hkK _ hx)))
  have hqpower : cardinalPow hAC q l ⊆ˢ M := by
    rw [← htail, cardinalPow_indexedProduct]
    have h := (cardinality_le_iff hAC).mpr (indexedProduct_cardinalLE hAC
      (I := omega)
      (F := graph omega (fun n => cardinalPow hAC
        (value (graph omega (fun m => aleph (ordinalAdd l m))) n) l))
      (G := graph omega (fun _ => M)) (by
        intro n hn
        rw [value_graph_on omega _ hn, value_graph_on omega _ hn, value_graph_on omega _ hn]
        exact cardinalLE_of_subset (hfibre n hn)))
    rw [indexedProduct_constant] at h
    change _ ⊆ˢ cardinalPow hAC M omega at h
    rwa [hstable] at h
  apply Subset.antisymm
  · have h := (cardinality_le_iff hAC).mpr (indexedProduct_cardinalLE hAC
      (I := J) (F := F) (G := graph J (fun _ => K)) (by
        intro i hi
        change CardinalLE (value (graph J aleph) i) (value (graph J (fun _ => K)) i)
        rw [value_graph_on J _ hi, value_graph_on J _ hi]
        exact cardinalLE_of_subset (hK.ordinal.subset_of_mem (aleph_strict (hJ.mem hi) hJ hi))))
    rw [indexedProduct_constant] at h
    change t ⊆ˢ cardinalPow hAC K J at h
    rwa [cardinalPow_congr hAC (EquinumerousSets.refl K) (add_omega_equinumerous hl hω)] at h
  · exact Subset.trans (cardinalPow_mono_base hAC l (cardinalLE_of_subset hKq))
      (Subset.trans hqpower hMt)

/-!
## Exercise 5.13: two consecutive countable blocks

**Statement.** Prove

$$\prod_{\alpha<\omega+\omega}\aleph_\alpha
  =\aleph_{\omega+\omega}^{\aleph_0}.$$

<details class="proof" markdown="1">
<summary>Solution</summary>

Use the preceding result at $\lambda=\omega$. Although the
ordinal index is larger than $\omega$, it is still countable.
The cofinal second block supplies the power at its supremum, and
the first block does not increase that final cardinality.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.13, p.60.
**Statement:** The aleph product over omega plus omega equals aleph at that index raised to omega.
**Proof:** Specialize the infinite-cardinal-plus-omega formula to omega.
**Formalization:** The index uses ordinal addition; the displayed power uses cardinal exponentiation. -/
theorem exercise_5_13 (hAC : AxiomOfChoice V) :
    indexedCardinalProduct hAC (ordinalAdd omega omega) (graph (ordinalAdd omega omega) aleph) =
      cardinalPow hAC (aleph (ordinalAdd omega omega)) omega :=
  indexedCardinalProduct_aleph_add_omega hAC omega_isCardinal (Subset.refl omega)

/-!
## Exercise 5.16: an uncountable block with a countable tail

**Statement.** Prove

$$\prod_{\alpha<\omega_1+\omega}\aleph_\alpha
  =\aleph_{\omega_1+\omega}^{\aleph_1}.$$

The countable tail controls the supremum of the factors, but the
exponent here is the cardinality of the whole index set, namely
$\aleph_1$. This is why replacing the exponent by the cofinality
of the index would give an unjustified simplification.

<details class="proof" markdown="1">
<summary>Solution</summary>

Take $\lambda=\omega_1=\aleph_1$ in the general result.
Its proof follows the source hint: raise the tail product to
$\aleph_1$, distribute that exponent across the product, and
use the finite iterations of the Hausdorff formula to bound the
new factors by the initial-block power and the old tail factors.
Both resulting powers absorb a further countable exponent.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.16 and its hint, p.60.
**Statement:** The aleph product over omega one plus omega equals the aleph at that index raised to aleph one.
**Proof:** Apply the general product formula to the first uncountable cardinal, using the checked Hausdorff calculation in its proof.
**Formalization:** Omega one is the actual cardinal ordinal aleph one, and every tuple and comparison remains internal. -/
theorem exercise_5_16 (hAC : AxiomOfChoice V) :
    indexedCardinalProduct hAC (ordinalAdd (aleph (vnat 1)) omega)
      (graph (ordinalAdd (aleph (vnat 1)) omega) aleph) =
      cardinalPow hAC (aleph (ordinalAdd (aleph (vnat 1)) omega)) (aleph (vnat 1)) :=
  indexedCardinalProduct_aleph_add_omega hAC (aleph_cardinal (ordinal_natural (vnat_mem_omega 1)))
    (omega_subset_aleph (ordinal_natural (vnat_mem_omega 1)))

end Jech.Chapter05
