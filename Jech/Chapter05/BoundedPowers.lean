import Jech.Chapter05.ContinuumFunction
import Jech.Chapter05.CardinalArithmeticSubsets

/-!
# Powers with bounded ranges

## A short function cannot be cofinal

If $\kappa$ is an infinite cardinal and
$\lambda<\operatorname{cf}\kappa$, every function from $\lambda$
to $\kappa$ has bounded range. This is the decisive observation in
the small-exponent case of Theorem 5.15 and in the Hausdorff formula.
It is an exact statement about the underlying sets of functions:

$$ {}^\lambda\kappa
   =\bigcup_{\alpha<\kappa}{}^\lambda\alpha. $$

An individual function belongs to some smaller function set, although
different functions can require different bounds. We can therefore
estimate the large function set by a union of $\kappa$ many smaller
ones. Counting this union requires the union bound proved under AC;
the bounded-range assertion itself does not require AC.

<details class="proof" markdown="1">
<summary>The exact function-set equality</summary>

Chapter 3 says that the range supremum of a function with such a short
domain is an ordinal $\gamma<\kappa$. Every range value is at most
$\gamma$, hence is below $\gamma+1$. An infinite cardinal is a
limit ordinal, so $\gamma+1<\kappa$. The same function graph thus
belongs to ${}^\lambda(\gamma+1)$. Conversely, a function into any
$\alpha<\kappa$ is already a function into $\kappa$ by inclusion.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, bounded-range argument, pp.55,57.
**Statement:** Increasing the codomain includes the corresponding sets of function graphs.
**Proof:** The graph's range inclusion composes with the new codomain inclusion.
**Formalization:** The graph itself, its values, and its domain are unchanged. -/
theorem functionSet_mono_codomain {A B C : V} (hBC : B ⊆ˢ C) :
    functionSet A B ⊆ˢ functionSet A C := by
  intro f hf
  have h := mem_functionSet.mp hf
  exact mem_functionSet.mpr ⟨h.1, h.2.1, Subset.trans h.2.2 hBC⟩

/-- **Source:** Jech, Chapter 5, bounded functions in the proofs of Theorem 5.15(iii) and equation (5.22), pp.55,57.
**Statement:** Functions from an ordinal below cofinality into a positive limit ordinal form the union of the smaller-codomain function sets.
**Proof:** Bound the range supremum and use its successor as a strict codomain bound; inclusion proves the reverse direction.
**Formalization:** An exact equality of internal function-set carriers, proved without an AC premise. -/
theorem bounded_functionSet_union {k l : V} (hk : IsLimitOrdinal k) (hkn : k ≠ empty)
    (hl : l ∈ˢ cofinality k) :
    functionSet l k = sUnion (image (fun a => functionSet l a) k) := by
  apply ext
  intro f
  constructor
  · intro hf
    have hF := mem_functionSet.mp hf
    have hb := small_domain_bounded hk hkn hl hF
    have hg : IsOrdinal (sUnion (ran f)) := hk.1.mem hb.2
    refine mem_sUnion.mpr ⟨functionSet l (vsucc (sUnion (ran f))),
      mem_image.mpr ⟨vsucc (sUnion (ran f)), hk.succ_mem hb.2, rfl⟩,
      mem_functionSet.mpr ⟨hF.1, hF.2.1, ?_⟩⟩
    intro x hx
    have hxO := hk.1.mem (hF.2.2 x hx)
    rcases (hxO.subset_iff hg).mp (subset_union_of_mem hx) with he | hm
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl hm)
  · intro hf
    obtain ⟨X, hX, hfX⟩ := mem_sUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    exact functionSet_mono_codomain (hk.1.subset_of_mem ha) f hfX

/-- **Source:** Jech, Chapter 5, cardinalities of bounded ordinal codomains, pp.55,57.
**Statement:** The cardinal representative of an ordinal is included in that ordinal.
**Proof:** It is the least equinumerous ordinal, and the original ordinal is one such representative.
**Formalization:** Connects the source notation |alpha| with canonical ordinal cardinality. -/
theorem cardinality_ordinal_le (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    cardinality hAC a ⊆ˢ a :=
  cardinalOf_minimal _ ha (EquinumerousSets.refl a)

/-- **Source:** Jech, Chapter 5, smaller cardinal bases in bounded-range estimates, pp.55,57.
**Statement:** The cardinality of an ordinal below another ordinal is also below that ordinal.
**Proof:** Combine representative minimality with transitivity of ordinal comparison.
**Formalization:** Includes finite and zero ordinal codomains. -/
theorem cardinality_ordinal_lt (hAC : AxiomOfChoice V) {a k : V} (hk : IsOrdinal k)
    (ha : a ∈ˢ k) : cardinality hAC a ∈ˢ k := by
  rcases ((cardinality_isCardinal hAC a).ordinal.subset_iff (hk.mem ha)).mp
      (cardinality_ordinal_le hAC (hk.mem ha)) with he | hm
  · exact he.symm ▸ ha
  · exact hk.transitive _ _ ha hm

/-- **Source:** Jech, Chapter 5, union estimate for bounded powers, pp.55,57.
**Statement:** If every smaller cardinal-base power is bounded by an infinite cardinal K containing k, then a power with exponent below cf k is also bounded by K.
**Proof:** Express the function set as the union of smaller-codomain function sets and apply the uniform infinite union bound.
**Formalization:** Uses actual Replacement images, canonical representatives of ordinal codomains, and explicit AC for the union estimate. -/
theorem bounded_power_le (hAC : AxiomOfChoice V) {k l K : V} (hk : IsCardinal k)
    (hωk : (omega : V) ⊆ˢ k) (hl : l ∈ˢ cofinality k) (hK : IsCardinal K)
    (hωK : (omega : V) ⊆ˢ K) (hkK : k ⊆ˢ K)
    (hbound : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ⊆ˢ K) :
    cardinalPow hAC k l ⊆ˢ K := by
  have hklim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hωk)
  have hkn : k ≠ empty := ne_empty_of_mem (hωk _ empty_mem_omega)
  have hfamily : CardinalLE (image (fun a => functionSet l a) k) K := by
    have hi := cardinality_image_le hAC k (fun a => functionSet l a)
    rw [cardinality_of_cardinal hAC hk] at hi
    exact (cardinality_equinumerous hAC _).cardinalLE.trans
      (cardinalLE_of_subset (Subset.trans hi hkK))
  have hmember : ∀ X, X ∈ˢ image (fun a => functionSet l a) k → CardinalLE X K := by
    intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    have hp := hbound (cardinality hAC a) (cardinality_isCardinal hAC a)
      (cardinality_ordinal_lt hAC hk.ordinal ha)
    rw [cardinalPow_cardinality_base] at hp
    exact (cardinality_equinumerous hAC (functionSet l a)).cardinalLE.trans
      (cardinalLE_of_subset hp)
  have hu := union_cardinalLE_infinite hAC hK hωK hfamily hmember
  rw [← bounded_functionSet_union hklim hkn hl] at hu
  have h := (cardinality_le_iff hAC).mpr hu
  rwa [cardinality_of_cardinal hAC hK] at h

/-- **Source:** Jech, Chapter 5, small-exponent case used in Theorems 5.15 and 5.20, pp.55,57.
**Statement:** A positive power below cofinality equals its infinite base if all smaller cardinal-base powers are at most that base.
**Proof:** The bounded union theorem gives the upper bound, and constant functions give the lower bound.
**Formalization:** Exponent positivity is explicit; the zero-exponent exception is excluded. -/
theorem bounded_power_eq_self (hAC : AxiomOfChoice V) {k l : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hl : l ∈ˢ cofinality k) (hln : l ≠ empty)
    (hbound : ∀ m, IsCardinal m → m ∈ˢ k → cardinalPow hAC m l ⊆ˢ k) :
    cardinalPow hAC k l = k := by
  apply Subset.antisymm (bounded_power_le hAC hk hω hl hk hω (Subset.refl k) hbound)
  have h := (cardinality_le_iff hAC).mpr (base_cardinalLE_power (A := k) hln)
  rwa [cardinality_of_cardinal hAC hk] at h

/-!
## Completing the GCH calculation

**Theorem 5.15(iii).** Under GCH, if $\kappa$ and $\lambda$ are
infinite cardinals and $\lambda<\operatorname{cf}\kappa$, then
$\kappa^\lambda=\kappa$.

Every smaller base $\mu<\kappa$ is bounded together with
$\lambda$ by the infinite cardinal $\rho=\max(\mu,\lambda)$
below $\kappa$. Its power is at most $2^\rho$, which GCH makes
$\rho^+\leq\kappa$. The preceding union estimate therefore
applies, and constant functions give equality.

<details class="proof" markdown="1">
<summary>Proof, including small intermediate bases</summary>

The maximum with the infinite exponent also handles $\mu=0$,
$\mu=1$, and all other finite bases. Monotonicity first replaces
$\mu$ by $\rho$. The basic power bound then gives
$\mu^\lambda\leq\rho^\lambda\leq2^\rho=\rho^+$.
Since $\rho<\kappa$ and $\kappa$ is a cardinal, successor
minimality bounds $\rho^+$ by $\kappa$. There are at most
$\kappa$ smaller codomains and each contributes at most $\kappa$
functions; their union has size at most $\kappa$.

</details>
-/

/-- **Source:** Jech, Chapter 5, Theorem 5.15(iii), p.55.
**Statement:** Under GCH, an infinite exponent below the cofinality of an infinite cardinal base leaves that base unchanged.
**Proof:** Bound each smaller base using its maximum with the exponent, then apply bounded-range equality.
**Formalization:** The intermediate estimate covers finite bases explicitly through the maximum construction. -/
theorem gch_power_of_lt_cofinality (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k l : V} (hk : IsCardinal k)
    (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l)
    (hlcf : l ∈ˢ cofinality k) : cardinalPow hAC k l = k := by
  have hcf := infiniteCardinal_cofinality_data hk hωk
  have hlk : l ∈ˢ k := hcf.2.2 _ hlcf
  have hln : l ≠ empty := ne_empty_of_mem (hωl _ empty_mem_omega)
  apply bounded_power_eq_self hAC hk hωk hlcf hln
  intro m hm hmk
  let r := ordinalMax m l
  have hr : IsCardinal r := by
    change IsCardinal (ordinalMax m l)
    rcases ordinalMax_eq_either hm.ordinal hl.ordinal with he | he
    · exact he.symm ▸ hm
    · exact he.symm ▸ hl
  have hmr : m ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hlr : l ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inr hx)
  have hωr : (omega : V) ⊆ˢ r := Subset.trans hωl hlr
  have hrk : r ∈ˢ k := (ordinalMax_mem_iff hm.ordinal hl.ordinal hk.ordinal).mpr ⟨hmk, hlk⟩
  have hpow := Subset.trans (cardinalPow_mono_base hAC l (cardinalLE_of_subset hmr))
    (cardinalPow_bounds hAC hr hωr hln (cardinalLE_of_subset hlr)).2
  change cardinalPow hAC m l ⊆ˢ continuum hAC r at hpow
  rw [hGCH r hr hωr] at hpow
  exact Subset.trans hpow (cardinalSuccessor_minimal hk hrk)

/-- **Source:** Jech, Chapter 5, Theorem 5.15(i)–(iii), p.55.
**Statement:** GCH determines all three source cases for powers of two infinite cardinals.
**Proof:** Combine the dominant-exponent, cofinal-exponent, and bounded-exponent theorems.
**Formalization:** Each implication retains its precise ordinal comparison hypotheses. -/
theorem gch_cardinal_exponentiation (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k l : V} (hk : IsCardinal k)
    (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l) :
    (k ⊆ˢ l → cardinalPow hAC k l = cardinalSuccessor l) ∧
    (cofinality k ⊆ˢ l → l ∈ˢ k → cardinalPow hAC k l = cardinalSuccessor k) ∧
    (l ∈ˢ cofinality k → cardinalPow hAC k l = k) := by
  refine ⟨gch_power_of_base_le hAC hGCH hl hωk hωl, ?_,
    gch_power_of_lt_cofinality hAC hGCH hk hl hωk hωl⟩
  intro hcf hlk
  exact gch_power_of_cofinality_le hAC hGCH hk hωk
    (cardinalLE_of_subset hcf) (cardinalLE_of_subset (hk.ordinal.subset_of_mem hlk))

/-!
## Exercise 5.17: the exact indexed sum

**Statement.** If $\kappa$ is a limit cardinal and $\lambda$ is
an infinite cardinal below $\operatorname{cf}\kappa$, prove

$$\kappa^\lambda=\sum_{\alpha<\kappa}|\alpha|^\lambda.$$

The ordinary union of the smaller function sets forgets a function's
bound, whereas the indexed sum retains that bound as a tag. This adds
at most a factor of $\kappa$, and the whole function space already
has at least $\kappa$ elements. Thus the tagging does not change the
cardinality. In fact, this proof works for every infinite cardinal
$\kappa$, not just a limit cardinal.

<details class="proof" markdown="1">
<summary>Solution</summary>

The bounded-range equality and the union-to-tagged-sum injection give
one comparison. In the other direction, a tagged function is a pair
$(\alpha,f)$ in $\kappa\times{}^\lambda\kappa$.
The function-space cardinal is infinite and at least $\kappa$,
so this product has no larger cardinality. Cantor–Bernstein proves
equality. Finally replace each smaller function set by its cardinal
representative; the indexed-sum invariance theorem makes all these
replacements together under AC. The source's standing infinite-cardinal
convention supplies $\lambda\ne0$; without it the displayed sum
identity would fail at exponent zero.

</details>
-/

/-- **Source:** Jech, Chapter 5, constant-function lower bounds used in Exercise 5.17 and equation (5.22), pp.57,60.
**Statement:** A cardinal base is included in every power with nonempty exponent.
**Proof:** Normalize the injection sending each base element to its constant graph.
**Formalization:** States the necessary nonempty-exponent boundary explicitly. -/
theorem cardinal_base_le_power (hAC : AxiomOfChoice V) {k l : V} (hk : IsCardinal k)
    (hl : l ≠ empty) : k ⊆ˢ cardinalPow hAC k l := by
  have h := (cardinality_le_iff hAC).mpr (base_cardinalLE_power (A := k) hl)
  rwa [cardinality_of_cardinal hAC hk] at h

/-- **Source:** Jech, Chapter 5, Exercise 5.17, p.60; bounded-range observation, p.57.
**Statement:** For a positive exponent below cofinality, the power of an infinite cardinal equals the indexed sum of all smaller ordinal-base powers.
**Proof:** Compare the bounded union with its tagged sum and bound the tags by a product absorbed into the function-space cardinal.
**Formalization:** The right side is the canonical cardinal of an actual indexed sum of canonical fibre cardinals. -/
theorem bounded_power_indexed_sum (hAC : AxiomOfChoice V) {k l : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hl : l ∈ˢ cofinality k) (hln : l ≠ empty) :
    cardinalPow hAC k l =
      indexedCardinalSum hAC k (graph k (fun a => cardinalPow hAC (cardinality hAC a) l)) := by
  let F := graph k (fun a => functionSet l a)
  have hklim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hkn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  have hu : indexedUnion k F = functionSet l k := by
    calc
      indexedUnion k F = sUnion (image (fun a => functionSet l a) k) := by
        apply congrArg sUnion
        apply image_congr
        intro a ha
        exact value_graph_on k _ ha
      _ = functionSet l k := (bounded_functionSet_union hklim hkn hl).symm
  have hinto : CardinalLE (functionSet l k) (indexedSum k F) := by
    rw [← hu]
    exact indexedUnion_cardinalLE_sum hAC k F
  have hsub : indexedSum k F ⊆ˢ prod k (functionSet l k) := by
    intro p hp
    obtain ⟨a, ha, f, hf, rfl⟩ := mem_indexedSum.mp hp
    change f ∈ˢ value (graph k (fun a => functionSet l a)) a at hf
    rw [value_graph_on k _ ha] at hf
    exact kpair_mem_prod.mpr ⟨ha, functionSet_mono_codomain (hk.ordinal.subset_of_mem ha) f hf⟩
  have hpC : IsCardinal (cardinalPow hAC k l) := cardinality_isCardinal hAC _
  have hkp := cardinal_base_le_power hAC hk hln
  have hout : CardinalLE (indexedSum k F) (functionSet l k) := by
    exact (cardinalLE_of_subset hsub).trans
      ((cardinalProduct_le_infinite_cardinal hpC (Subset.trans hω hkp)
        (cardinalLE_of_subset hkp) (cardinality_equinumerous hAC (functionSet l k)).cardinalLE).trans
          (cardinality_equinumerous hAC (functionSet l k)).symm.cardinalLE)
  have hnormal : EquinumerousSets (indexedSum k F)
      (indexedSum k (graph k (fun a => cardinalPow hAC (cardinality hAC a) l))) := by
    apply indexedSum_congr hAC
    intro a ha
    change EquinumerousSets (value (graph k (fun a => functionSet l a)) a) _
    rw [value_graph_on k _ ha, value_graph_on k _ ha, cardinalPow_cardinality_base]
    exact cardinality_equinumerous hAC (functionSet l a)
  exact cardinality_congr hAC ((cantor_bernstein hinto hout).trans hnormal)

/-- **Source:** Jech, Chapter 5, Exercise 5.17, p.60.
**Statement:** A limit cardinal raised to an infinite cardinal below its cofinality equals the source's sum of all smaller ordinal-cardinality powers.
**Proof:** Apply the stronger bounded indexed-sum equality.
**Formalization:** The limit-cardinal hypothesis supplies the precise source class; the infinite exponent discharges positivity. -/
theorem exercise_5_17 (hAC : AxiomOfChoice V) {k l : V} (hk : IsLimitCardinal k)
    (hωl : (omega : V) ⊆ˢ l) (hl : l ∈ˢ cofinality k) :
    cardinalPow hAC k l =
      indexedCardinalSum hAC k (graph k (fun a => cardinalPow hAC (cardinality hAC a) l)) := by
  obtain ⟨a, ha, rfl⟩ := hk
  exact bounded_power_indexed_sum hAC (aleph_cardinal ha.1) (omega_subset_aleph ha.1) hl
    (ne_empty_of_mem (hωl _ empty_mem_omega))

/-!
## Hausdorff's formula

At an infinite successor cardinal, regularity supplies the bounded-range
condition whenever the exponent is smaller. All smaller ordinal
codomains have size at most the predecessor cardinal. This gives

$$ (\kappa^+)^\lambda=\kappa^\lambda\cdot\kappa^+,
   \qquad \kappa,\lambda\text{ infinite cardinals}. $$

Replacing $\kappa$ and $\lambda$ by their aleph indices gives the
source's equation (5.22):

$$ (\aleph_{\alpha+1})^{\aleph_\beta}
  =(\aleph_\alpha)^{\aleph_\beta}\cdot\aleph_{\alpha+1}. $$

<details class="proof" markdown="1">
<summary>Proof of the Hausdorff formula</summary>

Write $p=\kappa^\lambda$ and let $K=\max(p,\kappa^+)$.
If $\lambda<\kappa^+$, regularity says that each function into
$\kappa^+$ has bounded range. Every smaller ordinal has cardinality
at most $\kappa$, so each smaller function set has size at most
$p\leq K$. The union estimate bounds the full power by $K$.
Conversely, its constant functions include $\kappa^+$, and base
monotonicity includes $p$, so it contains $K$ as a cardinal bound.

If $\kappa^+\leq\lambda$, Lemma 5.6 identifies both powers
with $2^\lambda$. That cardinal absorbs the smaller factor
$\kappa^+$. In both cases, the maximum is precisely the cardinal
product on the displayed right side.

</details>
-/

/-- **Source:** Jech, Chapter 5, Hausdorff formula (5.22), p.57.
**Statement:** The power of the successor of an infinite cardinal is its predecessor's power times that successor, for every infinite cardinal exponent.
**Proof:** Use successor regularity and bounded ranges for small exponents; use the dominant-exponent binary-power identity otherwise.
**Formalization:** Consumes the actual AC theorem proving successor regularity, and all products and powers are canonical internal cardinal operations. -/
theorem hausdorff_cardinalPower (hAC : AxiomOfChoice V) {k l : V} (hk : IsCardinal k)
    (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l) :
    cardinalPow hAC (cardinalSuccessor k) l =
      cardinalMul hAC (cardinalPow hAC k l) (cardinalSuccessor k) := by
  classical
  let s := cardinalSuccessor k
  let p := cardinalPow hAC k l
  have hs : IsCardinal s := cardinalSuccessor_isCardinal k
  have hks : k ⊆ˢ s := hs.ordinal.subset_of_mem (cardinalSuccessor_gt hk.ordinal)
  have hωs : (omega : V) ⊆ˢ s := Subset.trans hωk hks
  have hln : l ≠ empty := ne_empty_of_mem (hωl _ empty_mem_omega)
  have hp : IsCardinal p := cardinality_isCardinal hAC _
  have hkp : k ⊆ˢ p := cardinal_base_le_power hAC hk hln
  have hωp : (omega : V) ⊆ˢ p := Subset.trans hωk hkp
  have hproduct : cardinalMul hAC p s = ordinalMax p s :=
    (infinite_cardinalAdd_cardinalMul hAC hp hs hωp hωs).2
  change cardinalPow hAC s l = cardinalMul hAC p s
  rw [hproduct]
  have hsp : s ⊆ˢ cardinalPow hAC s l := cardinal_base_le_power hAC hs hln
  have hpp : p ⊆ˢ cardinalPow hAC s l := cardinalPow_mono_base hAC l (cardinalLE_of_subset hks)
  apply Subset.antisymm
  · by_cases hls : l ∈ˢ s
    · have hK : IsCardinal (ordinalMax p s) := by
        rcases ordinalMax_eq_either hp.ordinal hs.ordinal with he | he
        · exact he.symm ▸ hp
        · exact he.symm ▸ hs
      have hsK : s ⊆ˢ ordinalMax p s := fun _ hx => mem_binUnion.mpr (Or.inr hx)
      have hcf : l ∈ˢ cofinality s := by
        have hr := cardinalSuccessor_regular hAC hk hωk
        rw [hr.2.2]
        exact hls
      apply bounded_power_le hAC hs hωs hcf hK (Subset.trans hωs hsK) hsK
      intro m _ hm
      have hmk : CardinalLE m k := (mem_hartogs_iff.mp hm).2
      have hmP := cardinalPow_mono_base hAC l hmk
      exact Subset.trans hmP (fun _ hx => mem_binUnion.mpr (Or.inl hx))
    · have hsl : s ⊆ˢ l := by
        rcases hl.ordinal.trichotomy hs.ordinal with h | he | h
        · exact False.elim (hls h)
        · exact he ▸ Subset.refl l
        · exact hl.ordinal.subset_of_mem h
      have he : cardinalPow hAC s l = p := by
        have h2k : (vnat 2 : V) ⊆ˢ k :=
          Subset.trans (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hωk
        rw [cardinalPow_eq_binary hAC hl hωl (Subset.trans h2k hks) hsl]
        exact (cardinalPow_eq_binary hAC hl hωl h2k (Subset.trans hks hsl)).symm
      rw [he]
      exact fun _ hx => mem_binUnion.mpr (Or.inl hx)
  · intro x hx
    exact (mem_binUnion.mp hx).elim (hpp x) (hsp x)

/-- **Source:** Jech, Chapter 5, exact equation (5.22), p.57.
**Statement:** The aleph-successor power satisfies the displayed Hausdorff formula at all ordinal indices.
**Proof:** Substitute the two aleph cardinals into the cardinal-successor formula.
**Formalization:** The aleph recursion identifies the actual successor cardinal; no identification with ordinal successor is made. -/
theorem hausdorff_alephPower (hAC : AxiomOfChoice V) {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) :
    cardinalPow hAC (aleph (vsucc a)) (aleph b) =
      cardinalMul hAC (cardinalPow hAC (aleph a) (aleph b)) (aleph (vsucc a)) := by
  rw [aleph_succ ha]
  exact hausdorff_cardinalPower hAC (aleph_cardinal ha) (aleph_cardinal hb)
    (omega_subset_aleph ha) (omega_subset_aleph hb)

end Jech.Chapter05
