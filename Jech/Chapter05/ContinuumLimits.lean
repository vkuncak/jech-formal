import Jech.Chapter05.BoundedPowers
import Jech.Chapter05.IndexedCardinalLaws
import Jech.Chapter05.IndexedCardinalBounds

/-!
# The continuum at limit cardinals

## Recovering a power from a cofinal family

The values below an infinite cardinal $\kappa$ have a useful common
upper bound:

$$2^{<\kappa}=\sup\{2^\mu:\mu<\kappa,\ \mu\text{ a cardinal}\}.$$

This supremum is a cardinal formed by Replacement and Union. It is
at least $\kappa$ and at most $2^\kappa$. Theorem 5.16(iii) says
that, at a limit cardinal,

$$2^\kappa=(2^{<\kappa})^{\operatorname{cf}\kappa}.$$

To understand the upper bound, approach $\kappa$ by a sequence of
length $\operatorname{cf}\kappa$. A subset of $\kappa$ can be
described by its restrictions to these smaller pieces. Each restriction
has at most $2^{<\kappa}$ possibilities, so the whole description has
at most the displayed number of possibilities. The formal proof uses
the already constructed bijection between a power of an indexed sum
and an indexed product of powers.

<details class="proof" markdown="1">
<summary>Why the cofinal sum has cardinality kappa</summary>

The ordinary union of a cofinal sequence of ordinal carriers is
$\kappa$, so it injects into their tagged sum. The tagged sum is
included in $\operatorname{cf}\kappa\times\kappa$, which has
size $\kappa$. These two injections identify its cardinality.
Each piece has cardinality below $\kappa$, so its binary power is
bounded by $2^{<\kappa}$. This proves one inequality in the formula.
For the reverse one, use $2^{<\kappa}\leq2^\kappa$ and

$$ (2^\kappa)^{\operatorname{cf}\kappa}
   =2^{\kappa\cdot\operatorname{cf}\kappa}=2^\kappa. $$

The argument actually proves the equality for every infinite cardinal
with our uniform definition of the bounded power. The source singles
out limit cardinals because successor values are also governed by
regularity.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, bounded continuum in Theorem 5.16(iii), p.56; equation (5.10), p.52.
**Definition:** Bounded continuum is the supremum of binary cardinal powers at smaller cardinal exponents.
**Rationale:** Supplies the single cardinal containing all earlier continuum values.
**Formalization:** Uses the existing bounded cardinal-power construction, including finite exponents. -/
noncomputable def continuumBelow (hAC : AxiomOfChoice V) (k : V) : V :=
  cardinalPowBelow hAC (vsucc (vsucc empty)) k

/-- **Source:** Jech, Chapter 5, bounded-continuum supremum, p.56.
**Statement:** Bounded continuum is a cardinal.
**Proof:** It is a supremum of cardinal powers.
**Formalization:** Includes the empty-bound case. -/
theorem continuumBelow_isCardinal (hAC : AxiomOfChoice V) (k : V) :
    IsCardinal (continuumBelow hAC k) := cardinalPowBelow_isCardinal hAC (vsucc (vsucc empty)) k

/-- **Source:** Jech, Chapter 5, bounded-continuum upper bound on earlier values, p.56.
**Statement:** Every continuum value at a smaller cardinal is included in bounded continuum.
**Proof:** That value occurs in the defining supremum.
**Formalization:** Cardinalhood and the strict exponent bound are explicit. -/
theorem continuum_le_below (hAC : AxiomOfChoice V) {m k : V} (hm : IsCardinal m)
    (hmk : m ∈ˢ k) : continuum hAC m ⊆ˢ continuumBelow hAC k :=
  cardinalPow_le_below hAC hm hmk

/-- **Source:** Jech, Chapter 5, comparison 2^(<kappa) <= 2^kappa, p.56.
**Statement:** Bounded continuum at an ordinal is at most its continuum value.
**Proof:** Each smaller cardinal is included in the ordinal, so continuum monotonicity bounds every term.
**Formalization:** Takes the actual supremum of those termwise inclusions. -/
theorem continuumBelow_le_continuum (hAC : AxiomOfChoice V) {k : V} (hk : IsOrdinal k) :
    continuumBelow hAC k ⊆ˢ continuum hAC k :=
  cardinalPowBelow_le hAC (fun _ _ hm => continuum_mono hAC (hk.subset_of_mem hm))

/-- **Source:** Jech, Chapter 5, lower bound for bounded continuum, p.56.
**Statement:** Every ordinal is included in its bounded-continuum cardinal.
**Proof:** Each earlier ordinal is below the successor of its own cardinality, which is at most that cardinality's continuum value.
**Formalization:** Uses the actual representative bijection to put the ordinal below the relevant Hartogs cardinal. -/
theorem ordinal_subset_continuumBelow (hAC : AxiomOfChoice V) {k : V} (hk : IsOrdinal k) :
    k ⊆ˢ continuumBelow hAC k := by
  intro a ha
  have hcard := cardinality_isCardinal hAC a
  have hsucc : a ∈ˢ cardinalSuccessor (cardinality hAC a) :=
    mem_hartogs_iff.mpr ⟨hk.mem ha, (cardinality_equinumerous hAC a).cardinalLE⟩
  exact continuum_le_below hAC hcard (cardinality_ordinal_lt hAC hk ha) a
    (cardinalSuccessor_le_continuum hAC hcard a hsucc)

/-- **Source:** Jech, Chapter 5, cofinal sums in Theorem 5.16(iii), p.56.
**Statement:** The ordinary indexed union of a cofinal map's ordinal values is its target.
**Proof:** Indexed-union membership is precisely membership in the supremum of the graph range.
**Formalization:** Uses the stated exact graph domain. -/
theorem indexedUnion_of_cofinalMap {F I k : V} (hF : IsCofinalMap F I k) :
    indexedUnion I F = k := by
  apply ext
  intro x
  rw [← hF.2, mem_sequenceSup hF.1.1, hF.1.2.1, mem_indexedUnion]

/-- **Source:** Jech, Chapter 5, cofinal-sum representation in Theorem 5.16(iii), p.56.
**Statement:** A cofinal family of ordinal carriers indexed by a set no larger than an infinite cardinal k has tagged-sum cardinality k.
**Proof:** Its union is k and injects into its tagged sum; that sum is bounded by the product of the index set with k.
**Formalization:** The cardinal normalization is derived from two explicit internal injection constructions. -/
theorem cofinalMap_indexedSum_cardinality (hAC : AxiomOfChoice V) {F I k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hF : IsCofinalMap F I k)
    (hI : CardinalLE I k) : indexedCardinalSum hAC I F = k := by
  apply cardinality_eq_of_cardinal hAC hk
  apply cantor_bernstein
  · have hs : indexedSum I F ⊆ˢ prod I k := by
      intro p hp
      obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
      exact kpair_mem_prod.mpr ⟨hi, hk.ordinal.transitive _ _ (function_value_mem hF.1 hi) hx⟩
    exact (cardinalLE_of_subset hs).trans
      (cardinalProduct_le_infinite_cardinal hk hω hI (CardinalLE.refl k))
  · rw [← indexedUnion_of_cofinalMap hF]
    exact indexedUnion_cardinalLE_sum hAC I F

/-- **Source:** Jech, Chapter 5, exponent calculation in Theorem 5.16(iii), p.56.
**Statement:** A continuum value absorbs an infinite cardinal exponent no larger than its original exponent.
**Proof:** Curry the repeated power and collapse the product of the two infinite cardinal exponents.
**Formalization:** This is a cardinal identity derived from the internal currying and infinite-product bijections. -/
theorem continuum_power_absorb (hAC : AxiomOfChoice V) {k l : V} (hk : IsCardinal k)
    (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l)
    (hlk : l ⊆ˢ k) : cardinalPow hAC (continuum hAC k) l = continuum hAC k := by
  unfold continuum
  rw [cardinalPow_power]
  have hm := (infinite_cardinalAdd_cardinalMul hAC hk hl hωk hωl).2
  rw [ordinalMax_eq_left hlk] at hm
  rw [hm]

/-- **Source:** Jech, Chapter 5, Theorem 5.16(iii), p.56.
**Statement:** At every infinite cardinal, continuum is bounded continuum raised to cofinality.
**Proof:** Decompose a cofinal indexed sum, bound each binary-power factor, and use continuum exponent absorption for the reverse inequality.
**Formalization:** A strengthened form of the limit-cardinal source statement, with an actual cofinal graph and actual indexed sum/product carriers. -/
theorem continuum_cofinality_equation (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    continuum hAC k = cardinalPow hAC (continuumBelow hAC k) (cofinality k) := by
  have hcf := infiniteCardinal_cofinality_data hk hω
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hne : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  apply Subset.antisymm
  · obtain ⟨F, hF⟩ := (cofinality_spec hlim hne).1
    have hsum := cofinalMap_indexedSum_cardinality hAC hk hω hF.1
      (cardinalLE_of_subset hcf.2.2)
    change cardinalPow hAC (vsucc (vsucc empty)) k ⊆ˢ _
    have he := cardinalPow_indexedSum hAC (vsucc (vsucc empty)) (cofinality k) F
    rw [hsum] at he
    rw [he]
    rw [← indexedCardinalProduct_constant hAC (cofinality k) (continuumBelow hAC k)]
    apply cardinality_mono hAC
    apply indexedProduct_mono
    intro i hi
    rw [value_graph_on _ _ hi, value_graph_on _ _ hi]
    have hb := continuum_le_below hAC (cardinality_isCardinal hAC (value F i))
      (cardinality_ordinal_lt hAC hk.ordinal (function_value_mem hF.1.1 hi))
    change cardinalPow hAC (vsucc (vsucc empty)) (cardinality hAC (value F i)) ⊆ˢ _ at hb
    rwa [cardinalPow_cardinality_exponent] at hb
  · have h := cardinalPow_mono_base hAC (cofinality k)
      (cardinalLE_of_subset (continuumBelow_le_continuum hAC hk.ordinal))
    rw [continuum_power_absorb hAC hk hcf.1 hω hcf.2.1 hcf.2.2] at h
    exact h

/-- **Source:** Jech, Chapter 5, exact Theorem 5.16(iii), p.56.
**Statement:** The continuum at a limit cardinal equals bounded continuum to the power of that cardinal's cofinality.
**Proof:** Specialize the proved infinite-cardinal cofinality equation.
**Formalization:** The source limit-cardinal predicate includes omega through its zero aleph index. -/
theorem continuum_limit_equation (hAC : AxiomOfChoice V) {k : V} (hk : IsLimitCardinal k) :
    continuum hAC k = cardinalPow hAC (continuumBelow hAC k) (cofinality k) := by
  obtain ⟨a, ha, rfl⟩ := hk
  exact continuum_cofinality_equation hAC (aleph_cardinal ha.1) (omega_subset_aleph ha.1)

/-!
## An eventual plateau below a singular cardinal

The continuum function is **eventually constant below** $\kappa$
when there is a cardinal $\mu<\kappa$ such that all cardinal
arguments $\nu$ with $\mu\leq\nu<\kappa$ have the same
continuum value. Monotonicity then shows that this value is exactly
$2^{<\kappa}$: the earlier values cannot exceed it, and it already
occurs before $\kappa$.

**Corollary 5.17.** If $\kappa$ is singular and the continuum
function is eventually constant below $\kappa$ with value $\lambda$,
then $2^\kappa=\lambda$.

Singularity matters. It permits a point on the plateau that is also
at least $\operatorname{cf}\kappa$. The cofinality formula then
raises an already attained continuum value to an exponent that it
absorbs.

<details class="proof" markdown="1">
<summary>Proof of Corollary 5.17</summary>

If the plateau starts at $\mu$, put
$\rho=\max(\mu,\operatorname{cf}\kappa)$. Both entries are
below the singular cardinal, so $\rho<\kappa$ and lies on the
plateau. Moreover $\rho$ is infinite. Thus

$$2^\kappa=(2^{<\kappa})^{\operatorname{cf}\kappa}
 =(2^\rho)^{\operatorname{cf}\kappa}
 =2^{\rho\cdot\operatorname{cf}\kappa}=2^\rho=\lambda.$$

The equality of the plateau value with the bounded supremum is proved
separately below, including the values before the plateau begins.

</details>
-/

/-- **Source:** Jech, Chapter 5, eventual constancy in Corollary 5.17 and Corollary 5.18, p.56.
**Definition:** Continuum is eventually constant below k when its value at some earlier cardinal persists at all later cardinal arguments below k.
**Rationale:** The starting point belongs to the stated interval, so the constant value is actually attained.
**Formalization:** Quantifies over cardinal arguments in the actual set k; no vacuous empty tail is permitted. -/
def IsEventuallyConstantContinuum (hAC : AxiomOfChoice V) (k : V) : Prop :=
  ∃ m, IsCardinal m ∧ m ∈ˢ k ∧
    ∀ n, IsCardinal n → n ∈ˢ k → m ⊆ˢ n → continuum hAC n = continuum hAC m

/-- **Source:** Jech, Chapter 5, plateau supremum in the proof of Corollary 5.17, p.56.
**Statement:** An eventual continuum value below a cardinal is the supremum of all earlier continuum values.
**Proof:** Earlier arguments are comparable with the starting point; monotonicity bounds the lower ones, and constancy handles the upper ones.
**Formalization:** The starting value is a member of the supremum family, yielding the reverse inclusion. -/
theorem continuumBelow_eq_of_eventual (hAC : AxiomOfChoice V) {m k : V} (hm : IsCardinal m)
    (hmk : m ∈ˢ k)
    (he : ∀ n, IsCardinal n → n ∈ˢ k → m ⊆ˢ n → continuum hAC n = continuum hAC m) :
    continuumBelow hAC k = continuum hAC m := by
  apply Subset.antisymm
  · apply cardinalPowBelow_le hAC
    intro n hn hnk
    rcases hn.ordinal.subset_total hm.ordinal with hnm | hmn
    · exact continuum_mono hAC hnm
    · rw [show cardinalPow hAC (vsucc (vsucc empty)) n = continuum hAC m from he n hn hnk hmn]
      exact Subset.refl _
  · exact continuum_le_below hAC hm hmk

/-- **Source:** Jech, Chapter 5, Corollary 5.17, p.56.
**Statement:** At a singular cardinal with eventual continuum constancy, continuum equals bounded continuum.
**Proof:** Move to a plateau point at least cofinality and apply the cofinality equation and power absorption.
**Formalization:** The maximum construction proves that the chosen plateau point is still below the singular cardinal. -/
theorem continuum_eq_below_of_singular_eventual (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSingularCardinal k) (he : IsEventuallyConstantContinuum hAC k) :
    continuum hAC k = continuumBelow hAC k := by
  obtain ⟨m, hm, hmk, hmconst⟩ := he
  have hbelow := continuumBelow_eq_of_eventual hAC hm hmk hmconst
  have hc := infiniteCardinal_cofinality_data hk.1 hk.2.1
  let r := ordinalMax m (cofinality k)
  have hr : IsCardinal r := by
    change IsCardinal (ordinalMax m (cofinality k))
    rcases ordinalMax_eq_either hm.ordinal hc.1.ordinal with he | he
    · exact he.symm ▸ hm
    · exact he.symm ▸ hc.1
  have hcr : cofinality k ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inr hx)
  have hωr : (omega : V) ⊆ˢ r := Subset.trans hc.2.1 hcr
  have hrk : r ∈ˢ k :=
    (ordinalMax_mem_iff hm.ordinal hc.1.ordinal hk.1.ordinal).mpr ⟨hmk, hk.2.2⟩
  have heq : continuum hAC r = continuumBelow hAC k :=
    (hmconst r hr hrk (fun _ hx => mem_binUnion.mpr (Or.inl hx))).trans hbelow.symm
  calc
    continuum hAC k = cardinalPow hAC (continuumBelow hAC k) (cofinality k) :=
      continuum_cofinality_equation hAC hk.1 hk.2.1
    _ = cardinalPow hAC (continuum hAC r) (cofinality k) :=
      congrArg (fun x => cardinalPow hAC x (cofinality k)) heq.symm
    _ = continuum hAC r := continuum_power_absorb hAC hr hc.1 hωr hc.2.1 hcr
    _ = continuumBelow hAC k := heq

/-- **Source:** Jech, Chapter 5, exact Corollary 5.17, p.56.
**Statement:** If continuum is eventually the constant value L below a singular cardinal k, then continuum at k is L.
**Proof:** Identify the attained plateau value with bounded continuum and use the singular plateau theorem.
**Formalization:** The source's arbitrary named constant value appears explicitly in the conclusion. -/
theorem continuum_eventually_constant_value (hAC : AxiomOfChoice V) {k L : V}
    (hk : IsSingularCardinal k)
    (he : ∃ m, IsCardinal m ∧ m ∈ˢ k ∧
      ∀ n, IsCardinal n → n ∈ˢ k → m ⊆ˢ n → continuum hAC n = L) :
    continuum hAC k = L := by
  obtain ⟨m, hm, hmk, hconst⟩ := he
  have hmL := hconst m hm hmk (Subset.refl m)
  have ht : ∀ n, IsCardinal n → n ∈ˢ k → m ⊆ˢ n → continuum hAC n = continuum hAC m :=
    fun n hn hnk hmn => (hconst n hn hnk hmn).trans hmL.symm
  exact (continuum_eq_below_of_singular_eventual hAC hk ⟨m, hm, hmk, ht⟩).trans
    ((continuumBelow_eq_of_eventual hAC hm hmk ht).trans hmL)

/-!
## Corollary 5.18(ii): a plateau and gimel

If $\kappa$ is a limit cardinal and continuum is eventually constant
below it, the formula valid in both the regular and singular cases is

$$2^\kappa=2^{<\kappa}\cdot\gimel(\kappa).$$

<details class="proof" markdown="1">
<summary>Why one formula covers the two cases</summary>

At a regular cardinal, $2^\kappa=\gimel(\kappa)$, and the
smaller bounded-continuum factor is absorbed. At a singular cardinal,
Corollary 5.17 gives $2^\kappa=2^{<\kappa}$, and gimel is
bounded by that continuum value, so it is the absorbed factor instead.
Both factors are infinite cardinals, making their product their maximum.

</details>
-/

/-- **Source:** Jech, Chapter 5, Corollary 5.18(ii), p.56.
**Statement:** For a limit cardinal with eventual continuum constancy, continuum is bounded continuum times gimel.
**Proof:** Split into regular and singular cardinals, then absorb the smaller factor in the infinite product.
**Formalization:** Uses the proved regular/singular dichotomy and the exact singular plateau result. -/
theorem continuum_limit_eventual_formula (hAC : AxiomOfChoice V) {k : V}
    (hk : IsLimitCardinal k) (he : IsEventuallyConstantContinuum hAC k) :
    continuum hAC k = cardinalMul hAC (continuumBelow hAC k) (gimel hAC k) := by
  obtain ⟨a, ha, rfl⟩ := hk
  have hk := aleph_cardinal ha.1
  have hω := omega_subset_aleph ha.1
  have hM := continuumBelow_isCardinal hAC (aleph a)
  have hG := gimel_isCardinal hAC (aleph a)
  have hωM : (omega : V) ⊆ˢ continuumBelow hAC (aleph a) :=
    Subset.trans hω (ordinal_subset_continuumBelow hAC hk.ordinal)
  have hωG : (omega : V) ⊆ˢ gimel hAC (aleph a) :=
    Subset.trans hω (hG.ordinal.subset_of_mem (cardinal_lt_gimel hAC hk hω))
  rw [(infinite_cardinalAdd_cardinalMul hAC hM hG hωM hωG).2]
  rcases infinite_cardinal_regular_or_singular hk hω with hr | hs
  · have h := continuumBelow_le_continuum hAC hk.ordinal
    rw [continuum_eq_gimel_of_regular hAC hr] at h
    rw [ordinalMax_eq_right h]
    exact continuum_eq_gimel_of_regular hAC hr
  · have hplateau := continuum_eq_below_of_singular_eventual hAC hs he
    have h := gimel_le_continuum hAC hk hω
    rw [hplateau] at h
    rw [ordinalMax_eq_left h]
    exact hplateau

/-!
## When the earlier values never settle

Suppose continuum is **not** eventually constant below $\kappa$.
Then every earlier value is strictly below $2^{<\kappa}$. Indeed,
if an earlier value already equalled the supremum, monotonicity would
force all subsequent values below $\kappa$ to equal it as well.

The sequence

$$\left\langle 2^{|\alpha|}:\alpha<\kappa\right\rangle$$

is nondecreasing and has supremum $2^{<\kappa}$. In the present
case all its values lie strictly below that supremum, so the
cofinality theorem for nondecreasing cofinal sequences gives

$$\operatorname{cf}(2^{<\kappa})=\operatorname{cf}\kappa.$$

Combining this with Theorem 5.16(iii) proves equation (5.20) and
**Corollary 5.18(iii)**:

$$2^\kappa=\gimel(2^{<\kappa}).$$

<details class="proof" markdown="1">
<summary>The strictness condition in the cofinality argument</summary>

A nondecreasing sequence that reaches its supremum can have a domain
of unrelated cofinality, so strict boundedness of every term is
essential. We prove it from failure of eventual constancy before
using Chapter 3's cofinality equality. The supremum is an infinite
cardinal because it contains $\kappa$. It is also a limit cardinal:
if it were a successor, every smaller continuum value would be at
most its predecessor, and their supremum would be at most that
predecessor too, a contradiction.

</details>
-/

/-- **Source:** Jech, Chapter 5, nonconstant case preceding equation (5.20), p.56.
**Statement:** If continuum is not eventually constant below k, every earlier cardinal continuum value is strictly below bounded continuum.
**Proof:** Equality with the supremum would force all later values to be equal by monotonicity.
**Formalization:** Establishes the strict range bound required by the cofinality theorem. -/
theorem continuum_lt_below_of_not_eventual (hAC : AxiomOfChoice V) {k m : V}
    (he : ¬ IsEventuallyConstantContinuum hAC k) (hm : IsCardinal m) (hmk : m ∈ˢ k) :
    continuum hAC m ∈ˢ continuumBelow hAC k := by
  apply (continuum_isCardinal hAC m).ordinal.mem_of_subset_of_ne
    (continuumBelow_isCardinal hAC k).ordinal (continuum_le_below hAC hm hmk)
  intro heq
  apply he
  refine ⟨m, hm, hmk, ?_⟩
  intro n hn hnk hmn
  apply Subset.antisymm
  · have h := continuum_le_below hAC hn hnk
    rwa [← heq] at h
  · exact continuum_mono hAC hmn

/-- **Source:** Jech, Chapter 5, sequence in equation (5.20), p.56.
**Definition:** The continuum approximants at k form the actual ordinal-indexed graph alpha ↦ 2^|alpha|.
**Rationale:** Repeats equal cardinal arguments as needed to obtain a sequence of length k.
**Formalization:** Its domain is the internal set k, and both cardinality and continuum retain their explicit AC parameter. -/
noncomputable def continuumApproximants (hAC : AxiomOfChoice V) (k : V) : V :=
  graph k (fun a => continuum hAC (cardinality hAC a))

/-- **Source:** Jech, Chapter 5, evaluation of the sequence in equation (5.20), p.56.
**Statement:** At each actual index, the approximant value is the continuum at that index's cardinality.
**Proof:** Evaluate the graph.
**Formalization:** The domain-membership condition excludes off-domain evaluation. -/
theorem value_continuumApproximants (hAC : AxiomOfChoice V) {a k : V} (ha : a ∈ˢ k) :
    value (continuumApproximants hAC k) a = continuum hAC (cardinality hAC a) :=
  value_graph_on k _ ha

/-- **Source:** Jech, Chapter 5, nondecreasing sequence before equation (5.20), p.56.
**Statement:** The continuum approximants form a nondecreasing ordinal-valued sequence on every ordinal domain.
**Proof:** Ordinal inclusion makes cardinalities nondecreasing, and continuum is nondecreasing.
**Formalization:** Retains the actual sequence graph and exact domain. -/
theorem continuumApproximants_nondecreasing (hAC : AxiomOfChoice V) {k : V}
    (hk : IsOrdinal k) : IsNondecreasingOrdinalSequence (continuumApproximants hAC k) k := by
  refine ⟨⟨hk, graph_isFunction k _, dom_graph k _⟩, ?_, ?_⟩
  · intro a ha
    rw [value_continuumApproximants hAC ha]
    exact (continuum_isCardinal hAC _).ordinal
  · intro a _ b hb hab
    rw [value_continuumApproximants hAC (hk.transitive _ _ hb hab),
      value_continuumApproximants hAC hb]
    exact continuum_mono hAC (cardinality_mono hAC ((hk.mem hb).subset_of_mem hab))

/-- **Source:** Jech, Chapter 5, supremum of the sequence in equation (5.20), p.56.
**Statement:** The supremum of the approximant sequence is exactly bounded continuum.
**Proof:** Every ordinal-index cardinality is an earlier cardinal, and each earlier cardinal occurs at its own ordinal index.
**Formalization:** Both inclusions are proved through actual graph, Replacement, and Union membership. -/
theorem continuumApproximants_sup (hAC : AxiomOfChoice V) {k : V} (hk : IsOrdinal k) :
    sequenceSup (continuumApproximants hAC k) = continuumBelow hAC k := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hx⟩ := (mem_sequenceSup (graph_isFunction k _)).mp hx
    rw [dom_graph] at ha
    rw [value_graph_on k _ ha] at hx
    exact continuum_le_below hAC (cardinality_isCardinal hAC a)
      (cardinality_ordinal_lt hAC hk ha) x hx
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_sUnion.mp hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
    have hmk := (mem_sep.mp hm).1
    have hmC := (mem_sep.mp hm).2
    apply (mem_sequenceSup (graph_isFunction k _)).mpr
    refine ⟨m, ?_, ?_⟩
    · rw [dom_graph]
      exact hmk
    · rw [value_graph_on k _ hmk, cardinality_of_cardinal hAC hmC]
      exact hxp

/-- **Source:** Jech, Chapter 5, cofinal sequence underlying equation (5.20), p.56.
**Statement:** In the non-eventually-constant case, the approximant graph is a cofinal map into bounded continuum.
**Proof:** Strictness puts each value inside the target, and the supremum equality gives cofinality.
**Formalization:** Unlike an arbitrary sequence with an attained supremum, all values belong strictly to the target ordinal. -/
theorem continuumApproximants_cofinal (hAC : AxiomOfChoice V) {k : V} (hk : IsOrdinal k)
    (he : ¬ IsEventuallyConstantContinuum hAC k) :
    IsCofinalMap (continuumApproximants hAC k) k (continuumBelow hAC k) := by
  refine ⟨graph_isFunctionFrom ?_, continuumApproximants_sup hAC hk⟩
  intro a ha
  exact continuum_lt_below_of_not_eventual hAC he (cardinality_isCardinal hAC a)
    (cardinality_ordinal_lt hAC hk ha)

/-- **Source:** Jech, Chapter 5, cofinality calculation preceding equation (5.20), p.56.
**Statement:** Without eventual continuum constancy below an infinite cardinal, bounded continuum has the same cofinality as that cardinal.
**Proof:** Apply the Chapter 3 nondecreasing cofinal-sequence theorem to the actual approximant graph.
**Formalization:** Infinity and strict boundedness supply the positive-limit hypotheses on both domain and target. -/
theorem continuumBelow_cofinality_of_not_eventual (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (he : ¬ IsEventuallyConstantContinuum hAC k) :
    cofinality (continuumBelow hAC k) = cofinality k := by
  have hM := continuumBelow_isCardinal hAC k
  have hωM := Subset.trans hω (ordinal_subset_continuumBelow hAC hk.ordinal)
  have hMlim := infinite_cardinal_isLimit hM ((ordinal_infinite_iff_omega_subset hM.ordinal).mpr hωM)
  have hklim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  exact (cofinality_eq_of_nondecreasing hMlim (ne_empty_of_mem (hωM _ empty_mem_omega))
    hklim (ne_empty_of_mem (hω _ empty_mem_omega)) (continuumApproximants_cofinal hAC hk.ordinal he)
    (continuumApproximants_nondecreasing hAC hk.ordinal).2.2).symm

/-- **Source:** Jech, Chapter 5, limit cardinal of earlier continuum values before equation (5.20), p.56.
**Statement:** In the non-eventually-constant case, bounded continuum at an infinite cardinal is a limit cardinal.
**Proof:** If it were a successor, all earlier continuum values would be bounded by its predecessor, contradicting their supremum.
**Formalization:** Distinguishes a limit cardinal from merely being a limit ordinal. -/
theorem continuumBelow_limit_of_not_eventual (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (he : ¬ IsEventuallyConstantContinuum hAC k) : IsLimitCardinal (continuumBelow hAC k) := by
  have hM := continuumBelow_isCardinal hAC k
  have hωM := Subset.trans hω (ordinal_subset_continuumBelow hAC hk.ordinal)
  rcases infinite_cardinal_successor_or_limit hM hωM with hs | hl
  · obtain ⟨a, ha, hs⟩ := hs
    have hbound : continuumBelow hAC k ⊆ˢ aleph a := by
      apply cardinalPowBelow_le hAC
      intro m hm hmk
      have hlt := continuum_lt_below_of_not_eventual hAC he hm hmk
      rw [hs, aleph_succ ha] at hlt
      exact (cardinalLE_iff_subset_of_cardinals (continuum_isCardinal hAC m)
        (aleph_cardinal ha)).mp (mem_hartogs_iff.mp hlt).2
    have haM : aleph a ∈ˢ continuumBelow hAC k := by
      rw [hs, aleph_succ ha]
      exact cardinalSuccessor_gt (aleph_ordinal ha)
    exact False.elim ((aleph_ordinal ha).not_mem_self (hbound _ haM))
  · exact hl

/-- **Source:** Jech, Chapter 5, equation (5.20), p.56.
**Statement:** Without eventual continuum constancy below an infinite cardinal, continuum is gimel of bounded continuum.
**Proof:** Substitute the cofinality equality into Theorem 5.16(iii).
**Formalization:** The gimel argument is the actual supremum cardinal, whose cofinality was computed by an internal graph. -/
theorem continuum_eq_gimel_below_of_not_eventual (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (he : ¬ IsEventuallyConstantContinuum hAC k) :
    continuum hAC k = gimel hAC (continuumBelow hAC k) := by
  rw [continuum_cofinality_equation hAC hk hω]
  unfold gimel
  rw [continuumBelow_cofinality_of_not_eventual hAC hk hω he]

/-- **Source:** Jech, Chapter 5, exact Corollary 5.18(iii), p.56.
**Statement:** At a limit cardinal with no eventual continuum plateau, continuum is gimel of bounded continuum.
**Proof:** Apply the proved nonconstant formula to the infinite cardinal represented by the limit aleph index.
**Formalization:** Preserves both hypotheses of the source's third case. -/
theorem continuum_limit_nonconstant_formula (hAC : AxiomOfChoice V) {k : V}
    (hk : IsLimitCardinal k) (he : ¬ IsEventuallyConstantContinuum hAC k) :
    continuum hAC k = gimel hAC (continuumBelow hAC k) := by
  obtain ⟨a, ha, rfl⟩ := hk
  exact continuum_eq_gimel_below_of_not_eventual hAC (aleph_cardinal ha.1) (omega_subset_aleph ha.1) he

end Jech.Chapter05
