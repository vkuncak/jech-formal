import Jech.Chapter08.Stationary
import Jech.Chapter05.IndexedCardinalBounds
import Jech.Chapter05.UnionBounds
import Jech.Chapter05.ContinuumFunction
import Jech.Chapter03.CofinalityExamples

/-!
# Counting almost disjoint families

## Eventual disagreement and recoverable restrictions

In this part of the chapter two functions on a limit ordinal
$\lambda$ are **almost disjoint** when they disagree at every
coordinate beyond some bound. Thus their graphs have bounded
intersection in the coordinate direction. A family is almost
disjoint when every pair of distinct members has this property.

An unbounded restriction determines a member of such a family:
if two functions agree on an unbounded set, they cannot disagree
eventually. In particular, a stationary restriction determines
the function. This is the uniqueness behind the counting
argument in Lemma 8.16.

Let $\langle\kappa_i:i<\lambda\rangle$ be a strictly
increasing continuous sequence of cardinals cofinal in
$\kappa$. A function whose value at a stationary set of
coordinates lies below $\kappa_i$ is bounded on some stationary
subset. At positive limit coordinates, continuity places each
value below an earlier $\kappa_j$. Choose the least such
earlier index and press it down. A constant index bounds all the
values on the resulting stationary fibre.

The formal development treats an arbitrary regular uncountable
$\lambda$. The book's example $\lambda=\omega_1$ and
$\kappa_i=\aleph_i$ will be a specialization of the same
proved statement.

<details class="proof" markdown="1">
<summary>Why an unbounded restriction determines the function</summary>

If distinct functions disagree from coordinate $a$ onward, an
unbounded set contains a coordinate strictly above $a$. Agreement
there contradicts eventual disagreement. No enumeration or
selection of the unbounded set is needed.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, almost disjoint functions before Lemma 8.15, p.97.
**Definition:** Two functions disagree eventually when their values are different at every coordinate from some ordinal bound onward.
**Rationale:** This is the source's almost-disjointness convention for function graphs.
**Formalization:** The bound and all tested coordinates belong to the actual ordinal domain. -/
def IsEventuallyDifferentOn (l f g : V) : Prop :=
  ∃ a, a ∈ˢ l ∧ ∀ i, i ∈ˢ l → a ⊆ˢ i → value f i ≠ value g i

/-- **Source:** Jech, Chapter 8, almost disjoint families, p.97.
**Definition:** Distinct members of the family disagree eventually on the specified ordinal domain.
**Rationale:** This is the family hypothesis in Lemmas 8.15 and 8.16.
**Formalization:** Functionality and the exact common domain are supplied by later product-membership assumptions. -/
def IsEventuallyDifferentFamily (l F : V) : Prop :=
  ∀ f, f ∈ˢ F → ∀ g, g ∈ˢ F → f ≠ g → IsEventuallyDifferentOn l f g

/-- **Source:** Jech, Chapter 8, injectivity of the restriction correspondence in Lemma 8.16, p.98.
**Statement:** Members of an eventually different family that agree on a cofinal set are equal.
**Proof:** A cofinal coordinate above their alleged disagreement bound contradicts agreement there.
**Formalization:** Uses exact pointwise equality of evaluations on the supplied internal set. -/
theorem IsEventuallyDifferentFamily.eq_of_cofinal_agreement {l F f g S : V}
    (hF : IsEventuallyDifferentFamily l F) (hl : IsOrdinal l)
    (hf : f ∈ˢ F) (hg : g ∈ˢ F) (hS : IsCofinalSubset S l)
    (he : ∀ i, i ∈ˢ S → value f i = value g i) : f = g := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨a, ha, hd⟩ := hF f hf g hg hne
  obtain ⟨i, hi, hai⟩ := (cofinalSubset_iff_above hl hS.1).mp hS a ha
  exact hd i (hS.1 i hi) ((hl.mem (hS.1 i hi)).subset_of_mem hai) (he i hi)

/-- **Source:** Jech, Chapter 8, stationary restriction coding in Lemma 8.16, p.98.
**Statement:** Agreement on a stationary set determines a member of an eventually different family.
**Proof:** A stationary subset of a limit ordinal is cofinal; use the preceding uniqueness result.
**Formalization:** No restriction graph is replaced by an external function equality. -/
theorem IsEventuallyDifferentFamily.eq_of_stationary_agreement {l F f g S : V}
    (hF : IsEventuallyDifferentFamily l F) (hl : IsLimitOrdinal l)
    (hf : f ∈ˢ F) (hg : g ∈ˢ F) (hS : IsStationary l S)
    (he : ∀ i, i ∈ˢ S → value f i = value g i) : f = g :=
  hF.eq_of_cofinal_agreement hl.1 hf hg (hS.unbounded hl) he

/-- **Source:** Jech, Chapter 8, normal cardinal sequence in Lemma 8.14 and its general family bounds, pp.96–98.
**Definition:** A normal cofinal cardinal sequence is an internal increasing cofinal sequence of cardinals, continuous at every positive limit index.
**Rationale:** Separates the sequence's structural assumptions from the additional power bounds used by Silver's argument.
**Formalization:** The sequence graph, domain, values, and earlier-value suprema are actual sets. -/
structure IsNormalCardinalSequence (K l k : V) : Prop where
  cofinal : IsIncreasingCofinalSequence K l k
  cardinal : ∀ i, i ∈ˢ l → IsCardinal (value K i)
  continuous : ∀ a, a ∈ˢ l → IsLimitOrdinal a → a ≠ empty →
    value K a = sequenceSup (graph a (value K))

/-- **Source:** Jech, Chapter 8, index-size bound in the general Silver argument, pp.97–98.
**Statement:** The domain of a normal cardinal sequence is no larger than its ordinal target.
**Proof:** The increasing value assignment embeds its ordinal domain into the target, so compare inherited order types.
**Formalization:** Proves actual ordinal inclusion from the internal sequence certificate. -/
theorem IsNormalCardinalSequence.index_le {K l k : V}
    (hK : IsNormalCardinalSequence K l k) (hk : IsOrdinal k) : l ⊆ˢ k := by
  have h := orderType_le_of_increasing_assignment hK.cofinal.2.1.1.wellOrder hk (value K)
    (fun i hi => function_value_mem hK.cofinal.1.1 hi) hK.cofinal.2.2.2
  rwa [orderType_ordinal hK.cofinal.2.1.1] at h

/-- **Source:** Jech, Chapter 8, aleph example of a normal cardinal sequence, pp.97–98.
**Statement:** Restricting a normal cardinal-valued ordinal function to a positive limit gives a normal cofinal cardinal sequence.
**Proof:** Use its strictness and continuity; earlier restriction graphs agree on their exact domains.
**Formalization:** A faithful bridge from the established class-function presentation to an actual internal sequence. -/
theorem normalCardinalSequence_of_normalFunction {H : V → V}
    (hH : IsNormalOrdinalFunction H) (hc : ∀ a, IsOrdinal a → IsCardinal (H a))
    {l : V} (hl : IsLimitOrdinal l) (hln : l ≠ empty) :
    IsNormalCardinalSequence (graph l H) l (H l) := by
  refine ⟨normal_increasing_cofinal hH hl hln, ?_, ?_⟩
  · intro i hi
    rw [value_graph_on l H hi]
    exact hc i (hl.1.mem hi)
  · intro a ha hal han
    rw [value_graph_on l H ha]
    have he : graph a (value (graph l H)) = graph a H := by
      apply function_ext (graph_isFunction a _) (graph_isFunction a _)
        (by rw [dom_graph, dom_graph])
      intro i hi
      have hia : i ∈ˢ a := (dom_graph a (value (graph l H))) ▸ hi
      rw [value_graph_on a _ hia, value_graph_on a _ hia,
        value_graph_on l H (hl.1.transitive a i ha hia)]
    rw [he, sequenceSup_graph]
    exact hH.continuous a hal han

/-!
## A set of possible bounded records

To count stationary restrictions, first extend a bounded
restriction to the whole domain by giving it value zero elsewhere.
Record its original domain as well, so this extension loses no
information. The possible extended functions form the actual set

$$B=\bigcup_{i<\lambda}{}^\lambda\kappa_i.$$

If every $\kappa_i^\lambda\leq\kappa$, the index set has
size at most $\kappa$, and $\kappa$ is infinite, then
$|B|\leq\kappa$. If also $2^\lambda\leq\kappa$, there
are at most $\kappa$ pairs consisting of a subset of
$\lambda$ and a member of $B$. We will select one successful
pair for every function, prove the selected map injective, and
then apply this concrete carrier bound.

<details class="proof" markdown="1">
<summary>Counting the record carrier</summary>

Each function set in the union has its asserted power bound.
The family of such function sets is a Replacement image of the
index set, so its size is no larger. The infinite-cardinal union
bound gives $|B|\leq\kappa$. The binary characteristic-function
bijection identifies the cardinality of $\mathcal P(\lambda)$
with $2^\lambda$. Finally two sets of size at most an infinite
$\kappa$ have a product of size at most $\kappa$.

</details>
-/

/-- **Source:** Jech, Chapter 8, union of bounded function sets in Lemma 8.16, p.98.
**Definition:** The bounded-function carrier is the union of the full-domain function sets with bases along the sequence.
**Rationale:** It bounds every zero-extended bounded restriction used in the counting proof.
**Formalization:** An actual Union of a Replacement image of internal function-set carriers. -/
noncomputable def boundedFunctionFamily (l K : V) : V :=
  sUnion (image (fun i => functionSet l (value K i)) l)

/-- **Source:** Jech, Chapter 8, bounded-function carrier in Lemma 8.16, p.98.
**Statement:** A function belongs to the bounded carrier exactly when it maps the full domain into one sequence value.
**Proof:** Expand image and union membership and the internal function-set specification.
**Formalization:** Returns the actual bounding coordinate and exact function certificate. -/
theorem mem_boundedFunctionFamily {l K f : V} :
    f ∈ˢ boundedFunctionFamily l K ↔ ∃ i, i ∈ˢ l ∧ IsFunctionFrom f l (value K i) := by
  constructor
  · intro hf
    obtain ⟨A, hA, hfA⟩ := mem_sUnion.mp hf
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    exact ⟨i, hi, mem_functionSet.mp hfA⟩
  · rintro ⟨i, hi, hf⟩
    exact mem_sUnion.mpr ⟨functionSet l (value K i), mem_image.mpr ⟨i, hi, rfl⟩,
      mem_functionSet.mpr hf⟩

/-- **Source:** Jech, Chapter 8, bounded-function count in Lemma 8.16, p.98.
**Statement:** The union of full-domain function spaces injects into k when its index set and every member space do, and k is infinite.
**Proof:** Bound the image-indexed family and apply the established infinite-cardinal union theorem.
**Formalization:** The conclusion is an actual internal injection for the full union carrier. -/
theorem boundedFunctionFamily_cardinalLE (hAC : AxiomOfChoice V) {l K k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hlk : CardinalLE l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ⊆ˢ k) :
    CardinalLE (boundedFunctionFamily l K) k := by
  apply union_cardinalLE_infinite hAC hk hω
  · exact ((cardinality_le_iff hAC).mp
      (cardinality_image_le hAC l (fun i => functionSet l (value K i)))).trans hlk
  · intro A hA
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
    exact (cardinality_equinumerous hAC (functionSet l (value K i))).cardinalLE.trans
      (cardinalLE_of_subset (hp i hi))

/-- **Source:** Jech, Chapter 8, pairs coding stationary restrictions in Lemma 8.16, p.98.
**Definition:** The record carrier pairs a coordinate subset with a bounded full-domain function.
**Rationale:** The first component remembers the stationary restriction domain after zero extension.
**Formalization:** Uses the actual Kuratowski product of the power set and bounded-function carrier. -/
noncomputable def stationaryRestrictionCodes (l K : V) : V :=
  prod (power l) (boundedFunctionFamily l K)

/-- **Source:** Jech, Chapter 8, cardinality of restriction records, p.98.
**Statement:** The record carrier has size at most the infinite cardinal k under the binary-power and bounded-function estimates.
**Proof:** Bound both factors and use the infinite-cardinal product theorem.
**Formalization:** Converts the normalized continuum bound through the proved power-set cardinality identity. -/
theorem stationaryRestrictionCodes_cardinalLE (hAC : AxiomOfChoice V) {l K k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hlk : CardinalLE l k)
    (hbin : continuum hAC l ⊆ˢ k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ⊆ˢ k) :
    CardinalLE (stationaryRestrictionCodes l K) k := by
  apply cardinalProduct_le_infinite_cardinal hk hω
  · apply (cardinality_equinumerous hAC (power l)).cardinalLE.trans
    apply cardinalLE_of_subset
    rwa [continuum_eq_cardinality_power] at hbin
  · exact boundedFunctionFamily_cardinalLE hAC hk hω hlk hp

/-- **Source:** Jech, Chapter 8, injective stationary-restriction correspondence, p.98.
**Definition:** A successful record stores a stationary domain inside S and agrees there with the specified coordinate coding of the original function.
**Rationale:** Allows arbitrary coordinate injections into ordinal fibres while retaining recovery of original values.
**Formalization:** Its record is an actual ordered pair of a set and a function graph. -/
def IsStationaryRestrictionCode (l S : V) (E : V → V → V) (f c : V) : Prop :=
  ∃ T h, c = kpair T h ∧ IsStationary l T ∧ T ⊆ˢ S ∧
    ∀ i, i ∈ˢ T → value h i = E f i

/-- **Source:** Jech, Chapter 8, stationary restriction counting in Lemma 8.16, p.98.
**Statement:** An eventually different family has size at most k if every member has a stationary coded restriction bounded by one sequence value, and the record carrier has the stated k bound.
**Proof:** Extend each successful bounded restriction by zero, select one record per family member, and use eventual difference plus coordinate-code injectivity to prove the selected map injective.
**Formalization:** Proves the actual injection, including its internal record codomain and full domain; all simultaneous selections use the explicit AC premise. -/
theorem stationary_bounded_restrictions_cardinalLE (hAC : AxiomOfChoice V)
    {l K k F S : V} (hl : IsLimitOrdinal l) (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hlk : CardinalLE l k)
    (hbin : continuum hAC l ⊆ˢ k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ⊆ˢ k)
    (hKo : ∀ i, i ∈ˢ l → IsOrdinal (value K i))
    (hF : IsEventuallyDifferentFamily l F) (E : V → V → V)
    (hinj : ∀ i, i ∈ˢ S → ∀ f, f ∈ˢ F → ∀ g, g ∈ˢ F →
      E f i = E g i → value f i = value g i)
    (hbounded : ∀ f, f ∈ˢ F → ∃ T, IsStationary l T ∧ T ⊆ˢ S ∧
      ∃ b, b ∈ˢ l ∧ ∀ i, i ∈ˢ T → E f i ∈ˢ value K b) : CardinalLE F k := by
  classical
  have hex : ∀ f, f ∈ˢ F → ∃ c, c ∈ˢ stationaryRestrictionCodes l K ∧
      IsStationaryRestrictionCode l S E f c := by
    intro f hf
    obtain ⟨T, hT, hTS, b, hb, hbnd⟩ := hbounded f hf
    obtain ⟨i₀, hi₀⟩ := hT.inhabited hl
    have hz : (empty : V) ∈ˢ value K b :=
      (hKo b hb).zero_mem_iff.mpr (ne_empty_of_mem (hbnd i₀ hi₀))
    let h := graph l (fun i => if i ∈ˢ T then E f i else empty)
    have hh : IsFunctionFrom h l (value K b) := by
      apply graph_isFunctionFrom
      intro i _
      split
      · exact hbnd i ‹i ∈ˢ T›
      · exact hz
    refine ⟨kpair T h, kpair_mem_prod.mpr ⟨mem_power.mpr hT.subset,
      mem_boundedFunctionFamily.mpr ⟨b, hb, hh⟩⟩, T, h, rfl, hT, hTS, ?_⟩
    intro i hi
    rw [show value h i = (if i ∈ˢ T then E f i else empty) from
      value_graph_on l _ (hT.subset i hi), ite_eq_left hi]
  obtain ⟨q, hq, hqspec⟩ := hAC.select F (stationaryRestrictionCodes l K)
    (IsStationaryRestrictionCode l S E) hex
  have hFC : CardinalLE F (stationaryRestrictionCodes l K) := by
    refine ⟨graph F (value q), graph_isInjectionFrom (fun f hf => function_value_mem hq hf) ?_⟩
    intro f g hf hg he
    obtain ⟨T, h, hpair, hT, hTS, hmatch⟩ := hqspec f hf
    obtain ⟨T', h', hpair', hT', hTS', hmatch'⟩ := hqspec g hg
    have hpp := kpair_inj (hpair.symm.trans (he.trans hpair'))
    cases hpp.1
    cases hpp.2
    apply hF.eq_of_stationary_agreement hl hf hg hT
    intro i hi
    exact hinj i (hTS i hi) f hf g hg ((hmatch i hi).symm.trans (hmatch' i hi))
  exact hFC.trans (stationaryRestrictionCodes_cardinalLE hAC hk hω hlk hbin hp)

/-!
## Pressing the moving bounds down

At a positive limit coordinate $a$, continuity says
$\kappa_a=\sup_{b<a}\kappa_b$. A value below
$\kappa_a$ therefore lies below some earlier $\kappa_b$.
Selecting the least such $b$ gives a regressive internal map on
the stationary set of relevant limit coordinates. Fodor's
theorem makes $b$ constant on a stationary fibre.

<details class="proof" markdown="1">
<summary>The stationary boundedness step</summary>

Intersect the given stationary set with the club of positive
limit ordinals. At each retained coordinate, use continuity to
find a successful earlier index and take the least one. Its
strict inequality is regressiveness; its success property bounds
the original value. Press down this graph. On the constant fibre
the same earlier cardinal bounds every coded value.

</details>
-/

/-- **Source:** Jech, Chapter 8, Fodor step in Lemma 8.16, p.98.
**Statement:** Values lying below their normal-sequence coordinate bounds on a stationary set are bounded by one fixed sequence value on a stationary subset.
**Proof:** At positive limit coordinates choose the least successful earlier bound and apply Fodor to that internal regressive graph.
**Formalization:** Produces the actual stationary subset and bounding coordinate in the general regular-uncountable domain. -/
theorem stationary_bounded_on_normal_cardinals (hAC : AxiomOfChoice V)
    {l K k S : V} (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hK : IsNormalCardinalSequence K l k) (hS : IsStationary l S)
    (E : V → V) (hE : ∀ a, a ∈ˢ S → E a ∈ˢ value K a) :
    ∃ T, IsStationary l T ∧ T ⊆ˢ S ∧
      ∃ b, b ∈ˢ l ∧ ∀ a, a ∈ˢ T → E a ∈ˢ value K b := by
  let C := limitPoints l l
  have hC : IsClub l C := isClub_limitPoints hl hu (isClub_whole hK.cofinal.2.1).unbounded
  let S₀ := inter S C
  have hS₀ : IsStationary l S₀ := hS.inter_club hC hl hu
  have hbefore : ∀ a, a ∈ˢ S₀ → ∃ b, b ∈ˢ a ∧ E a ∈ˢ value K b := by
    intro a ha
    have haa := mem_inter.mp ha
    have hp := (mem_limitPoints.mp haa.2).2
    have hm := hE a haa.1
    rw [hK.continuous a (hS₀.subset a ha) hp.1 hp.2.1] at hm
    obtain ⟨b, hb, hEb⟩ := (mem_sequenceSup (graph_isFunction a (value K))).mp hm
    rw [dom_graph] at hb
    rw [value_graph_on a _ hb] at hEb
    exact ⟨b, hb, hEb⟩
  let G := fun a => ordinalLeast a (fun b => E a ∈ˢ value K b)
  have hG : ∀ a, a ∈ˢ S₀ → G a ∈ˢ a ∧ E a ∈ˢ value K (G a) := by
    intro a ha
    have h := ordinalLeast_spec (hl.1.ordinal.mem (hS₀.subset a ha))
      (fun b => E a ∈ˢ value K b) (hbefore a ha)
    exact ⟨h.1, h.2.1⟩
  let f := graph S₀ G
  have hf : IsRegressiveOn f S₀ := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [show value f a = G a from value_graph_on S₀ G ha]
      exact (hl.1.ordinal.mem (hS₀.subset a ha)).mem (hG a ha).1
    · intro a ha _
      rw [show value f a = G a from value_graph_on S₀ G ha]
      exact (hG a ha).1
  obtain ⟨b, hb, hT⟩ := fodor_fibre hAC hl hu hS₀ hf
  refine ⟨stationaryFiber f S₀ b, hT,
    Subset.trans sep_subset (inter_subset_left S C), b, hb, ?_⟩
  intro a ha
  have hh := mem_stationaryFiber.mp ha
  have he : G a = b := (value_graph_on S₀ G hh.1).symm.trans hh.2
  have hbound := (hG a hh.1).2
  rwa [he] at hbound

/-- **Source:** Jech, Chapter 8, binary-power bound in Lemma 8.16, p.98.
**Statement:** The normal-sequence power bounds also bound the binary power of the index domain.
**Proof:** Cofinality supplies a sequence value containing two; monotonicity of the base bounds the binary function space by that coordinate power.
**Formalization:** The finite initial sequence values cause no problem because one sufficiently large coordinate is explicitly obtained. -/
theorem IsNormalCardinalSequence.binary_power_le (hAC : AxiomOfChoice V)
    {K l k : V} (hK : IsNormalCardinalSequence K l k)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ⊆ˢ k) :
    continuum hAC l ⊆ˢ k := by
  obtain ⟨i, hi, htwo⟩ := (cofinalMap_iff_above hk.ordinal hK.cofinal.1.1).mp
    hK.cofinal.1 (vnat 2) (hω _ (vnat_mem_omega 2))
  exact Subset.trans (cardinalPow_mono_base hAC l
    (cardinalLE_of_subset ((hK.cardinal i hi).ordinal.subset_of_mem htwo))) (hp i hi)

/-- **Source:** Jech, Chapter 8, equation (8.9) and its general-cofinality version, p.98.
**Definition:** The bounded-coordinate set consists of indices where the product fibre injects into the corresponding cardinal-sequence value.
**Rationale:** This is exactly the stationary local size hypothesis of Lemma 8.16.
**Formalization:** Uses actual internal injection comparison, so fibres may be arbitrary sets. -/
noncomputable def coordinateBoundSet (l A K : V) : V :=
  sep l (fun i => CardinalLE (value A i) (value K i))

/-- **Source:** Jech, Chapter 8, local bound membership in (8.9), p.98.
**Statement:** Membership gives the coordinate bound and the corresponding fibre-size comparison.
**Proof:** Expand Separation.
**Formalization:** Returns the actual CardinalLE proposition needed to select an injection graph. -/
theorem mem_coordinateBoundSet {l A K i : V} :
    i ∈ˢ coordinateBoundSet l A K ↔ i ∈ˢ l ∧ CardinalLE (value A i) (value K i) := mem_sep

/-!
## Lemma 8.16 in arbitrary regular uncountable cofinality

Suppose the coordinates where $|A_i|\leq\kappa_i$ form a
stationary set, and $F$ is an almost disjoint family in
$\prod_{i<\lambda}A_i$. If
$\kappa_i^\lambda\leq\kappa$ for every coordinate, then
$|F|\leq\kappa$. This slightly stronger bound uses non-strict
power bounds; in the source they are all strictly below
$\kappa$.

The fibres need not originally be sets of ordinals. On the
stationary coordinate set, choose actual injections
$A_i\hookrightarrow\kappa_i$. For each $f\in F$, the
coded values are bounded on a stationary subset by the preceding
pressing-down argument. Store that subset and its zero-extended
bounded function. Equal records give equal coded values there;
coordinate injectivity recovers the original values, and eventual
disagreement then recovers $f$ itself.

<details class="proof" markdown="1">
<summary>Complete counting proof, including fibre recoding</summary>

All coordinate-injection candidates fit in one product power set,
so the stated AC premise selects one injection graph at each good
coordinate. The selected graphs supply the coordinate coding.
The stationary boundedness lemma gives a successful bounded
record for each family member. AC selects one such record from
the previously constructed record carrier.

If two selected records agree, their domains and extended
functions agree by ordered-pair injectivity. On that stationary
domain, coordinate-injection injectivity makes the original
functions agree. They are equal by the family hypothesis. Thus
the selection is an internal injection into a carrier of size at
most $\kappa$, proving the assertion. No assertion that arbitrary
family members possess a canonical stationary subset is needed.

</details>
-/

/-- **Source:** Jech, Chapter 8, Lemma 8.16 in the general form required for Lemma 8.14, pp.97–98.
**Statement:** An eventually different family in an indexed product has size at most k when its fibres are bounded by a normal cofinal cardinal sequence on a stationary set and the coordinate powers are at most k.
**Proof:** Select actual coordinate injections, press each coded function down to a stationary bounded restriction, and apply the proved injective record count.
**Formalization:** Proves the full regular-uncountable-domain result for arbitrary set fibres, with exact internal product, injection, and record carriers.
**Axiom note:** All coordinate and record selections are supplied through the explicit AxiomOfChoice parameter. -/
theorem silver_family_bound (hAC : AxiomOfChoice V) {l K k A F : V}
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hK : IsNormalCardinalSequence K l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ⊆ˢ k)
    (hF : F ⊆ˢ indexedProduct l A) (hdiff : IsEventuallyDifferentFamily l F)
    (hS : IsStationary l (coordinateBoundSet l A K)) : CardinalLE F k := by
  let S := coordinateBoundSet l A K
  obtain ⟨B, _, hB⟩ := choose_fibre_injections hAC
    (show ∀ i, i ∈ˢ S → CardinalLE (value A i) (value K i) from
      fun _ hi => (mem_coordinateBoundSet.mp hi).2)
  let E := fun f i => value (value B i) (value f i)
  apply stationary_bounded_restrictions_cardinalLE hAC (S := S) hK.cofinal.2.1 hk hω
    (cardinalLE_of_subset (hK.index_le hk.ordinal)) (hK.binary_power_le hAC hk hω hp) hp
    (fun i hi => (hK.cardinal i hi).ordinal) hdiff E
  · intro i hi f hf g hg he
    have hil := (mem_coordinateBoundSet.mp hi).1
    exact (hB i hi).value_injective ((mem_indexedProduct.mp (hF f hf)).2.2 i hil)
      ((mem_indexedProduct.mp (hF g hg)).2.2 i hil) he
  · intro f hf
    apply stationary_bounded_on_normal_cardinals hAC hl hu hK hS (E f)
    intro i hi
    exact function_value_mem (hB i hi).1
      ((mem_indexedProduct.mp (hF f hf)).2.2 i (mem_coordinateBoundSet.mp hi).1)

/-- **Source:** Jech, Chapter 8, general form of Lemma 8.16, pp.97–98.
**Statement:** Under the source's strict coordinate-power bounds, the same eventually different product family has size at most k.
**Proof:** Each strict bound gives the non-strict bound required by the stronger family theorem.
**Formalization:** Keeps the full arbitrary regular uncountable domain rather than only the omega-one illustration. -/
theorem lemma_8_16_general (hAC : AxiomOfChoice V) {l K k A F : V}
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hK : IsNormalCardinalSequence K l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ∈ˢ k)
    (hF : F ⊆ˢ indexedProduct l A) (hdiff : IsEventuallyDifferentFamily l F)
    (hS : IsStationary l (coordinateBoundSet l A K)) : CardinalLE F k :=
  silver_family_bound hAC hl hu hk hω hK (fun i hi => hk.ordinal.subset_of_mem (hp i hi))
    hF hdiff hS

/-!
### The omega-one instance printed in the book

Put $\lambda=\omega_1$, $\kappa=\aleph_{\omega_1}$,
and $\kappa_i=\aleph_i$. Under
$\aleph_i^{\aleph_1}<\aleph_{\omega_1}$ for every
$i<\omega_1$, if $F\subseteq\prod_{i<\omega_1}A_i$ is
almost disjoint and
$\{i<\omega_1:|A_i|\leq\aleph_i\}$ is stationary,
then $|F|\leq\aleph_{\omega_1}$. This is exactly Lemma
8.16 and equation (8.9). The general theorem above supplies its
proof; normality of the aleph function supplies the sequence.
-/

/-- **Source:** Jech, Chapter 8, Lemma 8.16 and equation (8.9), p.98.
**Statement:** The printed omega-one almost-disjoint-family hypotheses imply the exact aleph-omega-one bound.
**Proof:** Specialize the general theorem to the actual graph of the aleph sequence on omega one; successor-cardinal regularity gives the domain hypothesis.
**Formalization:** Omega one is the existing aleph at successor zero, and the good-coordinate set is the exact separated set printed in (8.9). -/
theorem lemma_8_16 (hAC : AxiomOfChoice V) {A F : V}
    (hp : ∀ i, i ∈ˢ aleph (vsucc (empty : V)) →
      cardinalPow hAC (aleph i) (aleph (vsucc empty)) ∈ˢ aleph (aleph (vsucc empty)))
    (hF : F ⊆ˢ indexedProduct (aleph (vsucc empty)) A)
    (hdiff : IsEventuallyDifferentFamily (aleph (vsucc empty)) F)
    (hS : IsStationary (aleph (vsucc empty))
      (sep (aleph (vsucc empty)) (fun i => CardinalLE (value A i) (aleph i)))) :
    CardinalLE F (aleph (aleph (vsucc empty))) := by
  let l : V := aleph (vsucc empty)
  have hlo : IsOrdinal l := aleph_ordinal ordinal_empty.succ
  have hll : IsLimitOrdinal l := aleph_isLimit ordinal_empty.succ
  have hln : l ≠ empty := aleph_ne_zero ordinal_empty.succ
  have hlr : IsRegularCardinal l := aleph_succ_regular hAC ordinal_empty
  have hu : (omega : V) ∈ˢ l := by
    dsimp [l]
    rw [aleph_succ ordinal_empty, aleph_zero]
    exact cardinalSuccessor_gt ordinal_omega
  have hK := normalCardinalSequence_of_normalFunction aleph_normal
    (fun _ hi => aleph_cardinal hi) hll hln
  have hpK : ∀ i, i ∈ˢ l → cardinalPow hAC (value (graph l aleph) i) l ∈ˢ aleph l := by
    intro i hi
    rw [value_graph_on l aleph hi]
    exact hp i hi
  apply lemma_8_16_general hAC hlr hu (aleph_cardinal hlo) (omega_subset_aleph hlo) hK hpK hF hdiff
  have he : coordinateBoundSet l A (graph l aleph) =
        sep l (fun i => CardinalLE (value A i) (aleph i)) := by
      apply ext
      intro i
      rw [mem_coordinateBoundSet, mem_sep]
      constructor
      · rintro ⟨hi, hh⟩
        rw [value_graph_on l aleph hi] at hh
        exact ⟨hi, hh⟩
      · rintro ⟨hi, hh⟩
        refine ⟨hi, ?_⟩
        rwa [value_graph_on l aleph hi]
  rw [he]
  exact hS

end Jech.Chapter08
