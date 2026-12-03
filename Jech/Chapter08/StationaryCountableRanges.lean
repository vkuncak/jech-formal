import Jech.Chapter08.ClosedRangeTools
import Jech.Chapter05.UnionBounds

/-!
# Exercise 8.5: countable closed ranges in stationary sets

**Statement.** Every stationary subset $S$ of $\omega_1$
contains a closed ordinal range of every countable length.
More strongly, the range can be placed entirely above any
prescribed $\gamma<\omega_1$.

At a nonzero limit length, “closed range” means the range of a
continuous increasing enumeration: the range is closed below
its supremum. A bounded set of limit order type cannot at the
same time omit its supremum and be closed in all of
$\omega_1$. The proof below also constructs globally closed,
bounded sets with an endpoint and arbitrarily large countable
order type, then extracts the exact initial length. This makes
the endpoint convention explicit.

## Long closed blocks first

For each countable ordinal $\alpha$ and each starting bound,
we first find a closed bounded subset of $S$, entirely above
that bound, whose order type is greater than $\alpha$.
The final step takes the initial segment of length $\alpha$
in its canonical increasing enumeration.

<details class="proof" markdown="1">
<summary>Solution by induction with a repaired limit step</summary>

A singleton handles zero. At a successor stage, take an already
constructed closed bounded block and adjoin a later point of
$S$. This strictly increases the order type.

At a countable limit $\alpha$, choose earlier blocks uniformly
for every smaller target length and every starting bound. For
each starting bound, their countably many suprema have a bound
below $\omega_1$. A closure point of this bounding function
has all the relevant earlier blocks available below it. Meet
that closure-point club, the limit-ordinal club, and a final
segment with the stationary set; call the resulting point
$\delta$.

Choose increasing cofinal omega-sequences in $\alpha$ and
$\delta$. At stage $n$, use a block long enough for the
$n$-th target length, above the $n$-th starting bound and below
$\delta$. The blocks eventually lie above every smaller
ordinal, so their union together with $\delta$ is closed.
Its order type is at least each block's order type, hence at
least $\alpha$ before the endpoint is adjoined and greater
than $\alpha$ afterwards.

We do not identify an arbitrary sum of the chosen block lengths
with $\alpha$. That identification in a literal reading of
the printed hint can fail: lengths $\omega+n+1$ tend to
$\omega\cdot2$, but their omega-sum is $\omega^2$.
Constructing a sufficiently long closed set and then taking an
initial segment avoids that issue and proves the stated exact
length.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, the strengthened induction in Exercise 8.5, p.103.
**Definition:** A long closed block is closed and bounded in k, lies in S strictly above g, and has inherited order type greater than a.
**Rationale:** A lower length bound suffices for exact-length truncation and avoids an unjustified ordinal-sum equality at limit stages.
**Formalization:** The block is an actual set; boundedness and length use the existing union and internal order-type constructions. -/
structure IsClosedOrdinalBlock (k S a g B : V) : Prop where
  closed : IsClosedIn k B
  subset_target : B ⊆ˢ S
  bounded : sUnion B ∈ˢ k
  above : ∀ x, x ∈ˢ B → g ∈ˢ x
  length : a ∈ˢ orderType Mem B

private theorem block_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem block_union_endpoint_sup {U d : V} (hd : IsOrdinal d) (hU : U ⊆ˢ d) :
    sUnion (binUnion U (sing d)) = d := by
  apply Subset.antisymm
  · apply union_subset_iff.mpr
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hd.subset_of_mem (hU x hx)
    · exact (mem_sing.mp hx).symm ▸ Subset.refl d
  · intro x hx
    exact mem_sUnion.mpr ⟨d, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hx⟩

/-- **Source:** Jech, Chapter 8, the nontrivial limit construction in Exercise 8.5, p.103.
**Statement:** If arbitrarily high long closed blocks exist for every smaller target below a countable nonzero limit, they also exist for that limit.
**Proof:** Select the earlier blocks, close below a stationary limit point under their countable bounds, and combine blocks along two cofinal omega-sequences before adjoining that endpoint.
**Formalization:** Uniform choices are bounded by the power set of omega one, and the final length comparison uses inclusion of actual ordered subsets.
**Axiom note:** Simultaneous selection and regularity of omega one are derived using the explicit AC premise. -/
theorem stationary_closedBlock_limit (hAC : AxiomOfChoice V) {S a : V}
    (hS : IsStationary (cardinalSuccessor omega) S) (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (haK : a ∈ˢ cardinalSuccessor (omega : V))
    (ih : ∀ b, b ∈ˢ a → ∀ g, g ∈ˢ cardinalSuccessor (omega : V) →
      ∃ B, IsClosedOrdinalBlock (cardinalSuccessor omega) S b g B) :
    ∀ g, g ∈ˢ cardinalSuccessor (omega : V) →
      ∃ B, IsClosedOrdinalBlock (cardinalSuccessor omega) S a g B := by
  let K := cardinalSuccessor (omega : V)
  have hK := cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl (omega : V))
  have hKO : IsOrdinal K := hK.1.ordinal
  have hKL : IsLimitOrdinal K := infinite_cardinal_isLimit hK.1
    ((ordinal_infinite_iff_omega_subset hKO).mpr hK.2.1)
  have hu : (omega : V) ∈ˢ K := cardinalSuccessor_gt ordinal_omega
  have hKn : K ≠ empty := ne_empty_of_mem hu
  obtain ⟨t, ht, htSpec⟩ := hAC.select (prod a K) (power K)
    (fun p B => IsClosedOrdinalBlock K S (pairFirst p) (pairSecond p) B) (by
      intro p hp
      obtain ⟨b, hb, g, hg, rfl⟩ := mem_prod.mp hp
      obtain ⟨B, hB⟩ := ih b hb g hg
      refine ⟨B, mem_power.mpr hB.closed.subset, ?_⟩
      simpa only [pairFirst_kpair, pairSecond_kpair] using hB)
  let B := fun b g => value t (kpair b g)
  have hB : ∀ b, b ∈ˢ a → ∀ g, g ∈ˢ K → IsClosedOrdinalBlock K S b g (B b g) := by
    intro b hb g hg
    have h := htSpec (kpair b g) (kpair_mem_prod.mpr ⟨hb, hg⟩)
    simpa only [pairFirst_kpair, pairSecond_kpair] using h
  let q := fun g => graph a (fun b => sUnion (B b g))
  have hq : ∀ g, g ∈ˢ K → IsFunctionFrom (q g) a K :=
    fun g hg => graph_isFunctionFrom (fun b hb => (hB b hb g hg).bounded)
  let H := fun g => vsucc (sequenceSup (q g))
  have hH : ∀ g, g ∈ˢ K → H g ∈ˢ K := by
    intro g hg
    exact hKL.succ_mem (small_domain_bounded hKL hKn (hK.2.2.symm ▸ haK) (hq g hg)).2
  let G := graph K H
  have hG : IsFunctionFrom G K K := graph_isFunctionFrom hH
  intro g hg
  let C := Jech.Chapter01.inter (closurePoints K G)
    (Jech.Chapter01.inter (limitOrdinals K) (finalSegment K g))
  have hC : IsClub K C := (closurePoints_isClub hK hu hG).inter
    ((isClub_limitOrdinals hK hu).inter (isClub_finalSegment hKL hg) hK hu) hK hu
  obtain ⟨d, hdS, hdC⟩ := hS.meets C hC
  have hdK : d ∈ˢ K := hS.subset d hdS
  have hdO := hKO.mem hdK
  have hdClosure := mem_closurePoints.mp (mem_inter.mp hdC).1
  have hdLimit : IsLimitOrdinal d := (mem_sep.mp (mem_inter.mp (mem_inter.mp hdC).2).1).2
  have hgd : g ∈ˢ d := (mem_finalSegment.mp (mem_inter.mp (mem_inter.mp hdC).2).2).2
  have hdne : d ≠ empty := ne_empty_of_mem hgd
  have hBbelow : ∀ b, b ∈ˢ a → ∀ j, j ∈ˢ d → B b j ⊆ˢ d := by
    intro b hb j hj x hx
    have hjK := hKO.transitive _ _ hdK hj
    have hsO := (ordinal_sup_of_function hKO (hq j hjK)).1
    have hs := value_subset_sequenceSup (hq j hjK).1 ((hq j hjK).2.1.symm ▸ hb)
    rw [show value (q j) b = sUnion (B b j) from value_graph_on _ _ hb] at hs
    have hxO := hKO.mem ((hB b hb j hjK).closed.subset x hx)
    have hxsub : x ⊆ˢ sequenceSup (q j) := Subset.trans (subset_union_of_mem hx) hs
    have hxH : x ∈ˢ H j := by
      rcases (hxO.subset_iff hsO).mp hxsub with he | hm
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl hm)
    have hHd := hdClosure.2 j hj
    rw [show value G j = H j from value_graph_on _ _ hjK] at hHd
    exact hdO.transitive _ _ hHd hxH
  obtain ⟨r, hr⟩ := countableLimit_cofinal_sequence ha han haK
  obtain ⟨s, hs⟩ := countableLimit_cofinal_sequence hdLimit hdne hdK
  let start := fun n => ordinalMax g (value s n)
  have hstart : ∀ n, n ∈ˢ (omega : V) → start n ∈ˢ d := by
    intro n hn
    exact (ordinalMax_mem_iff (hdO.mem hgd) (hdO.mem (function_value_mem hs.1.1 hn)) hdO).mpr
      ⟨hgd, function_value_mem hs.1.1 hn⟩
  let f := graph (omega : V) (fun n => B (value r n) (start n))
  have hblocks : ∀ n, n ∈ˢ (omega : V) →
      IsClosedOrdinalBlock K S (value r n) (start n) (value f n) := by
    intro n hn
    rw [show value f n = B (value r n) (start n) from value_graph_on _ _ hn]
    exact hB _ (function_value_mem hr.1.1 hn) _ (hKO.transitive _ _ hdK (hstart n hn))
  have hf : IsFunctionFrom f omega (power K) := graph_isFunctionFrom (by
    intro n hn
    exact mem_power.mpr (hB _ (function_value_mem hr.1.1 hn) _
      (hKO.transitive _ _ hdK (hstart n hn))).closed.subset)
  have hbelow : ∀ n, n ∈ˢ (omega : V) → value f n ⊆ˢ d := by
    intro n hn
    rw [show value f n = B (value r n) (start n) from value_graph_on _ _ hn]
    exact hBbelow _ (function_value_mem hr.1.1 hn) _ (hstart n hn)
  have htail : ∀ x, x ∈ˢ d → ∃ N, N ∈ˢ (omega : V) ∧
      ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → ∀ y, y ∈ˢ value f n → x ∈ˢ y := by
    intro x hx
    have hxSup : x ∈ˢ sequenceSup s := hs.1.2.symm ▸ hx
    obtain ⟨N, hND, hxN⟩ := (mem_sequenceSup hs.1.1.1).mp hxSup
    have hN := hs.1.1.2.1 ▸ hND
    refine ⟨N, hN, ?_⟩
    intro n hn hNn y hy
    have hvals : value s N ⊆ˢ value s n := by
      rcases ((ordinal_natural hN).subset_iff (ordinal_natural hn)).mp hNn with he | hm
      · exact he ▸ Subset.refl _
      · exact (hdO.mem (function_value_mem hs.1.1 hn)).subset_of_mem (hs.2.2.2 N hN n hn hm)
    have hxStart : x ∈ˢ start n := mem_binUnion.mpr (Or.inr (hvals x hxN))
    exact (hdO.mem (hbelow n hn y hy)).transitive _ _ ((hblocks n hn).above y hy) hxStart
  let U := sequenceSup f
  have hUd : U ⊆ˢ d := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hf.1).mp hx
    exact hbelow n (hf.2.1 ▸ hn) x hxn
  let D := binUnion U (sing d)
  have hDclosed : IsClosedIn K D := closedRange_omega_blocks hKO hdK hf
    (fun n hn => (hblocks n hn).closed) hbelow htail
  have hDa : a ∈ˢ orderType Mem D := by
    have hUK : U ⊆ˢ K := Subset.trans hUd (hKO.subset_of_mem hdK)
    have hUO := orderType_isOrdinal (hKO.wellOrder.mono hUK)
    have hDO := orderType_isOrdinal (hKO.wellOrder.mono hDclosed.subset)
    have haU : a ⊆ˢ orderType Mem U := by
      intro b hb
      have hbSup : b ∈ˢ sequenceSup r := hr.1.2.symm ▸ hb
      obtain ⟨n, hnD, hbn⟩ := (mem_sequenceSup hr.1.1.1).mp hbSup
      have hn := hr.1.1.2.1 ▸ hnD
      have hBnU : value f n ⊆ˢ U := value_subset_sequenceSup hf.1 (hf.2.1.symm ▸ hn)
      have hmono := ordinalSubset_orderType_mono hKO hUK hBnU
      have hBnO := orderType_isOrdinal (hKO.wellOrder.mono (hblocks n hn).closed.subset)
      exact hmono b (hBnO.transitive _ _ (hblocks n hn).length hbn)
    exact block_le_lt ha.1 hUO hDO haU (orderType_adjoin_endpoint hKO hdK hUd)
  refine ⟨D, hDclosed, ?_, ?_, ?_, hDa⟩
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hf.1).mp hx
      exact (hblocks n (hf.2.1 ▸ hn)).subset_target x hxn
    · exact (mem_sing.mp hx) ▸ hdS
  · rw [block_union_endpoint_sup hdO hUd]
    exact hdK
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup hf.1).mp hx
      have hn := hf.2.1 ▸ hnD
      exact block_le_lt (hdO.mem hgd)
        (ordinal_max (hdO.mem hgd) (hdO.mem (function_value_mem hs.1.1 hn)))
        (hdO.mem (hbelow n hn x hxn)) (subset_binUnion_left _ _) ((hblocks n hn).above x hxn)
    · exact (mem_sing.mp hx) ▸ hgd

/-- **Source:** Jech, Chapter 8, strengthened induction for Exercise 8.5, p.103.
**Statement:** A stationary subset of omega one has closed bounded blocks above every prescribed bound and of order type exceeding every prescribed countable ordinal.
**Proof:** Transfinite induction uses a singleton at zero, adjoining a later stationary point at successors, and the checked closure-point block construction at nonzero limits.
**Formalization:** Returns an actual globally closed bounded subset; exact initial lengths are extracted separately. -/
theorem stationary_closedBlocks (hAC : AxiomOfChoice V) {S a g : V}
    (hS : IsStationary (cardinalSuccessor omega) S)
    (ha : a ∈ˢ cardinalSuccessor (omega : V)) (hg : g ∈ˢ cardinalSuccessor (omega : V)) :
    ∃ B, IsClosedOrdinalBlock (cardinalSuccessor omega) S a g B := by
  let K := cardinalSuccessor (omega : V)
  have hK := cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl (omega : V))
  have hKO : IsOrdinal K := hK.1.ordinal
  have hKL : IsLimitOrdinal K := infinite_cardinal_isLimit hK.1
    ((ordinal_infinite_iff_omega_subset hKO).mpr hK.2.1)
  have habove : ∀ g, g ∈ˢ K → ∃ b, b ∈ˢ S ∧ g ∈ˢ b :=
    (cofinalSubset_iff_above hKO hS.subset).mp (hS.unbounded hKL)
  have hall : ∀ a, IsOrdinal a → a ∈ˢ K → ∀ g, g ∈ˢ K →
      ∃ B, IsClosedOrdinalBlock K S a g B := by
    apply transfinite_induction
      (fun a => a ∈ˢ K → ∀ g, g ∈ˢ K → ∃ B, IsClosedOrdinalBlock K S a g B)
    · intro _ g hg
      obtain ⟨b, hbS, hgb⟩ := habove g hg
      have hbK := hS.subset b hbS
      have hc := closedRange_singleton hbK
      have hW := hKO.wellOrder.mono hc.subset
      have htype := orderType_isOrdinal hW
      have hv := function_value_mem (orderTypeMap_isomorphism hW).1.1 (mem_sing.mpr rfl)
      refine ⟨sing b, hc, fun x hx => (mem_sing.mp hx) ▸ hbS, ?_,
        fun x hx => (mem_sing.mp hx) ▸ hgb, htype.zero_mem_iff.mpr (ne_empty_of_mem hv)⟩
      rwa [sUnion_sing]
    · intro a haO ih has g hg
      have haK := hKO.transitive _ _ has (self_mem_vsucc a)
      obtain ⟨B, hB⟩ := ih haK g hg
      have hgO := hKO.mem hg
      have hsupO := hKO.mem hB.bounded
      have hmK := (ordinalMax_mem_iff hgO hsupO hKO).mpr ⟨hg, hB.bounded⟩
      obtain ⟨b, hbS, hmb⟩ := habove _ hmK
      have hbK := hS.subset b hbS
      have hbO := hKO.mem hbK
      have hbs := (ordinalMax_mem_iff hgO hsupO hbO).mp hmb
      have hBb : B ⊆ˢ b := by
        intro x hx
        exact block_le_lt (hKO.mem (hB.closed.subset x hx)) hsupO hbO
          (subset_union_of_mem hx) hbs.2
      let D := binUnion B (sing b)
      have hDclosed : IsClosedIn K D := hB.closed.binUnion (closedRange_singleton hbK)
      have hBO := orderType_isOrdinal (hKO.wellOrder.mono hB.closed.subset)
      have hDO := orderType_isOrdinal (hKO.wellOrder.mono hDclosed.subset)
      refine ⟨D, hDclosed, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact (mem_binUnion.mp hx).elim (hB.subset_target x) (fun hx => (mem_sing.mp hx) ▸ hbS)
      · rw [block_union_endpoint_sup hbO hBb]
        exact hbK
      · intro x hx
        exact (mem_binUnion.mp hx).elim (hB.above x) (fun hx => (mem_sing.mp hx) ▸ hbs.1)
      · exact block_le_lt haO.succ hBO hDO (hBO.succ_subset_iff.mpr hB.length)
          (orderType_adjoin_endpoint hKO hbK hBb)
    · intro a haL han ih haK g hg
      exact stationary_closedBlock_limit hAC hS haL han haK
        (fun b hb j hj => ih b hb (hKO.transitive _ _ haK hb) j hj) g hg
  exact hall a (hKO.mem ha) ha g hg

/-- **Source:** Jech, Chapter 8, Exercise 8.5, p.103.
**Statement:** Above every prescribed ordinal, a stationary subset of omega one contains an actual continuously enumerated range of every countable ordinal length, closed below its next ambient endpoint.
**Proof:** Construct a longer globally closed bounded block and take the initial segment at the canonical point labelled by the requested ordinal.
**Formalization:** Returns the exact subset, internal order-isomorphism graph, literal order-type equality, the closure bound, strict placement above the requested start, and all positive-limit continuity equations.
**Axiom note:** The construction consumes the displayed AC premise through the proved countable block induction. -/
theorem exercise_8_5 (hAC : AxiomOfChoice V) {S a g : V}
    (hS : IsStationary (cardinalSuccessor omega) S)
    (ha : a ∈ˢ cardinalSuccessor (omega : V)) (hg : g ∈ˢ cardinalSuccessor (omega : V)) :
    ∃ A b f, A ⊆ˢ S ∧ b ∈ˢ cardinalSuccessor (omega : V) ∧ IsClosedIn b A ∧
      orderType Mem A = a ∧ IsOrderIsomorphism Mem Mem a A f ∧
      (∀ x, x ∈ˢ A → g ∈ˢ x) ∧
      ∀ i, i ∈ˢ a → IsLimitOrdinal i → i ≠ empty →
        value f i = sequenceSup (graph i (value f)) := by
  obtain ⟨B, hB⟩ := stationary_closedBlocks hAC hS ha hg
  obtain ⟨A, b, f, hAB, hbk, hclosed, htype, hiso, hcont⟩ :=
    closedRange_initial_length (cardinalSuccessor_isCardinal (omega : V)).ordinal hB.closed hB.length
  exact ⟨A, b, f, Subset.trans hAB hB.subset_target, hbk, hclosed, htype, hiso,
    fun x hx => hB.above x (hAB x hx), hcont⟩

/-- **Source:** Jech, Chapter 8, retaining the endpoint in Exercise 8.5, p.103.
**Statement:** Cutting a closed ordinal set at its point labelled a gives a range of type a; adjoining that point gives a globally closed range of type a+1, and at positive limit a the point is the range's supremum.
**Proof:** Canonical labels identify the initial type. Closedness survives the cutoff including its endpoint. All labels in the enlarged range are at most a, and the endpoint's label is a; continuity supplies the limit supremum equation.
**Formalization:** Proves the exact successor length and endpoint identity in addition to the local closure convention. -/
theorem closedRange_exact_endpoint {k B a : V} (hk : IsOrdinal k) (hB : IsClosedIn k B)
    (ha : a ∈ˢ orderType Mem B) :
    ∃ A b, A ⊆ˢ B ∧ b ∈ˢ B ∧ IsClosedIn b A ∧ orderType Mem A = a ∧
      IsClosedIn k (binUnion A (sing b)) ∧ orderType Mem (binUnion A (sing b)) = vsucc a ∧
      (IsLimitOrdinal a → a ≠ empty → sUnion A = b) := by
  have hWB := hk.wellOrder.mono hB.subset
  have hIB := orderType_isOrdinal hWB
  have hmap := orderTypeMap_isomorphism hWB
  have hinv := hmap.inverse
  let b := value (Jech.Chapter01.inverse (orderTypeMap Mem B)) a
  have hbB : b ∈ˢ B := function_value_mem hinv.1.1 ha
  have hbk := hB.subset b hbB
  have hbO := hk.mem hbk
  let A := initialSegment Mem B b
  have hAB : A ⊆ˢ B := initialSegment_subset _ _ _
  have hAb : A ⊆ˢ b := fun x hx => (mem_initialSegment.mp hx).2
  have hclosed : IsClosedIn b A := by
    refine ⟨hAb, ?_⟩
    intro x hxb hp
    exact mem_initialSegment.mpr ⟨hB.mem_of_limitPoint x
      (hk.transitive _ _ hbk hxb) (hp.mono hAB), hxb⟩
  have htype : orderType Mem A = a :=
    (value_orderTypeMap hbB).symm.trans (bijection_value_inverse hmap.1 ha)
  let D := binUnion A (sing b)
  have hDB : D ⊆ˢ B := by
    intro x hx
    exact (mem_binUnion.mp hx).elim (hAB x) (fun hx => (mem_sing.mp hx) ▸ hbB)
  have hDclosed : IsClosedIn k D := by
    refine ⟨Subset.trans hDB hB.subset, ?_⟩
    intro x hx hp
    have hxB := hB.mem_of_limitPoint x hx (hp.mono hDB)
    have hxb : x ⊆ˢ b := by
      rw [← hp.2.2]
      apply union_subset_iff.mpr
      intro y hy
      rcases mem_binUnion.mp (mem_inter.mp hy).1 with hy | hy
      · exact hbO.subset_of_mem (hAb y hy)
      · exact (mem_sing.mp hy).symm ▸ Subset.refl b
    rcases (hp.1.1.subset_iff hbO).mp hxb with he | hm
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
    · exact mem_binUnion.mpr (Or.inl (mem_initialSegment.mpr ⟨hxB, hm⟩))
  have hDtype : orderType Mem D = vsucc a := by
    have hWD := hk.wellOrder.mono hDclosed.subset
    have hDO := orderType_isOrdinal hWD
    have hDmap := orderTypeMap_isomorphism hWD
    have hbD : b ∈ˢ D := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have hinit : initialSegment Mem D b = A := by
      apply ext
      intro x
      rw [mem_initialSegment]
      constructor
      · rintro ⟨hx, hxb⟩
        rcases mem_binUnion.mp hx with hx | hx
        · exact hx
        · exact (hbO.not_mem_self ((mem_sing.mp hx) ▸ hxb)).elim
      · intro hx
        exact ⟨mem_binUnion.mpr (Or.inl hx), hAb x hx⟩
    have hlabel : value (orderTypeMap Mem D) b = a := by
      rw [value_orderTypeMap hbD, hinit, htype]
    have haD : a ∈ˢ orderType Mem D := hlabel ▸ function_value_mem hDmap.1.1 hbD
    apply Subset.antisymm ?_ (hDO.succ_subset_iff.mpr haD)
    intro i hi
    obtain ⟨x, hx, hxi⟩ := surjection_value_surjective ⟨hDmap.1.1, hDmap.1.2.2⟩ hi
    rcases mem_binUnion.mp hx with hxA | hxb
    · have hlt := (hDmap.2 x (mem_binUnion.mpr (Or.inl hxA)) b hbD).mp (hAb x hxA)
      rw [hxi, hlabel] at hlt
      exact mem_vsucc.mpr (Or.inl hlt)
    · have he : i = a := hxi.symm.trans ((congrArg (value (orderTypeMap Mem D)) (mem_sing.mp hxb)).trans hlabel)
      exact mem_vsucc.mpr (Or.inr he)
  refine ⟨A, b, hAB, hbB, hclosed, htype, hDclosed, hDtype, ?_⟩
  intro hal han
  have hcont := orderIsomorphism_continuous_of_closed hk hIB hB hinv a ha hal han
  have himage : image (value (Jech.Chapter01.inverse (orderTypeMap Mem B))) a = A := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hiI := hIB.transitive _ _ ha hi
      exact mem_initialSegment.mpr ⟨function_value_mem hinv.1.1 hiI, (hinv.2 i hiI a ha).mp hi⟩
    · intro hx
      have hx' := mem_initialSegment.mp hx
      obtain ⟨i, hi, hix⟩ := surjection_value_surjective ⟨hinv.1.1, hinv.1.2.2⟩ hx'.1
      have hib := (hinv.2 i hi a ha).mpr (hix.symm ▸ hx'.2)
      exact mem_image.mpr ⟨i, hib, hix.symm⟩
  rw [sequenceSup_graph, himage] at hcont
  exact hcont.symm

/-- **Source:** Jech, Chapter 8, endpoint clause of the hint to Exercise 8.5, p.103.
**Statement:** At every positive countable limit length, one can place a closed range above the given bound with its supremum in the stationary set; adjoining that supremum gives a globally closed set of exactly the successor length.
**Proof:** Take the canonical cut of a longer closed stationary block, use its continuity at the limit label, and retain the labelled endpoint.
**Formalization:** Proves the endpoint requirement literally and separately from the limit-length local-closure convention. -/
theorem exercise_8_5_endpoint (hAC : AxiomOfChoice V) {S a g : V}
    (hS : IsStationary (cardinalSuccessor omega) S)
    (ha : a ∈ˢ cardinalSuccessor (omega : V)) (hal : IsLimitOrdinal a) (han : a ≠ empty)
    (hg : g ∈ˢ cardinalSuccessor (omega : V)) :
    ∃ A b, A ⊆ˢ S ∧ b ∈ˢ S ∧ IsClosedIn b A ∧ orderType Mem A = a ∧
      sUnion A = b ∧ (∀ x, x ∈ˢ A → g ∈ˢ x) ∧
      IsClosedIn (cardinalSuccessor omega) (binUnion A (sing b)) ∧
      orderType Mem (binUnion A (sing b)) = vsucc a := by
  obtain ⟨B, hB⟩ := stationary_closedBlocks hAC hS ha hg
  obtain ⟨A, b, hAB, hbB, hclosed, htype, hglobal, hsuccessor, hsup⟩ :=
    closedRange_exact_endpoint (cardinalSuccessor_isCardinal (omega : V)).ordinal hB.closed hB.length
  exact ⟨A, b, Subset.trans hAB hB.subset_target, hB.subset_target b hbB, hclosed, htype,
    hsup hal han, fun x hx => hB.above x (hAB x hx), hglobal, hsuccessor⟩

/-- **Source:** Jech, Chapter 8, successor-length closed sets in Exercise 8.5, p.103.
**Statement:** Every countable successor length is realized above any bound by a subset of the stationary set closed in all of omega one.
**Proof:** Retain both a canonical initial segment and its labelled endpoint in a longer closed block.
**Formalization:** Confirms that the local-closure qualification is needed only for nonzero limit lengths. -/
theorem exercise_8_5_successor (hAC : AxiomOfChoice V) {S a g : V}
    (hS : IsStationary (cardinalSuccessor omega) S)
    (ha : a ∈ˢ cardinalSuccessor (omega : V)) (hg : g ∈ˢ cardinalSuccessor (omega : V)) :
    ∃ A, A ⊆ˢ S ∧ IsClosedIn (cardinalSuccessor omega) A ∧ orderType Mem A = vsucc a ∧
      ∀ x, x ∈ˢ A → g ∈ˢ x := by
  obtain ⟨B, hB⟩ := stationary_closedBlocks hAC hS ha hg
  obtain ⟨A, b, hAB, hbB, _, _, hglobal, hsuccessor, _⟩ :=
    closedRange_exact_endpoint (cardinalSuccessor_isCardinal (omega : V)).ordinal hB.closed hB.length
  refine ⟨binUnion A (sing b), ?_, hglobal, hsuccessor, ?_⟩
  · intro x hx
    exact (mem_binUnion.mp hx).elim (fun hx => hB.subset_target x (hAB x hx))
      (fun hx => (mem_sing.mp hx) ▸ hB.subset_target b hbB)
  · intro x hx
    exact (mem_binUnion.mp hx).elim (fun hx => hB.above x (hAB x hx))
      (fun hx => (mem_sing.mp hx) ▸ hB.above b hbB)

end Jech.Chapter08
