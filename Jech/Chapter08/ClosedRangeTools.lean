import Jech.Chapter08.ClubEnumerations
import Jech.Chapter03.CanonicalPairing

/-!
# Closed ordinal blocks and continuous ranges

Exercise 8.5 constructs closed countable pieces of a stationary
subset of $\omega_1$. Its limit step combines countably many
closed blocks below a common endpoint. The useful property is
that, below any smaller ordinal, only finitely many blocks can
contribute points. A finite union is closed, so no new missing
limit point appears there. Adjoining the common endpoint then
gives a closed bounded set.

The order type of the resulting union need not be the sum
suggested by a chosen sequence of target lengths. We only need
it to be at least each block's order type. Once it is long
enough, its canonical increasing enumeration supplies the exact
requested initial length. The lemmas here keep these two steps
separate: closedness of the union and comparison of order types.

<details class="proof" markdown="1">
<summary>The finite-union and bounded-prefix arguments</summary>

If a point is not a limit point of either of two sets, each set
has a bound below that point beyond which it contributes no
points. The larger of the two bounds works for their union.
This proves binary-union closedness, and finite induction proves
the corresponding result for any finite family.

For an omega-family that eventually lies above every smaller
ordinal, a proposed limit point below the common endpoint sees
only a finite initial family. It therefore belongs to that
finite union. The endpoint itself is included explicitly.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem range_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem no_limitPoint_bound {X a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty)
    (hp : ¬ IsLimitPoint X a) : ∃ b, b ∈ˢ a ∧ ∀ x, x ∈ˢ X → x ∈ˢ a → ¬ b ∈ˢ x := by
  apply Classical.byContradiction
  intro h
  apply hp
  apply (isLimitPoint_iff_above ha hne).mpr
  intro b hb
  apply Classical.byContradiction
  intro hn
  exact h ⟨b, hb, fun x hx hxa hbx => hn ⟨x, hx, hxa, hbx⟩⟩

/-- **Source:** Jech, Chapter 8, empty closed pieces in Exercise 8.5, p.103.
**Statement:** The empty set is closed in every ambient set.
**Proof:** A nonzero limit point would require a member of the empty set above zero.
**Formalization:** The conclusion uses the existing ordinal-closure predicate; no ambient regularity is needed. -/
theorem closedRange_empty (k : V) : IsClosedIn k (empty : V) := by
  refine ⟨empty_subset _, ?_⟩
  intro a _ hp
  obtain ⟨x, hx, _, _⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp empty
    (hp.1.1.zero_mem_iff.mpr hp.2.1)
  exact (not_mem_empty x hx).elim

/-- **Source:** Jech, Chapter 8, singleton closed pieces in Exercise 8.5, p.103.
**Statement:** A singleton of an ambient ordinal point is closed.
**Proof:** A limit point would force the unique point to lie strictly above itself.
**Formalization:** The singleton is the actual internal singleton set. -/
theorem closedRange_singleton {k a : V} (ha : a ∈ˢ k) : IsClosedIn k (sing a) := by
  refine ⟨fun x hx => (mem_sing.mp hx) ▸ ha, ?_⟩
  intro b _ hp
  obtain ⟨x, hx, hxb, _⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp empty
    (hp.1.1.zero_mem_iff.mpr hp.2.1)
  have hab : a ∈ˢ b := (mem_sing.mp hx) ▸ hxb
  obtain ⟨y, hy, _, hay⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp a hab
  exact ((hp.1.1.mem hab).not_mem_self ((mem_sing.mp hy) ▸ hay)).elim

/-- **Source:** Jech, Chapter 8, closed block unions used in Exercise 8.5, p.103.
**Statement:** The union of two closed ordinal subsets is closed.
**Proof:** If a point is a limit point of neither factor, take the maximum of bounds witnessing the two failures; the union cannot approach beyond that bound.
**Formalization:** Does not impose unboundedness, nonemptiness, or any Choice premise. -/
theorem IsClosedIn.binUnion {k A B : V} (hA : IsClosedIn k A) (hB : IsClosedIn k B) :
    IsClosedIn k (binUnion A B) := by
  classical
  refine ⟨fun x hx => (mem_binUnion.mp hx).elim (hA.subset x) (hB.subset x), ?_⟩
  intro a ha hp
  by_cases hpa : IsLimitPoint A a
  · exact mem_binUnion.mpr (Or.inl (hA.mem_of_limitPoint a ha hpa))
  by_cases hpb : IsLimitPoint B a
  · exact mem_binUnion.mpr (Or.inr (hB.mem_of_limitPoint a ha hpb))
  obtain ⟨b, hb, hboundA⟩ := no_limitPoint_bound hp.1 hp.2.1 hpa
  obtain ⟨c, hc, hboundB⟩ := no_limitPoint_bound hp.1 hp.2.1 hpb
  have hm := (ordinalMax_mem_iff (hp.1.1.mem hb) (hp.1.1.mem hc) hp.1.1).mpr ⟨hb, hc⟩
  obtain ⟨x, hx, hxa, hmx⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp _ hm
  rcases mem_binUnion.mp hx with hx | hx
  · exact (hboundA x hx hxa (range_le_lt (hp.1.1.mem hb)
      (ordinal_max (hp.1.1.mem hb) (hp.1.1.mem hc)) (hp.1.1.mem hxa)
      (subset_binUnion_left b c) hmx)).elim
  · exact (hboundB x hx hxa (range_le_lt (hp.1.1.mem hc)
      (ordinal_max (hp.1.1.mem hb) (hp.1.1.mem hc)) (hp.1.1.mem hxa)
      (subset_binUnion_right b c) hmx)).elim

/-- **Source:** Jech, Chapter 8, finite initial families in the limit step of Exercise 8.5, p.103.
**Statement:** The union of an internal finite family of closed subsets is closed.
**Proof:** Induct on finite adjunction, using the empty case and binary-union closedness.
**Formalization:** The finite-family hypothesis is the established internal bijection-based finiteness predicate. -/
theorem closedRange_finite_union {k H : V} (hH : FiniteSet H)
    (hclosed : ∀ B, B ∈ˢ H → IsClosedIn k B) : IsClosedIn k (sUnion H) := by
  apply finiteSet_induction (fun H => (∀ B, B ∈ˢ H → IsClosedIn k B) → IsClosedIn k (sUnion H)) ?_ ?_ hH hclosed
  · intro _
    have he : sUnion (empty : V) = empty := ext fun z => ⟨fun hz => by
      obtain ⟨B, hB, _⟩ := mem_sUnion.mp hz
      exact (not_mem_empty B hB).elim, fun hz => (not_mem_empty z hz).elim⟩
    rw [he]
    exact closedRange_empty k
  · intro H B _ ih hc
    have hHc := ih (fun D hD => hc D (mem_binUnion.mpr (Or.inl hD)))
    have hBc := hc B (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    have he : sUnion (binUnion H (sing B)) = binUnion (sUnion H) B := by
      apply ext
      intro z
      constructor
      · intro hz
        obtain ⟨D, hD, hzD⟩ := mem_sUnion.mp hz
        rcases mem_binUnion.mp hD with hD | hD
        · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨D, hD, hzD⟩))
        · exact mem_binUnion.mpr (Or.inr ((mem_sing.mp hD) ▸ hzD))
      · intro hz
        rcases mem_binUnion.mp hz with hz | hz
        · obtain ⟨D, hD, hzD⟩ := mem_sUnion.mp hz
          exact mem_sUnion.mpr ⟨D, mem_binUnion.mpr (Or.inl hD), hzD⟩
        · exact mem_sUnion.mpr ⟨B, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hz⟩
    rw [he]
    exact hHc.binUnion hBc

/-- **Source:** Jech, Chapter 8, length comparison for closed blocks in Exercise 8.5, p.103.
**Statement:** Inclusion between subsets of an ordinal does not decrease their inherited order types.
**Proof:** Compose the inclusion with the larger set's increasing order-type label map and apply the order-preserving assignment bound.
**Formalization:** The comparison concerns ordinal order type, not cardinality. -/
theorem ordinalSubset_orderType_mono {k A B : V} (hk : IsOrdinal k) (hB : B ⊆ˢ k)
    (hAB : A ⊆ˢ B) : orderType Mem A ⊆ˢ orderType Mem B := by
  have hWB := hk.wellOrder.mono hB
  have hWA := hk.wellOrder.mono (Subset.trans hAB hB)
  have hmap := orderTypeMap_isomorphism hWB
  exact orderType_le_of_increasing_assignment hWA (orderType_isOrdinal hWB)
    (value (orderTypeMap Mem B)) (fun x hx => function_value_mem hmap.1.1 (hAB x hx))
    (fun x hx y hy hxy => (hmap.2 x (hAB x hx) y (hAB y hy)).mp hxy)

/-- **Source:** Jech, Chapter 8, adding a final endpoint in Exercise 8.5, p.103.
**Statement:** If every member of an ordinal subset lies below b, adjoining b places the old order type strictly below the new one.
**Proof:** The initial segment of the enlarged set below b is exactly the old set, so the canonical label of b is its order type.
**Formalization:** Gives a strict ordinal comparison sufficient for subsequent exact-length truncation. -/
theorem orderType_adjoin_endpoint {k A b : V} (hk : IsOrdinal k) (hb : b ∈ˢ k)
    (hA : A ⊆ˢ b) : orderType Mem A ∈ˢ orderType Mem (binUnion A (sing b)) := by
  have hB : binUnion A (sing b) ⊆ˢ k := by
    intro z hz
    rcases mem_binUnion.mp hz with hz | hz
    · exact hk.transitive _ _ hb (hA z hz)
    · exact (mem_sing.mp hz) ▸ hb
  have hbB : b ∈ˢ binUnion A (sing b) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  have hi : initialSegment Mem (binUnion A (sing b)) b = A := by
    apply ext
    intro z
    rw [mem_initialSegment]
    constructor
    · rintro ⟨hz, hzb⟩
      rcases mem_binUnion.mp hz with hz | hz
      · exact hz
      · exact ((hk.mem hb).not_mem_self ((mem_sing.mp hz) ▸ hzb)).elim
    · intro hz
      exact ⟨mem_binUnion.mpr (Or.inl hz), hA z hz⟩
  have h := function_value_mem (orderTypeMap_isomorphism (hk.wellOrder.mono hB)).1.1 hbB
  rwa [value_orderTypeMap hbB, hi] at h

/-- **Source:** Jech, Chapter 8, the closed block union in Exercise 8.5, p.103.
**Statement:** Countably many closed sets lying below d have closed union after adjoining d, provided every smaller ordinal lies below all points of all sufficiently late blocks.
**Proof:** A limit point below d sees only a finite initial family, whose union is closed; d itself has been adjoined.
**Formalization:** The eventual-above condition is explicit and does not assert that an arbitrary ordinal sum of block lengths has the desired length. -/
theorem closedRange_omega_blocks {k f d : V} (hk : IsOrdinal k) (hd : d ∈ˢ k)
    (hf : IsFunctionFrom f omega (power k))
    (hclosed : ∀ n, n ∈ˢ (omega : V) → IsClosedIn k (value f n))
    (hbelow : ∀ n, n ∈ˢ (omega : V) → value f n ⊆ˢ d)
    (htail : ∀ a, a ∈ˢ d → ∃ N, N ∈ˢ (omega : V) ∧
      ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → ∀ b, b ∈ˢ value f n → a ∈ˢ b) :
    IsClosedIn k (binUnion (sequenceSup f) (sing d)) := by
  classical
  have hU : sequenceSup f ⊆ˢ d := by
    intro z hz
    obtain ⟨n, hn, hzn⟩ := (mem_sequenceSup hf.1).mp hz
    exact hbelow n (hf.2.1 ▸ hn) z hzn
  refine ⟨fun z hz => (mem_binUnion.mp hz).elim
    (fun hz => hk.transitive _ _ hd (hU z hz)) (fun hz => (mem_sing.mp hz) ▸ hd), ?_⟩
  intro p hpK hp
  have hpd : p ⊆ˢ d := by
    intro a ha
    obtain ⟨b, hb, _, hab⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp a ha
    rcases mem_binUnion.mp hb with hb | hb
    · exact (hk.mem hd).transitive _ _ (hU b hb) hab
    · exact (mem_sing.mp hb) ▸ hab
  by_cases he : p = d
  · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
  have hplt := hp.1.1.mem_of_subset_of_ne (hk.mem hd) hpd he
  obtain ⟨N, hN, htailN⟩ := htail p hplt
  let H := image (value f) N
  have hfinite : FiniteSet H := finiteSet_image (natural_finiteSet hN) _
  have hHclosed : IsClosedIn k (sUnion H) := closedRange_finite_union hfinite (by
    intro B hB
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
    exact hclosed n (ordinal_omega.transitive _ _ hN hn))
  have hpoint : IsLimitPoint (sUnion H) p := by
    apply (isLimitPoint_iff_above hp.1 hp.2.1).mpr
    intro a ha
    obtain ⟨b, hb, hbp, hab⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp a ha
    rcases mem_binUnion.mp hb with hb | hb
    · obtain ⟨n, hnD, hbn⟩ := (mem_sequenceSup hf.1).mp hb
      have hn := hf.2.1 ▸ hnD
      have hnN : n ∈ˢ N := by
        rcases (ordinal_natural hn).trichotomy (ordinal_natural hN) with hlt | heq | hgt
        · exact hlt
        · exact (hp.1.1.not_mem_self (hp.1.1.transitive _ _ hbp
            (htailN n hn (heq ▸ Subset.refl N) b hbn))).elim
        · exact (hp.1.1.not_mem_self (hp.1.1.transitive _ _ hbp
            (htailN n hn ((ordinal_natural hn).subset_of_mem hgt) b hbn))).elim
      exact ⟨b, mem_sUnion.mpr ⟨value f n, mem_image.mpr ⟨n, hnN, rfl⟩, hbn⟩, hbp, hab⟩
    · have hdp : d ∈ˢ p := (mem_sing.mp hb) ▸ hbp
      exact (hp.1.1.not_mem_self (hp.1.1.transitive _ _ hdp hplt)).elim
  have hpH := hHclosed.mem_of_limitPoint p hpK hpoint
  obtain ⟨B, hB, hpB⟩ := mem_sUnion.mp hpH
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
  exact mem_binUnion.mpr (Or.inl ((mem_sequenceSup hf.1).mpr
    ⟨n, hf.2.1.symm ▸ ordinal_omega.transitive _ _ hN hn, hpB⟩))

/-- **Source:** Jech, Chapter 8, countable cofinal sequences in the hint to Exercise 8.5, p.103.
**Statement:** Every nonzero limit below omega one has cofinality omega.
**Proof:** Its cofinality is a nonzero limit cardinal at most the original countable ordinal; any value strictly above omega would be at least omega one.
**Formalization:** Uses the established cofinality and cardinal-successor constructions, with no extra Choice premise. -/
theorem countableLimit_cofinality_omega {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) : cofinality a = omega := by
  have hc := cofinality_isCardinal ha han
  have hl := cofinality_isLimit ha han
  have hω := omega_subset_nonzero_limit hl.1 hl.2
  rcases (ordinal_omega.subset_iff hc.ordinal).mp hω with he | hlt
  · exact he.symm
  · have hlarge := cardinalSuccessor_minimal hc hlt
    have hcfsmall := range_le_lt hc.ordinal ha.1
      (cardinalSuccessor_isCardinal (omega : V)).ordinal (cofinality_le ha han) hsmall
    exact (hc.ordinal.not_mem_self (hlarge _ hcfsmall)).elim

/-- **Source:** Jech, Chapter 8, actual countable limit enumerations in Exercise 8.5, p.103.
**Statement:** Every positive limit below omega one has an actual strictly increasing cofinal omega-sequence.
**Proof:** Specialize the cofinality witness using the preceding equality.
**Formalization:** Returns the internal graph, not only the equality of cofinalities. -/
theorem countableLimit_cofinal_sequence {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) :
    ∃ f, IsIncreasingCofinalSequence f omega a := by
  obtain ⟨f, hf⟩ := (cofinality_spec ha han).1
  rw [countableLimit_cofinality_omega ha han hsmall] at hf
  exact ⟨f, hf⟩

/-- **Source:** Jech, Chapter 8, exact closed-range interpretation of Exercise 8.5, p.103.
**Statement:** The increasing enumeration of a closed ordinal subset is continuous at every positive limit position in its domain.
**Proof:** The supremum of the earlier values is below or equal to the current value. If it were smaller, closedness and surjectivity would make it an earlier value, contradicted by the next index below the limit position.
**Formalization:** Allows different domain and ambient ordinals; this is the bounded closed-set version of normal club enumeration. -/
theorem orderIsomorphism_continuous_of_closed {k a B f : V} (hk : IsOrdinal k)
    (ha : IsOrdinal a) (hB : IsClosedIn k B) (hf : IsOrderIsomorphism Mem Mem a B f) :
    ∀ i, i ∈ˢ a → IsLimitOrdinal i → i ≠ empty →
      value f i = sequenceSup (graph i (value f)) := by
  classical
  have hmap : IsFunctionFrom f a k :=
    ⟨hf.1.1.1, hf.1.1.2.1, Subset.trans hf.1.1.2.2 hB.subset⟩
  have hs : ∀ i, i ∈ˢ a → ∀ j, j ∈ˢ a → i ∈ˢ j → value f i ∈ˢ value f j :=
    fun i hi j hj hij => (hf.2 i hi j hj).mp hij
  intro i hi hl hn
  let q := graph i (value f)
  have hq : IsFunctionFrom q i (value f i) := graph_isFunctionFrom
    (fun j hj => hs j (ha.transitive _ _ hi hj) i hi hj)
  have hviO := hk.mem (function_value_mem hmap hi)
  have hsup := ordinal_sup_of_function hviO hq
  by_cases he : sequenceSup q = value f i
  · exact he.symm
  have hlt := hsup.1.mem_of_subset_of_ne hviO hsup.2 he
  have hqB : IsFunctionFrom q i B := graph_isFunctionFrom
    (fun j hj => function_value_mem hf.1.1 (ha.transitive _ _ hi hj))
  have hbk := hk.transitive _ _ (function_value_mem hmap hi) hlt
  have hbB := hB.sequenceSup_mem hk hqB hn hbk
  obtain ⟨j, hjp⟩ := mem_ran.mp (hf.1.2.2.symm ▸ hbB)
  have hja := hf.1.1.2.1 ▸ mem_dom.mpr ⟨sequenceSup q, hjp⟩
  have hval := value_eq_of_pair hf.1.1.1 hjp
  have hji := (hf.2 j hja i hi).mpr (hval.symm ▸ hlt)
  have hsj := hl.succ_mem hji
  have hsub := value_subset_sequenceSup hq.1 (hq.2.1.symm ▸ hsj)
  change value (graph i (value f)) (vsucc j) ⊆ˢ sequenceSup q at hsub
  rw [value_graph_on i _ hsj] at hsub
  have hself := hsub (value f j) (hs j hja (vsucc j)
    (ha.transitive _ _ hi hsj) (self_mem_vsucc j))
  exact (hsup.1.not_mem_self (hval ▸ hself)).elim

/-- **Source:** Jech, Chapter 8, exact-length truncation for Exercise 8.5, p.103.
**Statement:** A closed ordinal set whose order type exceeds a has an initial range of exactly order type a, closed below its next point and continuously enumerated by a.
**Proof:** Take the point whose canonical order label is a and its initial segment. The label identity determines the order type; inherited closedness and the increasing enumeration give continuity.
**Formalization:** Returns the actual subset, endpoint, isomorphism graph, exact order-type equality, and all limit-continuity equations. -/
theorem closedRange_initial_length {k B a : V} (hk : IsOrdinal k) (hB : IsClosedIn k B)
    (ha : a ∈ˢ orderType Mem B) :
    ∃ A b f, A ⊆ˢ B ∧ b ∈ˢ k ∧ IsClosedIn b A ∧ orderType Mem A = a ∧
      IsOrderIsomorphism Mem Mem a A f ∧
      ∀ i, i ∈ˢ a → IsLimitOrdinal i → i ≠ empty →
        value f i = sequenceSup (graph i (value f)) := by
  have hWB := hk.wellOrder.mono hB.subset
  have hmap := orderTypeMap_isomorphism hWB
  let b := value (Jech.Chapter01.inverse (orderTypeMap Mem B)) a
  have hbB : b ∈ˢ B := function_value_mem hmap.inverse.1.1 ha
  have hbk : b ∈ˢ k := hB.subset b hbB
  let A := initialSegment Mem B b
  have hAB : A ⊆ˢ B := initialSegment_subset _ _ _
  have hclosed : IsClosedIn b A := by
    refine ⟨fun x hx => (mem_initialSegment.mp hx).2, ?_⟩
    intro x hxb hp
    exact mem_initialSegment.mpr ⟨hB.mem_of_limitPoint x
      (hk.transitive _ _ hbk hxb) (hp.mono hAB), hxb⟩
  have htype : orderType Mem A = a :=
    (value_orderTypeMap hbB).symm.trans (bijection_value_inverse hmap.1 ha)
  have hWA := hk.wellOrder.mono (Subset.trans hAB hB.subset)
  have hiso := (orderTypeMap_isomorphism hWA).inverse
  rw [htype] at hiso
  refine ⟨A, b, Jech.Chapter01.inverse (orderTypeMap Mem A), hAB, hbk, hclosed, htype, hiso, ?_⟩
  exact orderIsomorphism_continuous_of_closed (hk.mem hbk)
    ((orderType_isOrdinal hWB).mem ha) hclosed hiso

end Jech.Chapter08
