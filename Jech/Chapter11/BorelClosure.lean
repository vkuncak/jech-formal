import Jech.Chapter11.BorelRanks

/-!
# Operations that preserve a Borel level

## Flattening a countable list of countable descriptions

If each set $A_n$ is itself a countable union of members of one family
$C$, then their union should still be a countable union of members of
$C$. The final indexing is easy: replace the pair of natural indices
$(n,m)$ by one natural index using the fixed bijection between
$\omega\times\omega$ and $\omega$.

There is also a witness-selection step. From the separate statements
that each $A_n$ has a description, we must obtain an actual sequence of
description graphs. Countable Choice supplies it inside the one bounded
function space $C^\omega$. Once these graphs have been selected, the
flattening is a specified assignment and needs no additional Choice.

At every positive Sigma level this proves closure under countable
unions. The first level is handled by ordinary open-set union closure;
every later level is already defined by one countable-union operation.
Complementing gives countable-intersection closure of the Pi levels.

<details class="proof" markdown="1">
<summary>Proof of flattening</summary>

Choose graphs $G_n:\omega\to C$ with
$A_n=\bigcup_m G_n(m)$. Let $p:\omega\to\omega\times\omega$
be the fixed internal bijection. If $p(k)=(i_k,j_k)$, define
$H(k)=G_{i_k}(j_k)$. A point in the union of $H$ belongs to one of
the pieces of some $A_i$, hence to the union of the $A_i$.
Conversely, a point in that latter union has a pair of witnessing
indices; surjectivity of $p$ locates the same piece in $H$.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, countable-union closure of Sigma levels, p.140.
**Statement:** A countable union of countable unions from one family is
again a countable union from that family.
**Proof:** Select the description graphs by bounded Countable Choice and
flatten the two natural indices with the established omega-square bijection.
**Formalization:** Both the selected graph family and the flattened sequence are actual sets.
**Axiom note:** CountableChoice is used for selecting descriptions, not for the indexing bijection. -/
theorem countableUnions_countable_union (hCC : CountableChoice V) {X C F : V}
    (hF : IsFunctionFrom F omega (countableUnions X C)) :
    sUnion (ran F) ∈ˢ countableUnions X C := by
  obtain ⟨G, _, hG⟩ := hCC.select (functionSet omega C)
    (fun n g => IsFunctionFrom g omega C ∧ value F n = sUnion (ran g)) (by
      intro n hn
      obtain ⟨_, g, hg, he⟩ := mem_countableUnions.mp (function_value_mem hF hn)
      exact ⟨g, mem_functionSet.mpr hg, hg, he⟩)
  obtain ⟨p, hp⟩ := (omega_square_equinumerous (V := V)).symm
  let H := graph omega (fun k => value (value G (pairFirst (value p k))) (pairSecond (value p k)))
  have hc : ∀ k, k ∈ˢ (omega : V) →
      pairFirst (value p k) ∈ˢ (omega : V) ∧ pairSecond (value p k) ∈ˢ (omega : V) := by
    intro k hk
    obtain ⟨i, hi, j, hj, he⟩ := mem_prod.mp (function_value_mem hp.1 hk)
    rw [he, pairFirst_kpair, pairSecond_kpair]
    exact ⟨hi, hj⟩
  have hH : IsFunctionFrom H omega C :=
    graph_isFunctionFrom (fun k hk => function_value_mem (hG _ (hc k hk).1).1 (hc k hk).2)
  refine mem_countableUnions.mpr ⟨?_, H, hH, ?_⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact (mem_countableUnions.mp (hF.2.2 A hA)).1 x hxA
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨i, hiA⟩ := mem_ran.mp hA
      have hi := hF.2.1 ▸ mem_dom.mpr ⟨A, hiA⟩
      have hxi : x ∈ˢ value F i := (value_eq_of_pair hF.1 hiA).symm ▸ hxA
      rw [(hG i hi).2] at hxi
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hxi
      obtain ⟨j, hjB⟩ := mem_ran.mp hB
      have hj := (hG i hi).1.2.1 ▸ mem_dom.mpr ⟨B, hjB⟩
      obtain ⟨k, hk, hpk⟩ := surjection_value_surjective ⟨hp.1, hp.2.2⟩
        (kpair_mem_prod.mpr ⟨hi, hj⟩)
      refine mem_sUnion.mpr ⟨value H k, value_mem_ran hH.1 (hH.2.1.symm ▸ hk), ?_⟩
      rw [show H = graph omega (fun k => value (value G (pairFirst (value p k)))
        (pairSecond (value p k))) from rfl, value_graph_on _ _ hk, hpk,
        pairFirst_kpair, pairSecond_kpair, value_eq_of_pair (hG i hi).1.1 hjB]
      exact hxB
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      obtain ⟨k, hkB⟩ := mem_ran.mp hB
      have hk := hH.2.1 ▸ mem_dom.mpr ⟨B, hkB⟩
      have hxH : x ∈ˢ value H k := (value_eq_of_pair hH.1 hkB).symm ▸ hxB
      rw [show H = graph omega (fun k => value (value G (pairFirst (value p k)))
        (pairSecond (value p k))) from rfl, value_graph_on _ _ hk] at hxH
      have hpiece := hG _ (hc k hk).1
      refine mem_sUnion.mpr ⟨value F (pairFirst (value p k)),
        value_mem_ran hF.1 (hF.2.1.symm ▸ (hc k hk).1), ?_⟩
      rw [hpiece.2]
      exact mem_sUnion.mpr ⟨_, value_mem_ran hpiece.1.1
        (hpiece.1.2.1.symm ▸ (hc k hk).2), hxH⟩

/-- **Source:** Jech, closure of Sigma levels under countable unions, p.140.
**Statement:** Every positive ordinal Sigma level is closed under internal
countable unions, assuming Countable Choice.
**Proof:** Open unions handle level one; flattening handles every higher stage.
**Formalization:** The rank of the result is unchanged. -/
theorem borelSigma_countable_union (hCC : CountableChoice V) {T X a F : V}
    (hT : IsTopologyOn T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hF : IsFunctionFrom F omega (borelSigma T X a)) :
    sUnion (ran F) ∈ˢ borelSigma T X a := by
  classical
  by_cases ho : a = vsucc empty
  · subst a
    rw [borelSigma_one] at hF ⊢
    exact hT.union_mem (ran F) hF.2.2
  · rw [borelSigma_equation ha han ho] at hF ⊢
    exact countableUnions_countable_union hCC hF

/-- **Source:** Jech, complement duality of Borel levels, p.140.
**Statement:** Complementing a Pi member gives a Sigma member at the same rank.
**Proof:** Unpack its Sigma-complement witness and complement twice.
**Formalization:** The topology and ordinal hypotheses provide the carrier bound. -/
theorem borelPi_complement {T X a A : V} (hT : IsTopologyOn T X) (ha : IsOrdinal a)
    (hA : A ∈ˢ borelPi T X a) : diff X A ∈ˢ borelSigma T X a := by
  obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
  rwa [relativeComplement_involution (mem_power.mp (borelSigma_subset hT ha B hB))]

/-- **Source:** Jech, countable intersections of Pi sets, p.140.
**Statement:** Every positive ordinal Pi level is closed under internal
countable intersections, assuming Countable Choice.
**Proof:** Complement the sequence, apply Sigma union closure, and complement back.
**Formalization:** The intersection is relative to the original carrier. -/
theorem borelPi_countable_intersection (hCC : CountableChoice V) {T X a F : V}
    (hT : IsTopologyOn T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hF : IsFunctionFrom F omega (borelPi T X a)) :
    familyInter X (ran F) ∈ˢ borelPi T X a := by
  have hm := mapFamily_isFunctionFrom hF (diff X) (fun _ h => borelPi_complement hT ha h)
  have hu := borelSigma_countable_union hCC hT ha han hm
  have he : diff X (familyInter X (ran F)) = sUnion (ran (mapFamily F (diff X))) := by
    rw [relativeComplement_familyInter, mapFamily_range hF.1]
  exact mem_complementFamily.mpr ⟨diff X (familyInter X (ran F)), he.symm ▸ hu,
    (relativeComplement_involution (familyInter_subset _ _)).symm⟩

/-!
## Continuous preimages preserve every rank

The inverse image of an open set is open by continuity. At a later
stage, take the inverse image of each term of the countable-union
description. The terms retain their earlier ranks by induction, and
inverse image commutes with their union. For Pi levels, the result
follows by complementing.

This proof does **not** require Countable Choice. A description of
the one set under consideration already contains its witnessing
sequence; applying a fixed inverse-image operation to that sequence
produces the required source description.

<details class="proof" markdown="1">
<summary>Proof of level preservation under continuous inverse image</summary>

Induct on the ordinal rank. At rank one use continuity directly.
At a larger rank, unpack the target sequence of earlier Pi sets.
For each term, its Pi witness is the complement of an earlier Sigma
set. Apply the induction hypothesis to that earlier Sigma set and
use the inverse-image complement identity. Thus transforming the
whole supplied sequence gives a sequence in the correct source
lower-Pi family. Its union is exactly the desired inverse image.
Complement once more for the Pi-level theorem.

</details>
-/

/-- **Source:** Jech, continuous-preimage preservation of Borel levels, p.140.
**Statement:** A continuous inverse image preserves every ordinal Sigma rank.
**Proof:** Transfinite induction transforms the supplied lower-rank union
sequence and uses commutation with complement and union.
**Formalization:** No family of descriptions is selected; the existing witness is mapped.
**Axiom note:** No CountableChoice premise is needed. -/
theorem continuous_borelSigma_preimage {f X T Y S a A : V}
    (hf : IsContinuousFrom f X T Y S) (ha : IsOrdinal a)
    (hA : A ∈ˢ borelSigma S Y a) : inverseImage f A ∈ˢ borelSigma T X a := by
  classical
  have hpres : ∀ b, IsOrdinal b → ∀ B, B ∈ˢ borelSigma S Y b →
      inverseImage f B ∈ˢ borelSigma T X b := by
    apply ordinal_induction
    intro b hb ih B hB
    by_cases hz : b = empty
    · rw [hz, borelSigma_zero] at hB
      exact (not_mem_empty B hB).elim
    by_cases ho : b = vsucc empty
    · rw [ho, borelSigma_one] at hB ⊢
      exact hf.2 B hB
    rw [borelSigma_equation hb hz ho] at hB ⊢
    obtain ⟨_, F, hF, rfl⟩ := mem_countableUnions.mp hB
    have hm : IsFunctionFrom (mapFamily F (inverseImage f)) omega (lowerBorelPi T X b) := by
      apply mapFamily_isFunctionFrom hF (inverseImage f)
      intro C hC
      obtain ⟨c, hc, hcn, hC⟩ := mem_lowerBorelPi.mp hC
      obtain ⟨D, hD, rfl⟩ := mem_complementFamily.mp hC
      refine mem_lowerBorelPi.mpr ⟨c, hc, hcn, ?_⟩
      rw [preimage_relativeComplement hf.1]
      exact mem_complementFamily.mpr ⟨inverseImage f D, ih c hc D hD, rfl⟩
    refine mem_countableUnions.mpr ⟨preimage_subset hf.1 _, mapFamily F (inverseImage f), hm, ?_⟩
    rw [preimage_sUnion hf.1, mapFamily_range hF.1]
  exact hpres a ha A hA

/-- **Source:** Jech, continuous-preimage preservation of Borel levels, p.140.
**Statement:** A continuous inverse image preserves every ordinal Pi rank.
**Proof:** Apply the Sigma theorem to a complement witness and commute preimage
with the carrier-relative complement.
**Formalization:** Uses the same exact source and target carriers as continuity. -/
theorem continuous_borelPi_preimage {f X T Y S a A : V}
    (hf : IsContinuousFrom f X T Y S) (ha : IsOrdinal a)
    (hA : A ∈ˢ borelPi S Y a) : inverseImage f A ∈ˢ borelPi T X a := by
  obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
  rw [preimage_relativeComplement hf.1]
  exact mem_complementFamily.mpr ⟨inverseImage f B, continuous_borelSigma_preimage hf ha hB, rfl⟩

/-!
## Finite unions and intersections at the same level

The countable operations immediately give binary Sigma unions and
binary Pi intersections. For the other two combinations, distribute
an intersection over two countable unions:

$$\left(\bigcup_n A_n\right)\cap\left(\bigcup_m B_m\right)
  =\bigcup_{n,m}(A_n\cap B_m).$$

Each pair of pieces belongs to two earlier Pi levels. Move both to
the larger of those two ranks, which is still below the current rank,
and intersect there. The result is again an allowed earlier Pi piece.
Flatten the pair indices to obtain the required Sigma description.
Complementing proves the Pi union result. Induction on an actual
finite family then gives all finite unions and intersections, including
the empty union and the carrier-relative empty intersection.
-/

/-- **Source:** Jech, finite operations within Borel levels, p.140.
**Definition:** A natural sequence with first value A and all later values B.
**Rationale:** Encodes a binary operation as a countable one without a selection principle.
**Formalization:** An actual graph on omega. -/
noncomputable def twoSetSequence (A B : V) : V := by
  classical
  exact graph omega (fun n => if n = empty then A else B)

/-- **Source:** Jech, binary instances of countable Borel operations, p.140.
**Statement:** The two-value sequence takes values in any family containing A and B.
**Proof:** Inspect its zero and nonzero cases.
**Formalization:** The exact domain is omega even when A equals B. -/
theorem twoSetSequence_function {C A B : V} (hA : A ∈ˢ C) (hB : B ∈ˢ C) :
    IsFunctionFrom (twoSetSequence A B) omega C := by
  classical
  apply graph_isFunctionFrom
  intro n _
  by_cases hn : n = empty
  · simpa only [ite_eq_left hn] using hA
  · simpa only [ite_eq_right hn] using hB

/-- **Source:** Jech, finite Borel operations, p.140.
**Statement:** The range of the two-value sequence is exactly the pair family.
**Proof:** Each output is one of the two values, and zero and one realize both.
**Formalization:** Works without a distinctness condition on the two sets. -/
theorem twoSetSequence_range (A B : V) : ran (twoSetSequence A B) = upair A B := by
  classical
  unfold twoSetSequence
  rw [ran_graph_eq_image]
  apply ext
  intro C
  constructor
  · intro hC
    obtain ⟨n, _, rfl⟩ := mem_image.mp hC
    by_cases hn : n = empty
    · rw [ite_eq_left hn]
      exact mem_upair.mpr (Or.inl rfl)
    · rw [ite_eq_right hn]
      exact mem_upair.mpr (Or.inr rfl)
  · intro hC
    rcases mem_upair.mp hC with rfl | rfl
    · exact mem_image.mpr ⟨empty, empty_mem_omega, (ite_eq_left rfl).symm⟩
    · exact mem_image.mpr ⟨vsucc empty, vsucc_mem_omega empty_mem_omega,
        (ite_eq_right (vsucc_ne_empty empty)).symm⟩

/-- **Source:** Jech, finite Borel operations, p.140.
**Statement:** The union of the two-value sequence is the binary union.
**Proof:** Its range is the pair family defining binary union.
**Formalization:** Equality of the actual union carriers. -/
theorem twoSetSequence_union (A B : V) :
    sUnion (ran (twoSetSequence A B)) = binUnion A B := by
  rw [twoSetSequence_range]
  rfl

/-- **Source:** Jech, finite-union closure of Sigma levels, p.140.
**Statement:** A positive Sigma level is closed under binary unions.
**Proof:** Apply countable-union closure to the two-value sequence.
**Formalization:** The rank remains unchanged. -/
theorem borelSigma_union (hCC : CountableChoice V) {T X a A B : V}
    (hT : IsTopologyOn T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hA : A ∈ˢ borelSigma T X a) (hB : B ∈ˢ borelSigma T X a) :
    binUnion A B ∈ˢ borelSigma T X a := by
  have h := borelSigma_countable_union hCC hT ha han (twoSetSequence_function hA hB)
  rwa [twoSetSequence_union] at h

/-- **Source:** Jech, finite-intersection closure of Pi levels, p.140.
**Statement:** A positive Pi level is closed under binary intersections.
**Proof:** Complement both sets, take their Sigma union, and complement back.
**Formalization:** Carrier bounds are supplied by the Pi-family predicate. -/
theorem borelPi_intersection (hCC : CountableChoice V) {T X a A B : V}
    (hT : IsTopologyOn T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hA : A ∈ˢ borelPi T X a) (hB : B ∈ˢ borelPi T X a) :
    inter A B ∈ˢ borelPi T X a := by
  have h := borelSigma_union hCC hT ha han (borelPi_complement hT ha hA)
    (borelPi_complement hT ha hB)
  rw [← relativeComplement_inter] at h
  have hsub : inter A B ⊆ˢ X := Subset.trans (inter_subset_left _ _)
    (mem_power.mp (borelPi_subset T X a A hA))
  exact mem_complementFamily.mpr ⟨diff X (inter A B), h, (relativeComplement_involution hsub).symm⟩

/-- **Source:** Jech, intersection pieces in the Borel hierarchy, p.140.
**Statement:** The lower-Pi family of a Polish hierarchy is closed under binary intersections.
**Proof:** Move both witnesses to the larger of their two positive earlier ranks,
then intersect in that Pi level.
**Formalization:** The chosen larger rank is still strictly below the given index. -/
theorem lowerBorelPi_intersection (hCC : CountableChoice V) {T X a A B : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a)
    (hA : A ∈ˢ lowerBorelPi T X a) (hB : B ∈ˢ lowerBorelPi T X a) :
    inter A B ∈ˢ lowerBorelPi T X a := by
  obtain ⟨b, hb, hbn, hA⟩ := mem_lowerBorelPi.mp hA
  obtain ⟨c, hc, hcn, hB⟩ := mem_lowerBorelPi.mp hB
  rcases (ha.mem hb).subset_total (ha.mem hc) with hbc | hcb
  · exact mem_lowerBorelPi.mpr ⟨c, hc, hcn, borelPi_intersection hCC hP.1 (ha.mem hc) hcn
      (borelPi_mono hP (ha.mem hb) (ha.mem hc) hbn hbc A hA) hB⟩
  · exact mem_lowerBorelPi.mpr ⟨b, hb, hbn, borelPi_intersection hCC hP.1 (ha.mem hb) hbn hA
      (borelPi_mono hP (ha.mem hc) (ha.mem hb) hcn hcb B hB)⟩

/-- **Source:** Jech, finite-intersection closure of Sigma levels, p.140.
**Statement:** A positive Sigma level of a Polish space is closed under binary intersections.
**Proof:** Distribute over the two witnessing countable unions, intersect earlier
Pi pieces at a common earlier rank, and flatten the two indices.
**Formalization:** The new description is an explicit internally coded sequence. -/
theorem borelSigma_intersection (hCC : CountableChoice V) {T X a A B : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hA : A ∈ˢ borelSigma T X a) (hB : B ∈ˢ borelSigma T X a) :
    inter A B ∈ˢ borelSigma T X a := by
  classical
  by_cases ho : a = vsucc empty
  · subst a
    rw [borelSigma_one] at hA hB ⊢
    exact hP.1.inter_mem hA hB
  rw [borelSigma_equation ha han ho] at hA hB ⊢
  obtain ⟨hAX, F, hF, rfl⟩ := mem_countableUnions.mp hA
  obtain ⟨_, G, hG, rfl⟩ := mem_countableUnions.mp hB
  obtain ⟨p, hp⟩ := (omega_square_equinumerous (V := V)).symm
  let H := graph omega (fun k => inter (value F (pairFirst (value p k)))
    (value G (pairSecond (value p k))))
  have hc : ∀ k, k ∈ˢ (omega : V) →
      pairFirst (value p k) ∈ˢ (omega : V) ∧ pairSecond (value p k) ∈ˢ (omega : V) := by
    intro k hk
    obtain ⟨i, hi, j, hj, he⟩ := mem_prod.mp (function_value_mem hp.1 hk)
    rw [he, pairFirst_kpair, pairSecond_kpair]
    exact ⟨hi, hj⟩
  have hH : IsFunctionFrom H omega (lowerBorelPi T X a) :=
    graph_isFunctionFrom (fun k hk => lowerBorelPi_intersection hCC hP ha
      (function_value_mem hF (hc k hk).1) (function_value_mem hG (hc k hk).2))
  refine mem_countableUnions.mpr ⟨Subset.trans (inter_subset_left _ _) hAX, H, hH, ?_⟩
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (mem_inter.mp hx).1
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp (mem_inter.mp hx).2
    obtain ⟨i, hiA⟩ := mem_ran.mp hA
    obtain ⟨j, hjB⟩ := mem_ran.mp hB
    have hi := hF.2.1 ▸ mem_dom.mpr ⟨A, hiA⟩
    have hj := hG.2.1 ▸ mem_dom.mpr ⟨B, hjB⟩
    obtain ⟨k, hk, hpk⟩ := surjection_value_surjective ⟨hp.1, hp.2.2⟩
      (kpair_mem_prod.mpr ⟨hi, hj⟩)
    refine mem_sUnion.mpr ⟨value H k, value_mem_ran hH.1 (hH.2.1.symm ▸ hk), ?_⟩
    rw [show H = graph omega (fun k => inter (value F (pairFirst (value p k)))
      (value G (pairSecond (value p k)))) from rfl,
      value_graph_on _ _ hk, hpk, pairFirst_kpair, pairSecond_kpair,
      value_eq_of_pair hF.1 hiA, value_eq_of_pair hG.1 hjB]
    exact mem_inter.mpr ⟨hxA, hxB⟩
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    obtain ⟨k, hkC⟩ := mem_ran.mp hC
    have hk := hH.2.1 ▸ mem_dom.mpr ⟨C, hkC⟩
    have hxH := (value_eq_of_pair hH.1 hkC).symm ▸ hxC
    rw [show H = graph omega (fun k => inter (value F (pairFirst (value p k)))
      (value G (pairSecond (value p k)))) from rfl, value_graph_on _ _ hk] at hxH
    exact mem_inter.mpr ⟨mem_sUnion.mpr ⟨_, value_mem_ran hF.1
      (hF.2.1.symm ▸ (hc k hk).1), (mem_inter.mp hxH).1⟩,
      mem_sUnion.mpr ⟨_, value_mem_ran hG.1 (hG.2.1.symm ▸ (hc k hk).2), (mem_inter.mp hxH).2⟩⟩

/-- **Source:** Jech, finite-union closure of Pi levels, p.140.
**Statement:** A positive Pi level of a Polish space is closed under binary unions.
**Proof:** Complement, use the Sigma intersection theorem, and complement back.
**Formalization:** Every complement remains relative to the same carrier. -/
theorem borelPi_union (hCC : CountableChoice V) {T X a A B : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hA : A ∈ˢ borelPi T X a) (hB : B ∈ˢ borelPi T X a) :
    binUnion A B ∈ˢ borelPi T X a := by
  have h := borelSigma_intersection hCC hP ha han (borelPi_complement hP.1 ha hA)
    (borelPi_complement hP.1 ha hB)
  rw [← relativeComplement_binUnion] at h
  have hsub : binUnion A B ⊆ˢ X := by
    intro x hx
    rcases mem_binUnion.mp hx with h | h
    · exact mem_power.mp (borelPi_subset T X a A hA) x h
    · exact mem_power.mp (borelPi_subset T X a B hB) x h
  exact mem_complementFamily.mpr ⟨diff X (binUnion A B), h, (relativeComplement_involution hsub).symm⟩

/-- **Source:** Jech, initial sets retained in higher Borel levels, p.140.
**Statement:** Every open Polish set lies in each positive Sigma level.
**Proof:** Move its rank-one description up by monotonicity.
**Formalization:** The positive ordinal contains zero and hence contains rank one as a subset. -/
theorem open_mem_borelSigma {T X a A : V} (hP : IsPolishSpace T X)
    (ha : IsOrdinal a) (han : a ≠ empty) (hA : A ∈ˢ T) : A ∈ˢ borelSigma T X a := by
  apply borelSigma_mono hP ordinal_empty.succ ha (vsucc_ne_empty empty)
    (ha.succ_subset_iff.mpr (ha.zero_mem_iff.mpr han))
  rwa [borelSigma_one]

/-- **Source:** Jech, initial sets retained in higher Borel levels, p.140.
**Statement:** Every closed Polish set lies in each positive Pi level.
**Proof:** Complement its open complement, which is in the corresponding Sigma level.
**Formalization:** Double complementation uses the closed set's carrier bound. -/
theorem closed_mem_borelPi {T X a A : V} (hP : IsPolishSpace T X)
    (ha : IsOrdinal a) (han : a ≠ empty) (hA : IsClosed T X A) : A ∈ˢ borelPi T X a :=
  mem_complementFamily.mpr ⟨diff X A, open_mem_borelSigma hP ha han hA.2,
    (relativeComplement_involution hA.1).symm⟩

private theorem finite_union_closed {C F : V} (hz : (empty : V) ∈ˢ C)
    (hu : ∀ {A B}, A ∈ˢ C → B ∈ˢ C → binUnion A B ∈ˢ C)
    (hfin : FiniteSet F) (hF : F ⊆ˢ C) : sUnion F ∈ˢ C := by
  apply finiteSet_induction (fun F => F ⊆ˢ C → sUnion F ∈ˢ C) ?_ ?_ hfin hF
  · intro _
    have he : sUnion (empty : V) = empty := eq_empty (by
      intro x hx
      obtain ⟨A, hA, _⟩ := mem_sUnion.mp hx
      exact not_mem_empty A hA)
    exact he.symm ▸ hz
  · intro F A _ ih hs
    rw [familyUnion_adjoin]
    exact hu (ih (fun B hB => hs B (mem_binUnion.mpr (Or.inl hB))))
      (hs A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))

private theorem finite_intersection_closed {X C F : V} (hx : X ∈ˢ C)
    (hi : ∀ {A B}, A ∈ˢ C → B ∈ˢ C → inter A B ∈ˢ C)
    (hfin : FiniteSet F) (hF : F ⊆ˢ C) : familyInter X F ∈ˢ C := by
  apply finiteSet_induction (fun F => F ⊆ˢ C → familyInter X F ∈ˢ C) ?_ ?_ hfin hF
  · intro _
    rw [familyInter_empty]
    exact hx
  · intro F A _ ih hs
    rw [familyInter_adjoin]
    exact hi (ih (fun B hB => hs B (mem_binUnion.mpr (Or.inl hB))))
      (hs A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))

/-- **Source:** Jech, finite unions of Sigma sets, p.140.
**Statement:** A finite union from one positive Sigma level stays at that level.
**Proof:** Induct on the finite family using empty-set membership and binary closure.
**Formalization:** Includes the empty family. -/
theorem borelSigma_finite_union (hCC : CountableChoice V) {T X a F : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hfin : FiniteSet F) (hF : F ⊆ˢ borelSigma T X a) : sUnion F ∈ˢ borelSigma T X a :=
  finite_union_closed (open_mem_borelSigma hP ha han hP.1.empty_mem)
    (borelSigma_union hCC hP.1 ha han) hfin hF

/-- **Source:** Jech, finite intersections of Sigma sets, p.140.
**Statement:** A finite relative intersection from a positive Sigma level remains at that level.
**Proof:** Induct from the whole carrier using binary intersection closure.
**Formalization:** The empty intersection equals the actual ambient carrier. -/
theorem borelSigma_finite_intersection (hCC : CountableChoice V) {T X a F : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hfin : FiniteSet F) (hF : F ⊆ˢ borelSigma T X a) : familyInter X F ∈ˢ borelSigma T X a :=
  finite_intersection_closed (open_mem_borelSigma hP ha han hP.1.whole_mem)
    (borelSigma_intersection hCC hP ha han) hfin hF

/-- **Source:** Jech, finite unions of Pi sets, p.140.
**Statement:** A finite union from one positive Pi level stays at that level.
**Proof:** Finite-family induction uses the closed empty set and binary Pi unions.
**Formalization:** No nonempty-family qualification is required. -/
theorem borelPi_finite_union (hCC : CountableChoice V) {T X a F : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hfin : FiniteSet F) (hF : F ⊆ˢ borelPi T X a) : sUnion F ∈ˢ borelPi T X a :=
  finite_union_closed (closed_mem_borelPi hP ha han hP.1.closed_empty)
    (borelPi_union hCC hP ha han) hfin hF

/-- **Source:** Jech, finite intersections of Pi sets, p.140.
**Statement:** A finite relative intersection from one positive Pi level remains at that level.
**Proof:** Induct from the closed whole carrier using binary Pi intersections.
**Formalization:** The family and its finiteness witness are internal sets and graphs. -/
theorem borelPi_finite_intersection (hCC : CountableChoice V) {T X a F : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hfin : FiniteSet F) (hF : F ⊆ˢ borelPi T X a) : familyInter X F ∈ˢ borelPi T X a :=
  finite_intersection_closed (closed_mem_borelPi hP ha han hP.1.closed_whole)
    (borelPi_intersection hCC hP.1 ha han) hfin hF

end Jech.Chapter11
