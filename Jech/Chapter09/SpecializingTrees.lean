import Jech.Chapter02.FiniteSequenceFolds
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.RationalOrdinalOrderedField
import Jech.Chapter09.SpecialTrees
import Jech.Chapter09.TreeRationalOrder

/-!
# Special trees and countable antichain covers

## Exercise 9.9

**Statement.** An Aronszajn tree is special if and only if its node
set is the union of countably many antichains.

A tree is **special** when its nodes can be assigned rational numbers
so that the assigned value strictly increases along every branch.
Different incomparable nodes may receive the same value. The word
therefore asks for a strictly order-preserving map, not an order
isomorphism with a subset of the rationals.

The equivalence has a useful general form: it holds for any tree,
without a height or level-size assumption. In fact, its proof only
uses the strict partial order. All covers and rational assignments
below are actual internal function graphs.

<details class="proof" markdown="1">
<summary>Solution by an explicit rational assignment</summary>

If a rational assignment strictly increases along the tree, each of
its rational fibres is an antichain. Enumerating the already constructed
rational set gives a sequence of such fibres covering the tree.

Conversely, suppose the tree is covered by antichains $A_n$.
Give each node $t$ its least cover index $c(t)$. Comparable nodes
have different indices. Let $P_t(m)$ mean that some node at or below
$t$ has index $m$, and put

$$
\pi(t)=\sum_{m\leq c(t),\ P_t(m)}2^{-(m+1)}.
$$

This is a finite sum of rational numbers. If $s<t$, every index
occurring below $s$ also occurs below $t$, while $c(t)$ does not occur
at or below $s$. At index $c(t)$ the new sum therefore gains the
positive term $2^{-(c(t)+1)}$. Write $S_i$ for the sum before index $i$
and $w_i$ for the weight at $i$. The quantity $S_i+2w_i$ decreases
weakly as the prefix length grows, since the next term contributes
at most $w_i$ and $2w_{i+1}=w_i$. Each finite prefix sum stays strictly
below its own bound because the weights are positive. At the missing
label $c(t)$ the old sum gains nothing, so the bound from the following
index leaves strictly less than $w_{c(t)}$ for the old tail. Consequently
$\pi(s)<\pi(t)$.

This explicit formula also explains the source's finite-range
induction hint. On the union of the first $n+1$ colour classes, only
the first $n+1$ binary choices affect the assigned rationals, so only
finitely many rational values occur. The formula performs those
finite decisions at once. Least natural indices, finite rational
arithmetic, Separation, and Replacement suffice; there is no new
simultaneous Choice assumption.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def weightTerm (z : V) (w : V → V) (P : V → Prop) (i : V) : V := by
  classical
  exact if P i then w i else z

private noncomputable def weightTerms (K z n : V) (w : V → V) (P : V → Prop) : V :=
  boundedGraph n K (weightTerm z w P)

private noncomputable def weightSumStep (K z n : V) (add : V → V → V)
    (w : V → V) (P : V → Prop) : V :=
  boundedGraph (prod n K) K
    (fun p => add (pairSecond p) (value (weightTerms K z n w P) (pairFirst p)))

private noncomputable def weightSum (K z n : V) (add : V → V → V)
    (w : V → V) (P : V → Prop) : V :=
  finiteFold K (weightSumStep K z n add w P) z n

section WeightSums

variable {K z o : V} {lt : V → V → Prop} {add mul : V → V → V} {neg inv w : V → V}

private theorem weightTerm_mem (h : IsOrderedFieldOn lt K z o add mul neg inv)
    {P : V → Prop} {i : V} (hw : w i ∈ˢ K) : weightTerm z w P i ∈ˢ K := by
  unfold weightTerm
  split
  · exact hw
  · exact h.zero_mem

private theorem weightSumStep_value (h : IsOrderedFieldOn lt K z o add mul neg inv)
    {P : V → Prop} {i a n : V} (hi : i ∈ˢ n) (ha : a ∈ˢ K) (hw : w i ∈ˢ K) :
    value (weightSumStep K z n add w P) (kpair i a) = add a (weightTerm z w P i) := by
  have ht : value (weightTerms K z n w P) i = weightTerm z w P i :=
    value_boundedGraph hi (weightTerm_mem h hw)
  unfold weightSumStep
  have hval : add (pairSecond (kpair i a)) (value (weightTerms K z n w P) (pairFirst (kpair i a))) =
      add a (weightTerm z w P i) := by rw [pairFirst_kpair, pairSecond_kpair, ht]
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hi, ha⟩)
    (hval.symm ▸ h.add_closed ha (weightTerm_mem h hw)), hval]

private theorem weightSumStep_function (h : IsOrderedFieldOn lt K z o add mul neg inv)
    {P : V → Prop} {n : V} (hw : ∀ i, i ∈ˢ n → w i ∈ˢ K) :
    IsFunctionFrom (weightSumStep K z n add w P) (prod n K) K := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod.mp hp
  have ht := weightTerm_mem (P := P) (w := w) h (hw i hi)
  rw [pairFirst_kpair, pairSecond_kpair,
    show value (weightTerms K z n w P) i = weightTerm z w P i from value_boundedGraph hi ht]
  exact h.add_closed ha ht

variable (h : IsOrderedFieldOn lt K z o add mul neg inv)
variable (hw : ∀ i, i ∈ˢ (omega : V) → w i ∈ˢ K)
variable (hp : ∀ i, i ∈ˢ (omega : V) → lt z (w i))
variable (hd : ∀ i, i ∈ˢ (omega : V) → add (w (vsucc i)) (w (vsucc i)) = w i)

include h hw in
private theorem weightSum_mem (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    weightSum K z n add w P ∈ˢ K :=
  finiteFold_mem hn h.zero_mem (weightSumStep_function h (fun i hi => hw i (omega_transitive _ _ hn hi)))

include h in
private theorem weightSum_zero (P : V → Prop) : weightSum K z empty add w P = z :=
  finiteFold_zero h.zero_mem (weightSumStep_function h (fun _ hi => (not_mem_empty _ hi).elim))

include h hw in
private theorem weightSum_succ (P : V → Prop) {n : V} (hn : n ∈ˢ (omega : V)) :
    weightSum K z (vsucc n) add w P = add (weightSum K z n add w P) (weightTerm z w P n) := by
  have hshort := weightSumStep_function (P := P) h (fun i hi => hw i (omega_transitive _ _ hn hi))
  have hlong := weightSumStep_function (P := P) h
    (fun i hi => hw i (omega_transitive _ _ (vsucc_mem_omega hn) hi))
  have hagree (i : V) (hi : i ∈ˢ n) (a : V) (ha : a ∈ˢ K) :
      value (weightSumStep K z n add w P) (kpair i a) =
        value (weightSumStep K z (vsucc n) add w P) (kpair i a) := by
    have hiw := hw i (omega_transitive _ _ hn hi)
    rw [weightSumStep_value h hi ha hiw,
      weightSumStep_value h (mem_vsucc.mpr (Or.inl hi)) ha hiw]
  change finiteFold K (weightSumStep K z (vsucc n) add w P) z (vsucc n) = _
  rw [finiteFold_succ hn h.zero_mem hshort hlong hagree]
  exact weightSumStep_value h (self_mem_vsucc n) (weightSum_mem h hw P hn) (hw n hn)

include h in
private theorem weightAdd_mono_left {a b c : V} (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K)
    (hab : OrderLE lt a b) : OrderLE lt (add c a) (add c b) := by
  rcases hab with hab | rfl
  · exact Or.inl (h.add_lt_add_left ha hb hc hab)
  · exact Or.inr rfl

include h in
private theorem weightAdd_mono_right {a b c : V} (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K)
    (hab : OrderLE lt a b) : OrderLE lt (add a c) (add b c) := by
  rw [h.add_comm ha hc, h.add_comm hb hc]
  exact weightAdd_mono_left h ha hb hc hab

include h hw hp in
private theorem weightSum_predicate_mono (P Q : V → Prop) {n : V} (hn : n ∈ˢ (omega : V))
    (hPQ : ∀ i, i ∈ˢ n → P i → Q i) : OrderLE lt (weightSum K z n add w P) (weightSum K z n add w Q) := by
  revert hPQ
  refine natural_induction (fun n => (∀ i, i ∈ˢ n → P i → Q i) →
    OrderLE lt (weightSum K z n add w P) (weightSum K z n add w Q)) ?_ ?_ hn
  · intro _
    rw [weightSum_zero (w := w) h P, weightSum_zero (w := w) h Q]
    exact Or.inr rfl
  · intro i hi ih hPQ
    have hiw := hw i hi
    have hP := weightSum_mem h hw P hi
    have hQ := weightSum_mem h hw Q hi
    have hTP := weightTerm_mem (P := P) h hiw
    have hTQ := weightTerm_mem (P := Q) h hiw
    have hterms : OrderLE lt (weightTerm z w P i) (weightTerm z w Q i) := by
      classical
      unfold weightTerm
      by_cases hPi : P i
      · rw [ite_eq_left hPi, ite_eq_left (hPQ i (self_mem_vsucc i) hPi)]
        exact Or.inr rfl
      · rw [ite_eq_right hPi]
        split
        · exact Or.inl (hp i hi)
        · exact Or.inr rfl
    rw [weightSum_succ h hw P hi, weightSum_succ h hw Q hi]
    exact h.le_trans (h.add_closed hP hTP) (h.add_closed hQ hTP) (h.add_closed hQ hTQ)
      (weightAdd_mono_right h hP hQ hTP (ih (fun i hi => hPQ i (mem_vsucc.mpr (Or.inl hi)))))
      (weightAdd_mono_left h hTP hTQ hQ hterms)

private theorem weightOrder_of_succ {R : V → V → Prop} {f : V → V}
    (hf : ∀ i, i ∈ˢ (omega : V) → f i ∈ˢ K) (hrefl : ∀ a, R a a)
    (htrans : ∀ {a b c}, a ∈ˢ K → b ∈ˢ K → c ∈ˢ K → R a b → R b c → R a c)
    (hstep : ∀ i, i ∈ˢ (omega : V) → R (f i) (f (vsucc i)))
    {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    R (f m) (f n) := by
  refine natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n → R (f m) (f n))
    ?_ ?_ hn m hm hmn
  · intro j _ hj
    rw [Subset.antisymm hj (empty_subset j)]
    exact hrefl _
  · intro i hi ih j hj hji
    rcases ((ordinal_natural hj).subset_iff (ordinal_natural hi).succ).mp hji with he | hj'
    · rw [he]
      exact hrefl _
    · have hsub : j ⊆ˢ i := by
        rcases mem_vsucc.mp hj' with h | rfl
        · exact (ordinal_natural hi).subset_of_mem h
        · exact Subset.refl _
      exact htrans (hf j hj) (hf i hi) (hf (vsucc i) (vsucc_mem_omega hi)) (ih j hj hsub) (hstep i hi)

include h hw hp in
private theorem weightSum_length_mono (P : V → Prop) {m n : V}
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    OrderLE lt (weightSum K z m add w P) (weightSum K z n add w P) := by
  refine weightOrder_of_succ (K := K) (f := fun i => weightSum K z i add w P)
    (fun _ hi => weightSum_mem h hw P hi) (orderLE_refl lt) h.le_trans ?_ hm hn hmn
  intro i hi
  have hsum := weightSum_mem h hw P hi
  rw [weightSum_succ h hw P hi]
  classical
  unfold weightTerm
  split
  · have hlt := h.add_lt_add_left h.zero_mem (hw i hi) hsum (hp i hi)
    rw [h.add_zero hsum] at hlt
    exact Or.inl hlt
  · rw [h.add_zero hsum]
    exact Or.inr rfl

include h hw hp hd in
private theorem weightSum_tail_strict (P : V → Prop) {m n : V}
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    lt (weightSum K z n add w P) (add (weightSum K z m add w P) (add (w m) (w m))) := by
  let S := fun i => weightSum K z i add w P
  let B := fun i => add (S i) (add (w i) (w i))
  have hS (i : V) (hi : i ∈ˢ (omega : V)) : S i ∈ˢ K := weightSum_mem h hw P hi
  have hB (i : V) (hi : i ∈ˢ (omega : V)) : B i ∈ˢ K :=
    h.add_closed (hS i hi) (h.add_closed (hw i hi) (hw i hi))
  have hpos (i : V) (hi : i ∈ˢ (omega : V)) : lt (w i) (add (w i) (w i)) := by
    have hh := h.add_lt_add_left h.zero_mem (hw i hi) (hw i hi) (hp i hi)
    rwa [h.add_zero (hw i hi)] at hh
  have hSB (i : V) (hi : i ∈ˢ (omega : V)) : lt (S i) (B i) := by
    have hww := h.add_closed (hw i hi) (hw i hi)
    have hh := h.add_lt_add_left h.zero_mem hww (hS i hi)
      (h.trans h.zero_mem (hw i hi) hww (hp i hi) (hpos i hi))
    rw [h.add_zero (hS i hi)] at hh
    exact hh
  have hbudget (i : V) (hi : i ∈ˢ (omega : V)) : OrderLE lt (B (vsucc i)) (B i) := by
    change OrderLE lt (add (weightSum K z (vsucc i) add w P) (add (w (vsucc i)) (w (vsucc i)))) _
    rw [hd i hi, weightSum_succ h hw P hi]
    classical
    unfold weightTerm
    split
    · rw [h.add_assoc (hS i hi) (hw i hi) (hw i hi)]
      exact Or.inr rfl
    · rw [h.add_zero (hS i hi)]
      exact Or.inl (h.add_lt_add_left (hw i hi) (h.add_closed (hw i hi) (hw i hi)) (hS i hi) (hpos i hi))
  change lt (S n) (B m)
  rcases (ordinal_natural hm).subset_total (ordinal_natural hn) with hmn | hnm
  · have hbound := weightOrder_of_succ (R := fun a b => OrderLE lt b a) (f := B) hB
      (orderLE_refl lt) (fun ha hb hc hab hbc => h.le_trans hc hb ha hbc hab) hbudget hm hn hmn
    rcases hbound with hlt | he
    · exact h.trans (hS n hn) (hB n hn) (hB m hm) (hSB n hn) hlt
    · exact he ▸ hSB n hn
  · rcases weightSum_length_mono h hw hp P hn hm hnm with hlt | he
    · exact h.trans (hS n hn) (hS m hm) (hB m hm) hlt (hSB m hm)
    · have heS : S n = S m := he
      rw [heS]
      exact hSB m hm

include h hw hp hd in
private theorem weightSum_strict (P Q : V → Prop) {m n : V}
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmono : ∀ i, i ∈ˢ m → P i → Q i) (hP : ¬ P m) (hQ : Q m) :
    lt (weightSum K z n add w P) (weightSum K z (vsucc m) add w Q) := by
  classical
  have htail := weightSum_tail_strict h hw hp hd P (vsucc_mem_omega hm) hn
  have hprefix := weightSum_predicate_mono h hw hp P Q hm hmono
  rw [weightSum_succ h hw P hm, weightTerm, ite_eq_right hP,
    h.add_zero (weightSum_mem h hw P hm), hd m hm] at htail
  rw [weightSum_succ h hw Q hm, weightTerm, ite_eq_left hQ]
  have hle := weightAdd_mono_right h (weightSum_mem h hw P hm) (weightSum_mem h hw Q hm) (hw m hm) hprefix
  rcases hle with hlt | he
  · exact h.trans (weightSum_mem h hw P hn) (h.add_closed (weightSum_mem h hw P hm) (hw m hm))
      (h.add_closed (weightSum_mem h hw Q hm) (hw m hm)) htail hlt
  · exact he ▸ htail

end WeightSums

/-- **Source:** Jech, Chapter 9, Exercise 9.9, p.122.
**Definition:** An actual omega-indexed graph lists antichains whose union is the full carrier.
**Rationale:** Empty and repeated members are allowed, so finite covers are included.
**Formalization:** The graph takes values in the actual power set of the carrier. -/
def IsCountableAntichainCover (r : V → V → Prop) (T A : V) : Prop :=
  IsFunctionFrom A omega (power T) ∧
    (∀ n, n ∈ˢ omega → IsAntichainOn r T (value A n)) ∧ sUnion (ran A) = T

/-- **Source:** Jech, Chapter 9, Exercise 9.9, p.122.
**Definition:** The carrier is a countable union of antichains when such an internal cover graph exists.
**Rationale:** This is the exact covering property in the exercise.
**Formalization:** No external sequence or simultaneous arbitrary choices replace the graph. -/
def HasCountableAntichainCover (r : V → V → Prop) (T : V) : Prop :=
  ∃ A : V, IsCountableAntichainCover r T A

/-- **Source:** Jech, Chapter 9, special trees after Theorem 9.16 and Exercise 9.9, pp.117,122.
**Definition:** A rational specialization is an actual strictly order-preserving function into the rational carrier.
**Rationale:** Equal values may occur only at incomparable nodes.
**Formalization:** Uses Chapter 2's strict order-preserving graph predicate and Chapter 4's actual rationals. -/
def HasRationalSpecialization (r : V → V → Prop) (T : V) : Prop :=
  ∃ f : V, OrderPreserving r TreeRationalLT T rationalOrdinalSet f

/-- **Source:** Jech, Chapter 9, special trees after Theorem 9.16 and Exercise 9.9, pp.117,122.
**Statement:** The native specialization predicate agrees with the original rational presentation.
**Proof:** Keep the same graph and compare the carrier and the strict order.
**Formalization:** This compatibility statement is independent of the native specialization existence proof. -/
theorem hasRationalSpecialization_iff_legacy {r : V → V → Prop} {T : V} :
    HasRationalSpecialization r T ↔ ∃ f : V, OrderPreserving r RationalLT T rationalSet f := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, (rationalOrdinalSet_eq_rationalSet (V := V)) ▸ hf.1,
      fun x hx y hy hxy => treeRationalLT_iff_legacy.mp (hf.2 x hx y hy hxy)⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ hf.1,
      fun x hx y hy hxy => treeRationalLT_iff_legacy.mpr (hf.2 x hx y hy hxy)⟩

/-- **Source:** Jech, Chapter 9, special Aronszajn trees, p.117.
**Definition:** A special Aronszajn tree is an Aronszajn tree with a rational specialization.
**Rationale:** This separates the height and branch conditions from the extra rational labelling.
**Formalization:** The definition asserts no existence of an Aronszajn tree. -/
def IsSpecialAronszajnTreeOn (r : V → V → Prop) (T : V) : Prop :=
  IsAronszajnTreeOn r T ∧ HasRationalSpecialization r T

/-- **Source:** Jech, Chapter 9, Exercise 9.9, cover normalization.
**Definition:** Label a node by the least natural index of a covering antichain containing it.
**Rationale:** Least indices remove overlaps without choosing arbitrary representatives.
**Formalization:** The assignment is totalized outside the covered carrier; its proved specification is carrier-restricted. -/
noncomputable def antichainCoverLabel (A t : V) : V :=
  ordinalLeast omega (fun n => t ∈ˢ value A n)

/-- **Source:** Jech, Chapter 9, Exercise 9.9, least-index normalization.
**Statement:** A covered node has a natural label and belongs to the antichain with that label.
**Proof:** Covering gives a nonempty set of suitable natural indices, to which ordinal leastness applies.
**Formalization:** No set-theoretic Choice is used. -/
theorem antichainCoverLabel_spec {r : V → V → Prop} {T A t : V}
    (hA : IsCountableAntichainCover r T A) (ht : t ∈ˢ T) :
    antichainCoverLabel A t ∈ˢ omega ∧ t ∈ˢ value A (antichainCoverLabel A t) := by
  obtain ⟨X, hX, htX⟩ := mem_sUnion.mp (hA.2.2.symm ▸ ht)
  obtain ⟨n, hn, he⟩ := (sequence_enumerates_range
    ⟨ordinal_omega, hA.1.1, hA.1.2.1⟩).mp hX
  have hs := ordinalLeast_spec ordinal_omega (fun n => t ∈ˢ value A n)
    ⟨n, hn, he.symm ▸ htX⟩
  exact ⟨hs.1, hs.2.1⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.9, antichain labels on chains.
**Statement:** Strictly comparable nodes have different least cover labels.
**Proof:** Equal labels would place them in one antichain.
**Formalization:** Only the ambient strict partial order and the actual cover graph are needed. -/
theorem antichainCoverLabel_ne_of_lt {r : V → V → Prop} {T A x y : V}
    (hr : IsStrictOrderOn r T) (hA : IsCountableAntichainCover r T A)
    (hx : x ∈ˢ T) (hy : y ∈ˢ T) (hxy : r x y) :
    antichainCoverLabel A x ≠ antichainCoverLabel A y := by
  intro he
  have hsx := antichainCoverLabel_spec hA hx
  have hsy := antichainCoverLabel_spec hA hy
  exact (hA.2.1 _ hsx.1).2 x hsx.2 y (he.symm ▸ hsy.2)
    (hr.ne_of_lt hx hxy) hxy

private def historyHasLabel (r : V → V → Prop) (T A t i : V) : Prop :=
  ∃ s, s ∈ˢ T ∧ (s = t ∨ r s t) ∧ antichainCoverLabel A s = i

private theorem antichainCoverLabel_mem (A t : V) : antichainCoverLabel A t ∈ˢ omega := by
  classical
  unfold antichainCoverLabel ordinalLeast
  split
  · next h => exact (Classical.choose_spec h).1
  · exact empty_mem_omega

local notation "ratZero" => rationalOrdinalNat empty
local notation "ratOne" => rationalOrdinalNat (vsucc empty)
private abbrev OrdinalRationalLaws (V : Type u) [SetTheory V] : Prop :=
  IsOrderedFieldOn RationalOrdinalLT (rationalOrdinalSet : V) ratZero ratOne
    rationalOrdinalAdd rationalOrdinalMul rationalOrdinalNeg rationalOrdinalInv

/-- **Source:** Jech, Chapter 9, Exercise 9.9, finite-range construction.
**Definition:** Sum the weights of the labels in a node's closed history, ending at its own label.
**Rationale:** The weight of a new label dominates each finite collection of later weights.
**Formalization:** The coefficients are a function graph on the successor of the node's internal label. -/
noncomputable def rationalSpecializingValue (r : V → V → Prop) (T A t : V) : V :=
  weightSum rationalOrdinalSet ratZero (vsucc (antichainCoverLabel A t)) rationalOrdinalAdd
    dyadicOrdinalWeight (historyHasLabel r T A t)

/-- **Source:** Jech, Chapter 9, Exercise 9.9, the rational specialization graph.
**Statement:** The finite dyadic assignment preserves strict order in the ordinal rational field.
**Proof:** Histories increase along the relation. At the later node's own label, its sum gains
a term whose weight dominates any finite sum of terms at larger labels.
**Formalization:** The finite sums and both orders are internal. The ordered-field laws and the
dyadic doubling identity are stated explicitly. -/
theorem rationalSpecializingValue_orderPreservingOrdinal {r : V → V → Prop} {T A : V}
    (hF : IsOrderedFieldOn RationalOrdinalLT (rationalOrdinalSet : V) ratZero ratOne
      rationalOrdinalAdd rationalOrdinalMul rationalOrdinalNeg rationalOrdinalInv)
    (hDouble : ∀ i, i ∈ˢ (omega : V) →
      rationalOrdinalAdd (dyadicOrdinalWeight (vsucc i)) (dyadicOrdinalWeight (vsucc i)) =
        dyadicOrdinalWeight i)
    (hr : IsStrictOrderOn r T) (hA : IsCountableAntichainCover r T A) :
    OrderPreserving r RationalOrdinalLT T rationalOrdinalSet
      (graph T (rationalSpecializingValue r T A)) := by
  have hw (i : V) (hi : i ∈ˢ (omega : V)) : dyadicOrdinalWeight i ∈ˢ rationalOrdinalSet :=
    dyadicOrdinalWeight_mem hi
  have hp (i : V) (hi : i ∈ˢ (omega : V)) : RationalOrdinalLT ratZero (dyadicOrdinalWeight i) :=
    dyadicOrdinalWeight_pos hi
  refine ⟨graph_isFunctionFrom (fun t _ =>
    weightSum_mem hF hw (historyHasLabel r T A t) (vsucc_mem_omega (antichainCoverLabel_mem A t))), ?_⟩
  intro x hx y hy hxy
  rw [value_graph_on T (rationalSpecializingValue r T A) hx,
    value_graph_on T (rationalSpecializingValue r T A) hy]
  unfold rationalSpecializingValue
  apply weightSum_strict hF hw hp hDouble _ _ (antichainCoverLabel_mem A y)
    (vsucc_mem_omega (antichainCoverLabel_mem A x))
  · intro i _ hi
    obtain ⟨s, hs, hst, hlabel⟩ := hi
    refine ⟨s, hs, Or.inr ?_, hlabel⟩
    rcases hst with he | hsx
    · exact he ▸ hxy
    · exact hr.trans hs hx hy hsx hxy
  · rintro ⟨s, hs, hst, hlabel⟩
    have hsy : r s y := by
      rcases hst with he | hsx
      · exact he ▸ hxy
      · exact hr.trans hs hx hy hsx hxy
    exact antichainCoverLabel_ne_of_lt hr hA hs hy hsy hlabel
  · exact ⟨y, hy, Or.inl rfl, rfl⟩

private noncomputable def legacyDyadicSum (P : Nat → Prop) (n : Nat) : Rat := by
  classical
  exact Nat.rec 0 (fun i s => s + if P i then dyadicRational i else 0) n

private theorem legacyDyadicSum_succ (P : Nat → Prop) (n : Nat) [Decidable (P n)] :
    legacyDyadicSum P (n + 1) = legacyDyadicSum P n + (if P n then dyadicRational n else 0) := by
  classical
  by_cases h : P n <;> simp [legacyDyadicSum, h]

/-- **Source:** Jech, Chapter 9, Exercise 9.9, explicit finite dyadic assignment.
**Definition:** The former numeral-based formula for the same specialization value.
**Rationale:** The formula provides an exact comparison with the earlier implementation.
**Formalization:** This definition encodes the sum after computing it in Lean rationals. -/
noncomputable def rationalSpecializingValue_legacy (r : V → V → Prop) (T A t : V) : V :=
  rationalCode (legacyDyadicSum (fun i => historyHasLabel r T A t (vnat i))
    (naturalValue (antichainCoverLabel A t) + 1))

private theorem dyadicWeightSum_code (hF : OrdinalRationalLaws V) (P : V → Prop) (n : Nat) :
    weightSum rationalOrdinalSet ratZero (vnat n) rationalOrdinalAdd dyadicOrdinalWeight P =
      rationalCode (legacyDyadicSum (fun i => P (vnat i)) n) := by
  induction n with
  | zero =>
    exact weightSum_zero hF P
  | succ n ih =>
    classical
    change weightSum rationalOrdinalSet ratZero (vsucc (vnat n)) rationalOrdinalAdd dyadicOrdinalWeight P =
      rationalCode (legacyDyadicSum (fun i => P (vnat i)) (n + 1))
    rw [weightSum_succ hF (fun _ hi => dyadicOrdinalWeight_mem hi) P (vnat_mem_omega n),
      ih, legacyDyadicSum_succ, weightTerm]
    by_cases h : P (vnat n)
    · rw [ite_eq_left h, ite_eq_left h, dyadicOrdinalWeight_vnat, rationalOrdinalAdd_code]
    · rw [ite_eq_right h, ite_eq_right h]
      change rationalOrdinalAdd (rationalCode _) (rationalCode (0 : Rat)) = _
      rw [rationalOrdinalAdd_code]

/-- **Source:** Jech, Chapter 9, Exercise 9.9, explicit finite dyadic assignment.
**Statement:** The new finite fold computes exactly the earlier specialization value.
**Proof:** The internal and typed calculations start at zero and add the same weight
at every position in the closed history.
**Formalization:** This proves equality of normalized rational codes for every input. -/
theorem rationalSpecializingValue_eq_legacy
    (r : V → V → Prop) (T A t : V) :
    rationalSpecializingValue r T A t = rationalSpecializingValue_legacy r T A t := by
  let n := naturalValue (antichainCoverLabel A t)
  have hn : (vnat n : V) = antichainCoverLabel A t := vnat_naturalValue (antichainCoverLabel_mem A t)
  change weightSum rationalOrdinalSet ratZero (vsucc (antichainCoverLabel A t)) rationalOrdinalAdd
    dyadicOrdinalWeight (historyHasLabel r T A t) =
      rationalCode (legacyDyadicSum (fun i => historyHasLabel r T A t (vnat i)) (n + 1))
  rw [← hn]
  exact dyadicWeightSum_code (rationalOrdinalOrderedField (V := V)) _ (n + 1)

/-- **Source:** Jech, Chapter 9, Exercise 9.9, the rational specialization graph.
**Statement:** The explicit dyadic graph is strictly order-preserving from the covered partial order to the rationals.
**Proof:** Apply the internal sum comparison to the native ordered field and its ordinal dyadic weights.
**Formalization:** The function takes values in the reduced ordinal rational carrier. -/
theorem rationalSpecializingValue_orderPreserving {r : V → V → Prop} {T A : V}
    (hr : IsStrictOrderOn r T) (hA : IsCountableAntichainCover r T A) :
    OrderPreserving r TreeRationalLT T rationalOrdinalSet
      (graph T (rationalSpecializingValue r T A)) := by
  have h := rationalSpecializingValue_orderPreservingOrdinal (rationalOrdinalOrderedField (V := V))
    (fun _ hi => dyadicOrdinalWeight_double hi) hr hA
  refine ⟨h.1, ?_⟩
  intro x hx y hy hxy
  exact (treeRationalLT_iff (function_value_mem h.1 hx) (function_value_mem h.1 hy)).mpr
    (h.2 x hx y hy hxy)

/-- **Source:** Jech, Chapter 9, Exercise 9.9, antichain-cover implication.
**Statement:** Every strict partial order with a countable antichain cover has a rational specialization.
**Proof:** Take the internal graph of the explicit finite dyadic assignment.
**Formalization:** The result is stronger than the Aronszajn case and has no additional Choice hypothesis. -/
theorem rationalSpecialization_of_antichainCover {r : V → V → Prop} {T : V}
    (hr : IsStrictOrderOn r T) (hcover : HasCountableAntichainCover r T) :
    HasRationalSpecialization r T := by
  obtain ⟨A, hA⟩ := hcover
  exact ⟨_, rationalSpecializingValue_orderPreserving hr hA⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.9, rational-fibre implication.
**Statement:** A rational specialization gives an actual countable antichain cover.
**Proof:** Enumerate the rational set and take the corresponding separated fibres of the specialization graph.
**Formalization:** The existing internal rational enumeration supplies all indices, with no new Choice. -/
theorem antichainCover_of_rationalSpecialization {r : V → V → Prop} {T : V}
    (hf : HasRationalSpecialization r T) : HasCountableAntichainCover r T := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨e, he⟩ := (treeRational_countable : CountableSet (rationalOrdinalSet : V)).symm
  let F : V → V := fun n => sep T (fun t => value f t = value e n)
  refine ⟨graph omega F, graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset), ?_, ?_⟩
  · intro n hn
    rw [value_graph_on omega F hn]
    refine ⟨sep_subset, ?_⟩
    intro x hx y hy _ hxy
    obtain ⟨hxT, hxv⟩ := mem_sep.mp hx
    obtain ⟨hyT, hyv⟩ := mem_sep.mp hy
    have hlt := hf.2 x hxT y hyT hxy
    rw [hxv, hyv] at hlt
    exact treeRationalLinearOrder.irrefl (function_value_mem he.1 hn) hlt
  · rw [ran_graph_eq_image]
    apply ext
    intro t
    constructor
    · intro ht
      obtain ⟨X, hX, htX⟩ := mem_sUnion.mp ht
      obtain ⟨n, _, rfl⟩ := mem_image.mp hX
      exact (mem_sep.mp htX).1
    · intro ht
      have hq : value f t ∈ˢ ran e := he.2.2.symm ▸ function_value_mem hf.1 ht
      obtain ⟨n, hn, hnq⟩ := (sequence_enumerates_range
        ⟨ordinal_omega, he.1.1, he.1.2.1⟩).mp hq
      exact mem_sUnion.mpr ⟨F n, mem_image.mpr ⟨n, hn, rfl⟩,
        mem_sep.mpr ⟨ht, hnq.symm⟩⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.9, stronger partial-order form.
**Statement:** A strict partial order has a rational specialization exactly when it is a countable union of antichains.
**Proof:** Combine the actual fibre cover with the explicit dyadic specialization.
**Formalization:** The equivalence does not require an Aronszajn hypothesis or set-theoretic Choice. -/
theorem rationalSpecialization_iff_antichainCover {r : V → V → Prop} {T : V}
    (hr : IsStrictOrderOn r T) :
    HasRationalSpecialization r T ↔ HasCountableAntichainCover r T :=
  ⟨antichainCover_of_rationalSpecialization, rationalSpecialization_of_antichainCover hr⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.9, p.122.
**Statement:** An Aronszajn tree is special if and only if it is the union of countably many antichains.
**Proof:** Apply the stronger partial-order equivalence to the tree's inherited strict order.
**Formalization:** Both existential sides quantify over actual internal graphs; the Aronszajn premise is retained exactly. -/
theorem exercise_9_9 {r : V → V → Prop} {T : V} (hT : IsAronszajnTreeOn r T) :
    IsSpecialAronszajnTreeOn r T ↔ HasCountableAntichainCover r T := by
  exact ⟨fun h => antichainCover_of_rationalSpecialization h.2,
    fun h => ⟨hT, rationalSpecialization_of_antichainCover hT.toIsStrictOrderOn h⟩⟩

end Jech.Chapter09
