import Jech.Chapter09.SpecialTrees
import Jech.Chapter04.DyadicRadii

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
positive term $2^{-(c(t)+1)}$. Any terms in the old sum with larger
indices have total strictly smaller than this term: they form only
a finite part of the geometric tail. Consequently $\pi(s)<\pi(t)$.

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

private noncomputable def finiteDyadic (P : Nat → Prop) (n : Nat) : Rat := by
  classical
  exact Nat.rec 0 (fun i s => s + if P i then dyadicRational i else 0) n

private theorem finiteDyadic_zero (P : Nat → Prop) : finiteDyadic P 0 = 0 := rfl

private theorem finiteDyadic_succ (P : Nat → Prop) (n : Nat) [Decidable (P n)] :
    finiteDyadic P (n + 1) = finiteDyadic P n +
      (if P n then dyadicRational n else 0) := by
  classical
  by_cases h : P n <;> simp [finiteDyadic, h]

private theorem finiteDyadic_predicate_mono (P Q : Nat → Prop) (n : Nat)
    (h : ∀ i, i < n → P i → Q i) : finiteDyadic P n ≤ finiteDyadic Q n := by
  classical
  induction n with
  | zero => simp only [finiteDyadic_zero, Rat.le_refl]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hp := dyadicRational_pos n
    rw [finiteDyadic_succ, finiteDyadic_succ]
    by_cases hP : P n
    · rw [ite_eq_left hP, ite_eq_left (h n (by omega) hP)]
      exact Rat.add_le_add_right.mpr hh
    · rw [ite_eq_right hP]
      split <;> grind

private theorem finiteDyadic_length_mono (P : Nat → Prop) {m n : Nat}
    (h : m ≤ n) : finiteDyadic P m ≤ finiteDyadic P n := by
  classical
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact Rat.le_refl
  | succ n ih =>
    by_cases hm : m ≤ n
    · have hh := ih hm
      have hp := dyadicRational_pos n
      rw [finiteDyadic_succ]
      split <;> grind
    · have he : m = n + 1 := by omega
      exact he ▸ Rat.le_refl

private theorem finiteDyadic_tail_bound (P : Nat → Prop) {m n : Nat}
    (h : m ≤ n) : finiteDyadic P n ≤ finiteDyadic P m +
      (dyadicRational m + dyadicRational m) -
      (dyadicRational n + dyadicRational n) := by
  classical
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    grind
  | succ n ih =>
    by_cases hm : m ≤ n
    · have hh := ih hm
      have hp := dyadicRational_pos n
      have hd := dyadicRational_double n
      rw [finiteDyadic_succ]
      split <;> grind
    · have he : m = n + 1 := by omega
      subst m
      grind

private theorem finiteDyadic_tail_strict (P : Nat → Prop) (m n : Nat) :
    finiteDyadic P n < finiteDyadic P m +
      (dyadicRational m + dyadicRational m) := by
  by_cases h : m ≤ n
  · have hh := finiteDyadic_tail_bound P h
    have hp := dyadicRational_pos n
    grind
  · have hh := finiteDyadic_length_mono P (m := n) (n := m) (by omega)
    have hp := dyadicRational_pos m
    grind

private theorem finiteDyadic_strict (P Q : Nat → Prop) (m n : Nat)
    (hmono : ∀ i, i < m → P i → Q i) (hP : ¬ P m) (hQ : Q m) :
    finiteDyadic P n < finiteDyadic Q (m + 1) := by
  classical
  have htail := finiteDyadic_tail_strict P (m + 1) n
  have hprefix := finiteDyadic_predicate_mono P Q m hmono
  have hd := dyadicRational_double m
  rw [finiteDyadic_succ] at htail
  rw [finiteDyadic_succ]
  rw [ite_eq_right hP] at htail
  rw [ite_eq_left hQ]
  grind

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
  ∃ f : V, OrderPreserving r RationalLT T rationalSet f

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

private def historyHasLabel (r : V → V → Prop) (T A t : V) (n : Nat) : Prop :=
  ∃ s, s ∈ˢ T ∧ (s = t ∨ r s t) ∧ antichainCoverLabel A s = vnat n

/-- **Source:** Jech, Chapter 9, Exercise 9.9, explicit form of the finite-range construction.
**Definition:** Sum the dyadic weights of the labels in a node's closed history, stopping at its own label.
**Rationale:** A new label dominates every finite collection of later dyadic weights.
**Formalization:** The finite rational value is encoded in the actual rational carrier. -/
noncomputable def rationalSpecializingValue (r : V → V → Prop) (T A t : V) : V :=
  rationalCode (finiteDyadic (historyHasLabel r T A t)
    (naturalValue (antichainCoverLabel A t) + 1))

/-- **Source:** Jech, Chapter 9, Exercise 9.9, the rational specialization graph.
**Statement:** The explicit dyadic graph is strictly order-preserving from the covered partial order to the rationals.
**Proof:** Histories increase along the relation; the later node's label is absent from the earlier history, and its positive dyadic weight exceeds any lost finite tail.
**Formalization:** This constructs the actual graph and proves both its function type and every strict comparison. -/
theorem rationalSpecializingValue_orderPreserving {r : V → V → Prop} {T A : V}
    (hr : IsStrictOrderOn r T) (hA : IsCountableAntichainCover r T A) :
    OrderPreserving r RationalLT T rationalSet
      (graph T (rationalSpecializingValue r T A)) := by
  refine ⟨graph_isFunctionFrom (fun _ _ => rationalCode_mem _), ?_⟩
  intro x hx y hy hxy
  rw [value_graph_on T (rationalSpecializingValue r T A) hx,
    value_graph_on T (rationalSpecializingValue r T A) hy]
  apply (rationalCode_lt_iff _ _).mpr
  apply finiteDyadic_strict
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
    exact antichainCoverLabel_ne_of_lt hr hA hs hy hsy
      (hlabel.trans (vnat_naturalValue (antichainCoverLabel_spec hA hy).1))
  · exact ⟨y, hy, Or.inl rfl,
      (vnat_naturalValue (antichainCoverLabel_spec hA hy).1).symm⟩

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
  obtain ⟨e, he⟩ := (rational_countable : CountableSet (rationalSet : V)).symm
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
    exact rational_linearOrder.irrefl (function_value_mem he.1 hn) hlt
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
