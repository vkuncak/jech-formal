import Jech.Chapter08.KuekerOperation
import Jech.Chapter08.SmallSubsetBasis

/-!
# Theorem 8.28: a basis given by one operation

An **operation on $A$** assigns one point of $A$ to every finite
subset of $A$. A countably infinite subset $x$ is closed under
the operation when every output on a finite subset of $x$ again
belongs to $x$. Write $C_F$ for the family of these closed
countable subsets.

## Theorem 8.28 (Kueker)

Every club $C$ of countably infinite subsets of an infinite set
$A$ contains $C_F$ for some operation $F$ on $A$. In the
standing generalized-club setting $|A|\ge\aleph_1$, the
family $C_F$ is itself a countable-subset club.

This improves the earlier basis theorem at $\omega_1$:
countably many outputs attached to a finite support can be
combined into a single output attached to a suitably enlarged
finite support. The previously proved arity schedule supplies
the otherwise implicit requirement that every requested prefix
fit into its assigned input length.

<details class="proof" markdown="1">
<summary>Proof of the basis theorem</summary>

First choose club members $f(e)$ extending each finite support
$e$, monotonically in $e$. Any countable set closed under all
these assigned subsets is the directed union of the $f(e)$
inside it, so belongs to the club. Uniformly enumerate the
countable values of $f$.

Rename the ambient set by its cardinal representative. On that
ordinal carrier, combine the enumerated outputs using the
checked arity schedule and reserve singletons for the successor
rule. The padding argument proves that closure under this one
operation implies closure under $f$. Finally conjugate the
operation by the actual ambient bijection. Pulling a closed
subset back through that bijection preserves its countability
and its closure, and transporting it forward recovers the
original subset exactly.

If the ambient set is countably infinite, unboundedness forces
the whole ambient set to belong to the club. The same encoding,
applied to the constant assignment of all of omega and then
transported to the ambient set, makes every countable closed
point equal to that entire set. The existence of a
countable-subset club already forces the ambient set to be
infinite; this implication is proved explicitly below.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, the family C_F in Theorem 8.28, p.102.
**Definition:** Take the countably infinite subsets closed under every operation output on their finite subsets.
**Rationale:** The source uses exactly countable points, so finite closed points are omitted.
**Formalization:** Separation in the exact countable-subset carrier defines the actual basis family. -/
noncomputable def countableOperationClosurePoints (A F : V) : V :=
  sep (countableSubsets A) (fun x => ∀ e, e ∈ˢ finiteSubsets x → value F e ∈ˢ x)

/-- **Source:** Jech, Chapter 8, exact operation-closure membership in Theorem 8.28, p.102.
**Statement:** A point belongs to C_F precisely when it is countably infinite in A and contains every finite-support output.
**Proof:** Expand Separation.
**Formalization:** Leaves the operation's function property as a separate hypothesis where needed. -/
theorem mem_countableOperationClosurePoints {A F x : V} :
    x ∈ˢ countableOperationClosurePoints A F ↔ x ∈ˢ countableSubsets A ∧
      ∀ e, e ∈ˢ finiteSubsets x → value F e ∈ˢ x := mem_sep

/-- **Source:** Jech, Chapter 8, operation closure as a genuine club basis, pp.102–103.
**Statement:** For an actual operation on a sufficiently large A, its countable closure points form a countable-subset club.
**Proof:** Replace each output by its singleton, apply the small-valued closure-point theorem, and intersect with the club of countably infinite points.
**Formalization:** Verifies nonvacuity, unboundedness and the exact countable carrier of the basis family. -/
theorem countableOperationClosurePoints_isClub (hAC : AxiomOfChoice V) {A F : V}
    (hlarge : CardinalLE (cardinalSuccessor (omega : V)) A)
    (hF : IsFunctionFrom F (finiteSubsets A) A) :
    IsCountableSubsetClub hAC A (countableOperationClosurePoints A F) := by
  have hk := cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl (omega : V))
  have hu := cardinalSuccessor_gt (V := V) ordinal_omega
  let f := graph (finiteSubsets A) (fun e => sing (value F e))
  have hf : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A (cardinalSuccessor omega)) :=
    graph_isFunctionFrom (fun e he => singleton_mem_smallCardinalSubsets hAC hk (function_value_mem hF he))
  have heq : countableOperationClosurePoints A F =
      Jech.Chapter01.inter (smallSubsetClosurePoints hAC (cardinalSuccessor omega) A f) (countableSubsets A) := by
    apply ext
    intro x
    rw [mem_countableOperationClosurePoints, mem_inter, mem_smallSubsetClosurePoints]
    have hs : x ∈ˢ countableSubsets A → ∀ e, e ∈ˢ finiteSubsets x → e ∈ˢ finiteSubsets A := by
      intro hx e he
      have he' := mem_finiteSubsets.mp he
      exact mem_finiteSubsets.mpr ⟨Subset.trans he'.1 (mem_countableSubsets.mp hx).1, he'.2⟩
    constructor
    · rintro ⟨hx, hc⟩
      refine ⟨⟨countableSubset_mem_small hAC hx, ?_⟩, hx⟩
      intro e he z hz
      rw [show value f e = sing (value F e) from value_graph_on _ _ (hs hx e he)] at hz
      exact (mem_sing.mp hz) ▸ hc e he
    · rintro ⟨⟨_, hc⟩, hx⟩
      refine ⟨hx, fun e he => ?_⟩
      apply hc e he
      rw [show value f e = sing (value F e) from value_graph_on _ _ (hs hx e he)]
      exact mem_sing.mpr rfl
  refine ⟨?_, sep_subset⟩
  rw [heq]
  exact (smallSubsetClosurePoints_isClub hAC hk hu hlarge hf).inter
    (countableSubsets_isClub hAC hlarge) hk hu hlarge

/-- **Source:** Jech, Chapter 8, the monotone countable-valued refinement in Theorem 8.28, p.103.
**Statement:** Every countable-subset club over a sufficiently large carrier has a countable-valued finite-support refinement whose closed countable points lie in the club.
**Proof:** Apply the monotone club extension construction; the extension values on finite subsets of a closed point form a small directed family with union exactly that point.
**Formalization:** Retains the countably infinite codomain needed for simultaneous enumeration in the next step. -/
theorem countableSubset_club_refinement (hAC : AxiomOfChoice V) {A C : V}
    (hlarge : CardinalLE (cardinalSuccessor (omega : V)) A) (hC : IsCountableSubsetClub hAC A C) :
    ∃ f, IsFunctionFrom f (finiteSubsets A) (countableSubsets A) ∧
      ∀ x, x ∈ˢ countableSubsets A → (∀ e, e ∈ˢ finiteSubsets x → value f e ⊆ˢ x) → x ∈ˢ C := by
  have hk := cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl (omega : V))
  have hu := cardinalSuccessor_gt (V := V) ordinal_omega
  obtain ⟨f, hf, hext, hmono⟩ := finiteSubset_monotone_club_refinement hAC hk hlarge
    hC.toIsClubOnSmallSubsets (smallCardinalSubsets_kappaComplete hAC hk hlarge).empty_mem
  refine ⟨f, ⟨hf.1, hf.2.1, Subset.trans hf.2.2 hC.countable⟩, ?_⟩
  intro x hx hclosed
  have hxA := (mem_countableSubsets.mp hx).1
  have hsupport : ∀ e, e ∈ˢ finiteSubsets x → e ∈ˢ finiteSubsets A := by
    intro e he
    have he' := mem_finiteSubsets.mp he
    exact mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hxA, he'.2⟩
  let D := image (value f) (finiteSubsets x)
  have hD : D ⊆ˢ C := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf (hsupport e he)
  have hne : ∃ y, y ∈ˢ D :=
    ⟨value f empty, mem_image.mpr ⟨empty, mem_finiteSubsets.mpr ⟨empty_subset _, empty_finiteSet⟩, rfl⟩⟩
  have hdir : IsDirectedByInclusion D := by
    intro y hy z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    have he' := mem_finiteSubsets.mp he
    have hd' := mem_finiteSubsets.mp hd
    have hed : binUnion e d ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
      ⟨fun w hw => (mem_binUnion.mp hw).elim (he'.1 w) (hd'.1 w), finiteSet_binUnion he'.2 hd'.2⟩
    exact ⟨value f (binUnion e d), mem_image.mpr ⟨_, hed, rfl⟩,
      hmono _ (hsupport _ hed) e (hsupport e he) (subset_binUnion_left _ _),
      hmono _ (hsupport _ hed) d (hsupport d hd) (subset_binUnion_right _ _)⟩
  have hunion : sUnion D = x := by
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion.mp hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      exact hclosed e he z hzy
    · intro hz
      have he : sing z ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
        ⟨fun w hw => (mem_sing.mp hw) ▸ hz, finiteSet_singleton z⟩
      exact mem_sUnion.mpr ⟨value f (sing z), mem_image.mpr ⟨_, he, rfl⟩,
        hext _ (hsupport _ he) z (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))⟩
  rw [← hunion]
  exact lemma_8_25 hAC hk hu hC.toIsClosedOnSmallSubsets hD hne hdir
    (smallSubsets_image_small hAC (smallSubsets_finiteSubsets_small hAC hk (countableSubset_mem_small hAC hx)) _)

/-- **Source:** Jech, Chapter 8, Theorem 8.28 under the standing large-carrier hypothesis, pp.102–103.
**Statement:** Every countable-subset club over a carrier of size at least aleph one contains the countable closure points of an actual single operation.
**Proof:** Transport to the cardinal carrier, enumerate a monotone countable-valued club refinement, encode all outputs in the single operation, and conjugate the graph back to the original carrier.
**Formalization:** Supplies an actual operation graph with exact domain and codomain, and proves containment for every countably infinite closed subset.
**Axiom note:** Cardinal renaming and the uniform enumeration selection use the explicit AC hypothesis. -/
theorem kueker_basis_large (hAC : AxiomOfChoice V) {A C : V}
    (hlarge : CardinalLE (cardinalSuccessor (omega : V)) A) (hC : IsCountableSubsetClub hAC A C) :
    ∃ F, IsFunctionFrom F (finiteSubsets A) A ∧ countableOperationClosurePoints A F ⊆ˢ C := by
  let l := cardinality hAC A
  have hl : IsCardinal l := cardinality_isCardinal hAC A
  obtain ⟨j, hj⟩ := (cardinality_equinumerous hAC A).symm
  have hlargeL : CardinalLE (cardinalSuccessor (omega : V)) l :=
    hlarge.trans (show EquinumerousSets l A from ⟨j, hj⟩).symm.cardinalLE
  have hω : (omega : V) ⊆ˢ l := Subset.trans
    ((cardinalSuccessor_isCardinal (omega : V)).ordinal.subset_of_mem (cardinalSuccessor_gt ordinal_omega))
    ((cardinalLE_iff_subset_of_cardinals (cardinalSuccessor_isCardinal omega) hl).mp hlargeL)
  let D := smallSubsetFamilyImage (Jech.Chapter01.inverse j) C
  have hD : IsCountableSubsetClub hAC l D := hC.transport hlarge (inverse_isBijectionFrom hj)
  obtain ⟨f, hf, hbasis⟩ := countableSubset_club_refinement hAC hlargeL hD
  obtain ⟨E, hE, henum⟩ := countableValue_enumerations hAC hf
  have hG := kuekerOperation_isFunctionFrom hAC hl hω hE
  refine ⟨transportFiniteOperation j A (kuekerOperation hAC l E),
    transportFiniteOperation_isFunctionFrom hj hG, ?_⟩
  intro y hy
  have hy' := mem_countableOperationClosurePoints.mp hy
  have hyA := (mem_countableSubsets.mp hy'.1).1
  let x := image (value (Jech.Chapter01.inverse j)) y
  have hxA : x ⊆ˢ l := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact function_value_mem (inverse_isBijectionFrom hj).1 (hyA b hb)
  have hxcount : CountableSet x :=
    (image_equinumerous_of_injection ⟨(inverse_isBijectionFrom hj).1,
      (inverse_isBijectionFrom hj).2.1⟩ hyA).symm.trans (mem_countableSubsets.mp hy'.1).2
  have hx : x ∈ˢ countableSubsets l := mem_countableSubsets.mpr ⟨hxA, hxcount⟩
  have hne : ∃ a, a ∈ˢ x := by
    obtain ⟨g, hg⟩ := hxcount.symm
    exact ⟨value g empty, function_value_mem hg.1 empty_mem_omega⟩
  have hxD : x ∈ˢ D := hbasis x hx (kuekerOperation_closed_implies hAC hl.ordinal hxA hne henum
    (transportFiniteOperation_closed_preimage hj hG hyA hy'.2))
  obtain ⟨z, hz, heq⟩ := mem_smallSubsetFamilyImage.mp hxD
  have hzA := (mem_countableSubsets.mp (hC.countable z hz)).1
  have hyz : y = z := by
    have h := congrArg (image (value j)) heq
    rw [subsetImage_image_inverse hj hzA] at h
    change image (value j) (image (value (Jech.Chapter01.inverse j)) y) = z at h
    rwa [subsetImage_image_inverse hj hyA] at h
  exact hyz.symm ▸ hz

/-- **Source:** Jech, Chapter 8, the countable ambient boundary of Theorem 8.28, pp.102–103.
**Statement:** The one-operation basis conclusion also holds when the whole ambient set is countably infinite.
**Proof:** A countable-subset club contains the entire ambient set. Encode the constant countable-valued assignment on omega and transport it through a counting bijection; every nonempty closed subset is then the entire carrier.
**Formalization:** Checks the boundary not covered by the standing size-at-least-aleph-one hypothesis of generalized club lemmas. -/
theorem kueker_basis_countable (hAC : AxiomOfChoice V) {A C : V}
    (hA : CountableSet A) (hC : IsCountableSubsetClub hAC A C) :
    ∃ F, IsFunctionFrom F (finiteSubsets A) A ∧ countableOperationClosurePoints A F ⊆ˢ C := by
  have hACmem : A ∈ˢ C := by
    obtain ⟨B, hB, hAB⟩ := hC.unbounded A
      (countableSubset_mem_small hAC (mem_countableSubsets.mpr ⟨Subset.refl A, hA⟩))
    exact (Subset.antisymm hAB (mem_countableSubsets.mp (hC.countable B hB)).1).symm ▸ hB
  obtain ⟨j, hj⟩ := hA.symm
  let f := graph (finiteSubsets (omega : V)) (fun _ => (omega : V))
  have hf : IsFunctionFrom f (finiteSubsets (omega : V)) (countableSubsets omega) :=
    graph_isFunctionFrom (fun _ _ => mem_countableSubsets.mpr ⟨Subset.refl _, EquinumerousSets.refl _⟩)
  obtain ⟨E, hE, henum⟩ := countableValue_enumerations hAC hf
  have hG := kuekerOperation_isFunctionFrom hAC omega_isCardinal (Subset.refl (omega : V)) hE
  refine ⟨transportFiniteOperation j A (kuekerOperation hAC omega E),
    transportFiniteOperation_isFunctionFrom hj hG, ?_⟩
  intro y hy
  have hy' := mem_countableOperationClosurePoints.mp hy
  have hyA := (mem_countableSubsets.mp hy'.1).1
  let x := image (value (Jech.Chapter01.inverse j)) y
  have hxω : x ⊆ˢ (omega : V) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact function_value_mem (inverse_isBijectionFrom hj).1 (hyA b hb)
  have hxcount : CountableSet x :=
    (image_equinumerous_of_injection ⟨(inverse_isBijectionFrom hj).1,
      (inverse_isBijectionFrom hj).2.1⟩ hyA).symm.trans (mem_countableSubsets.mp hy'.1).2
  have hne : ∃ a, a ∈ˢ x := by
    obtain ⟨g, hg⟩ := hxcount.symm
    exact ⟨value g empty, function_value_mem hg.1 empty_mem_omega⟩
  have hclosed := kuekerOperation_closed_implies hAC ordinal_omega hxω hne henum
    (transportFiniteOperation_closed_preimage hj hG hyA hy'.2)
  have hωx : (omega : V) ⊆ˢ x := by
    have h := hclosed empty (mem_finiteSubsets.mpr ⟨empty_subset _, empty_finiteSet⟩)
    rwa [show value f empty = omega from value_graph_on _ _
      (mem_finiteSubsets.mpr ⟨empty_subset _, empty_finiteSet⟩)] at h
  have hyEq : y = A := by
    apply Subset.antisymm hyA
    intro z hz
    obtain ⟨a, ha, haz⟩ := surjection_value_surjective ⟨hj.1, hj.2.2⟩ hz
    have hz' : z ∈ˢ image (value j) x := mem_image.mpr ⟨a, hωx a ha, haz.symm⟩
    change z ∈ˢ image (value j) (image (value (Jech.Chapter01.inverse j)) y) at hz'
    rwa [subsetImage_image_inverse hj hyA] at hz'
  exact hyEq.symm ▸ hACmem

/-- **Source:** Jech, Chapter 8, the infinite ambient reduction in Theorem 8.28, p.103.
**Statement:** The ambient set of a countable-subset club is necessarily infinite.
**Proof:** Extend the empty small seed to a club member; that countably infinite member is a subset of the ambient set.
**Formalization:** Discharges the infinite-carrier reduction from the club hypotheses themselves. -/
theorem IsCountableSubsetClub.ambient_infinite {hAC : AxiomOfChoice V} {A C : V}
    (hC : IsCountableSubsetClub hAC A C) : InfiniteSet A := by
  have h0 : (empty : V) ∈ˢ smallCardinalSubsets hAC A (cardinalSuccessor omega) := by
    apply (mem_smallCardinalSubsets hAC).mpr
    refine ⟨empty_subset _, ?_⟩
    rw [cardinality_empty]
    exact ((cardinalSuccessor_isCardinal (omega : V)).ordinal.subset_of_mem
      (cardinalSuccessor_gt ordinal_omega)) empty empty_mem_omega
  obtain ⟨x, hx, _⟩ := hC.unbounded empty h0
  have hx' := mem_countableSubsets.mp (hC.countable x hx)
  intro hfinite
  exact hx'.2.infinite (finiteSet_subset hfinite hx'.1)

/-- **Source:** Jech, Chapter 8, Theorem 8.28 (Kueker), pp.102–103.
**Statement:** Every countable-subset club over an infinite ambient set contains the countable closure points of one actual operation.
**Proof:** The countable-carrier case is handled directly; otherwise the cardinal representative is strictly above omega, so the large-carrier construction applies.
**Formalization:** The conclusion gives the exact internal function graph and the exact C_F containment of the source, including the countable boundary.
**Axiom note:** All set selection is accounted for by the explicit Axiom of Choice hypothesis. -/
theorem theorem_8_28 (hAC : AxiomOfChoice V) {A C : V}
    (hC : IsCountableSubsetClub hAC A C) :
    ∃ F, IsFunctionFrom F (finiteSubsets A) A ∧ countableOperationClosurePoints A F ⊆ˢ C := by
  classical
  by_cases hc : CountableSet A
  · exact kueker_basis_countable hAC hc hC
  have hk := cardinality_isCardinal hAC A
  have hω : (omega : V) ∈ˢ cardinality hAC A := by
    rcases (ordinal_omega.subset_iff hk.ordinal).mp
      (omega_subset_cardinality hAC hC.ambient_infinite) with he | hlt
    · have hcount := cardinality_equinumerous hAC A
      rw [← he] at hcount
      exact (hc hcount).elim
    · exact hlt
  have hlarge : CardinalLE (cardinalSuccessor (omega : V)) A :=
    (cardinalLE_of_subset (cardinalSuccessor_minimal hk hω)).trans
      (cardinality_equinumerous hAC A).symm.cardinalLE
  exact kueker_basis_large hAC hlarge hC

end Jech.Chapter08
