import Jech.Chapter08.SmallSubsetSizeExamples
import Jech.Chapter08.SmallSubsetTransport

/-!
# Clubs of countably infinite subsets

## The exact countable carrier

For the one-operation basis theorem the source uses
$[A]^\omega$, the family of countably infinite subsets of $A$.
This differs from $P_{\omega_1}(A)$, which also includes finite
points. Under the standing hypothesis $|A|\ge\aleph_1$,
the countably infinite points form a club in the larger space.

A family $C\subseteq[A]^\omega$ is club in the countable
convention precisely when it is closed under unions of increasing
omega-chains and every countably infinite subset of $A$ is
included in a member of $C$. Equivalently, it is a generalized
club in $P_{\omega_1}(A)$ consisting entirely of countably
infinite points. The equivalence below verifies this change of
carrier explicitly.

<details class="proof" markdown="1">
<summary>Comparing the two conventions</summary>

To extend a finite or countable seed using the countable convention,
first adjoin one fixed countably infinite subset of $A$. The
result is countably infinite, so the stated unboundedness applies.

For generalized chain closure, the range of a nonempty chain of
length below $\omega_1$ is at most countable and directed by
inclusion. The previously constructed cofinal omega-chain in a
nonempty countable directed family has exactly the same union.
Thus omega-chain closure already supplies every nonempty short
chain required in the generalized convention. The reverse
implication is immediate, since $\omega<\omega_1$.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, the carrier [A]^omega before Theorem 8.28, p.102.
**Definition:** The countable-subset carrier consists of subsets equinumerous with omega.
**Rationale:** The theorem uses countably infinite points, not all at-most-countable points.
**Formalization:** Separation in the power set uses the established internal-bijection countability predicate. -/
noncomputable def countableSubsets (A : V) : V := sep (power A) CountableSet

/-- **Source:** Jech, Chapter 8, exact countable-subset membership, p.102.
**Statement:** Membership means inclusion in A and an internal counting bijection with omega.
**Proof:** Expand Separation and power-set membership.
**Formalization:** Excludes all finite sets, including the empty set. -/
theorem mem_countableSubsets {A x : V} : x ∈ˢ countableSubsets A ↔ x ⊆ˢ A ∧ CountableSet x := by
  rw [countableSubsets, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 8, countable carrier and Chapter 5 sized subsets, p.102.
**Statement:** The countably infinite subsets are exactly the subsets of cardinality omega.
**Proof:** A counting bijection determines cardinality, and the canonical cardinality bijection gives the converse.
**Formalization:** Connects the new source notation to the earlier canonical sized-subset carrier. -/
theorem countableSubsets_eq_cardinalSubsets (hAC : AxiomOfChoice V) (A : V) :
    countableSubsets A = cardinalSubsets hAC A omega := by
  apply ext
  intro x
  rw [mem_countableSubsets, mem_cardinalSubsets]
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨hx, (cardinality_congr hAC hc).trans (cardinality_omega hAC)⟩
  · rintro ⟨hx, he⟩
    have hc := cardinality_equinumerous hAC x
    rw [he] at hc
    exact ⟨hx, hc⟩

/-- **Source:** Jech, Chapter 8, embedding countable points into the small-subset space, p.102.
**Statement:** Every countably infinite subset of A belongs to P_omega-one(A).
**Proof:** Its cardinality is omega, which is below its cardinal successor.
**Formalization:** The point itself is unchanged. -/
theorem countableSubset_mem_small (hAC : AxiomOfChoice V) {A x : V}
    (hx : x ∈ˢ countableSubsets A) : x ∈ˢ smallCardinalSubsets hAC A (cardinalSuccessor omega) := by
  have hx' := mem_countableSubsets.mp hx
  refine (mem_smallCardinalSubsets hAC).mpr ⟨hx'.1, ?_⟩
  rw [cardinality_congr hAC hx'.2, cardinality_omega]
  exact cardinalSuccessor_gt ordinal_omega

/-- **Source:** Jech, Chapter 8, finite boundary of the small-subset carrier, p.102.
**Statement:** Every point of P_omega-one(A) is at most countable.
**Proof:** The successor-cardinal bound gives an injection into omega.
**Formalization:** Includes the finite and empty points missing from [A]^omega. -/
theorem smallSubset_atMostCountable (hAC : AxiomOfChoice V) {A x : V}
    (hx : x ∈ˢ smallCardinalSubsets hAC A (cardinalSuccessor omega)) : AtMostCountable x := by
  apply atMostCountable_iff_cardinalLE_omega.mpr
  apply cardinalLE_of_lt_successor hAC
  apply (cardinality_lt_iff hAC).mp
  rw [cardinality_of_cardinal hAC (cardinalSuccessor_isCardinal omega)]
  exact ((mem_smallCardinalSubsets hAC).mp hx).2

/-- **Source:** Jech, Chapter 8, the countably infinite point club, p.102.
**Statement:** The countably infinite subsets of a sufficiently large A form a club in P_omega-one(A).
**Proof:** Identify them with the small points of size at least omega and apply the lower-size club theorem.
**Formalization:** Both inequalities are proved by actual injections and Cantor–Bernstein. -/
theorem countableSubsets_isClub (hAC : AxiomOfChoice V) {A : V}
    (hlarge : CardinalLE (cardinalSuccessor (omega : V)) A) :
    IsClubOnSmallSubsets hAC (cardinalSuccessor omega) A (countableSubsets A) := by
  have he : largeSmallSubsets hAC (cardinalSuccessor omega) A omega = countableSubsets A := by
    apply ext
    intro x
    constructor
    · intro hx
      have hx' := (mem_largeSmallSubsets hAC).mp hx
      exact mem_countableSubsets.mpr ⟨((mem_smallCardinalSubsets hAC).mp hx'.1).1,
        cantor_bernstein (smallSubset_atMostCountable hAC hx'.1).cardinalLE hx'.2⟩
    · intro hx
      exact (mem_largeSmallSubsets hAC).mpr ⟨countableSubset_mem_small hAC hx,
        (mem_countableSubsets.mp hx).2.symm.cardinalLE⟩
  rw [← he]
  exact largeSmallSubsets_isClub hAC
    (cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl _)) hlarge omega_isCardinal
    (cardinalSuccessor_gt ordinal_omega)

/-- **Source:** Jech, Chapter 8, club convention on [A]^omega in Theorem 8.28, pp.102–103.
**Definition:** A countable-subset club is a generalized club at omega one all of whose points are countably infinite.
**Rationale:** The following equivalence verifies the exact omega-chain and countable-seed convention of the source.
**Formalization:** Extends the proved generalized club structure on the same universe and adds the exact-countability carrier condition. -/
structure IsCountableSubsetClub (hAC : AxiomOfChoice V) (A C : V) : Prop
    extends IsClubOnSmallSubsets hAC (cardinalSuccessor omega) A C where
  countable : C ⊆ˢ countableSubsets A

/-- **Source:** Jech, Chapter 8, equivalence of the countable club conventions, pp.102–103.
**Statement:** A countable-subset family is club exactly when it is closed under increasing omega-chain unions and unbounded over countably infinite seeds.
**Proof:** Adjoin a fixed countable point to handle finite seeds; replace each short ordinal chain's at-most-countable directed range by a cofinal omega-chain to recover generalized closedness.
**Formalization:** Proves both directions, rather than treating exact countability and at-most-countability as interchangeable. -/
theorem countableSubsetClub_iff_omegaChain (hAC : AxiomOfChoice V) {A C : V}
    (hlarge : CardinalLE (cardinalSuccessor (omega : V)) A) :
    IsCountableSubsetClub hAC A C ↔ C ⊆ˢ countableSubsets A ∧
      (∀ f, IsFunctionFrom f omega C → IsInclusionIncreasing f omega → sequenceSup f ∈ˢ C) ∧
      (∀ x, x ∈ˢ countableSubsets A → ∃ y, y ∈ˢ C ∧ x ⊆ˢ y) := by
  have hk := cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl (omega : V))
  have hw := cardinalSuccessor_gt (V := V) ordinal_omega
  constructor
  · intro h
    exact ⟨h.countable,
      fun _ hf hm => h.chain_union ordinal_omega (ne_empty_of_mem empty_mem_omega) hw hf hm,
      fun x hx => h.unbounded x (countableSubset_mem_small hAC hx)⟩
  · rintro ⟨hC, hchains, hunbounded⟩
    have hCP : C ⊆ˢ smallCardinalSubsets hAC A (cardinalSuccessor omega) :=
      fun x hx => countableSubset_mem_small hAC (hC x hx)
    refine ⟨⟨⟨hCP, ?_⟩, ?_⟩, hC⟩
    · intro a f ha han hak hf hm
      have hne : ∃ x, x ∈ˢ ran f := by
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr han
        exact ⟨value f i, value_mem_ran hf.1 (hf.2.1.symm ▸ hi)⟩
      have hdir : IsDirectedByInclusion (ran f) := by
        intro x hx y hy
        obtain ⟨i, hi, hix⟩ := (sequence_enumerates_range ⟨ha, hf.1, hf.2.1⟩).mp hx
        obtain ⟨j, hj, hjy⟩ := (sequence_enumerates_range ⟨ha, hf.1, hf.2.1⟩).mp hy
        rcases (ha.mem hi).subset_total (ha.mem hj) with hij | hji
        · refine ⟨value f j, value_mem_ran hf.1 (hf.2.1.symm ▸ hj), ?_, ?_⟩
          · exact hix ▸ hm.mono_le ha hi hj hij
          · exact hjy ▸ Subset.refl _
        · refine ⟨value f i, value_mem_ran hf.1 (hf.2.1.symm ▸ hi), ?_, ?_⟩
          · exact hix ▸ Subset.refl _
          · exact hjy ▸ hm.mono_le ha hj hi hji
      have hcount : CardinalLE (ran f) (omega : V) := cardinalLE_of_lt_successor hAC
        (smallSubsets_chain_range_small hk.1 ha hak hf)
      obtain ⟨g, hg, hgm, hsup⟩ := directed_countable_cofinal_chain hAC hdir hne hcount
      have hgC : IsFunctionFrom g omega C := ⟨hg.1, hg.2.1, Subset.trans hg.2.2 hf.2.2⟩
      have hc := hchains g hgC hgm
      rw [hsup] at hc
      exact hc
    · intro x hx
      obtain ⟨b, hb, _⟩ := (countableSubsets_isClub hAC hlarge).unbounded empty
        (smallCardinalSubsets_kappaComplete hAC hk hlarge).empty_mem
      have hb' := mem_countableSubsets.mp hb
      have hx' := (mem_smallCardinalSubsets hAC).mp hx
      have hUcount : CountableSet (binUnion x b) := cantor_bernstein
        (atMostCountable_binUnion (smallSubset_atMostCountable hAC hx) (Or.inr hb'.2)).cardinalLE
        (hb'.2.symm.cardinalLE.trans (cardinalLE_of_subset (subset_binUnion_right _ _)))
      have hU : binUnion x b ∈ˢ countableSubsets A := mem_countableSubsets.mpr
        ⟨fun z hz => (mem_binUnion.mp hz).elim (hx'.1 z) (hb'.1 z), hUcount⟩
      obtain ⟨y, hy, hUy⟩ := hunbounded _ hU
      exact ⟨y, hy, Subset.trans (subset_binUnion_left _ _) hUy⟩

/-- **Source:** Jech, Chapter 8, cardinal-carrier reduction in Theorem 8.28, p.103.
**Statement:** An ambient bijection transports an exact-countable club to an exact-countable club.
**Proof:** Generalized club transport handles closedness and unboundedness; restricted image bijections preserve every member's countably infinite size.
**Formalization:** Makes the source's initial renaming reduction explicit on both the club and countable carriers. -/
theorem IsCountableSubsetClub.transport {hAC : AxiomOfChoice V} {A B C j : V}
    (hC : IsCountableSubsetClub hAC A C) (hlarge : CardinalLE (cardinalSuccessor (omega : V)) A)
    (hj : IsBijectionFrom j A B) : IsCountableSubsetClub hAC B (smallSubsetFamilyImage j C) := by
  refine ⟨hC.toIsClubOnSmallSubsets.transport
    (cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl _)) hlarge hj, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_smallSubsetFamilyImage.mp hy
  have hx' := mem_countableSubsets.mp (hC.countable x hx)
  refine mem_countableSubsets.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact function_value_mem hj.1 (hx'.1 a ha)
  · exact (image_equinumerous_of_injection ⟨hj.1, hj.2.1⟩ hx'.1).symm.trans hx'.2

end Jech.Chapter08
