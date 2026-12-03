import Jech.Chapter07.BooleanAntichainRefinements
import Jech.Chapter07.CountableBooleanAntichains

/-!
# Relative saturation values approach the global bound

## Why the least bound is uncountable

An infinite complete Boolean algebra has an actual countably
infinite antichain, as proved in the preceding construction.
It therefore fails the chain condition at $\omega$. Since
the saturation cardinal is an infinite cardinal satisfying
the chain condition, it must be strictly above $\omega$.
This supplies the first assertion used in Theorem 7.15.

## A singular bound cannot sit above a gap

Suppose temporarily that $\kappa=\operatorname{sat}(B)$
is singular, and let $T$ be any partition of one. Then

$$\sup\{\operatorname{sat}(t):t\in T\}=\kappa.$$

Each relative value is at most $\kappa$, so only the lower
bound needs proof. The source obtains it by splitting a large
regular-sized partition among the members of $T$. We apply
the equivalent trace-counting statement proved above: if a
regular cardinal exceeds $|T|$ and bounds all the relative
saturation values, the entire algebra has that chain condition.

<details class="proof" markdown="1">
<summary>Proof that there is no bounded gap</summary>

Assume the displayed supremum is $\rho<\kappa$. The
partition itself has size less than $\kappa$, by saturation.
Choose an infinite cardinal $\mu<\kappa$ at least as large
as $|T|$ and $\rho$. Its successor $\lambda=\mu^+$ is
regular. It is still below $\kappa$: a singular cardinal
cannot equal the regular successor of an infinite cardinal.

Every relative algebra below $t\in T$ has the
$\lambda$-chain condition, and $|T|<\lambda$. The
regular trace-counting theorem gives the same chain condition
for $B$. Leastness would force $\kappa\le\lambda$,
contradicting $\lambda<\kappa$.

All suprema here are unions of actual sets of cardinal
ordinals. The common bound is the maximum of three explicitly
given cardinals; no class-sized supremum or unstated choice
of a cofinal family is used.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hh
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hh

private theorem cardinal_max {a b : V} (ha : IsCardinal a) (hb : IsCardinal b) :
    IsCardinal (ordinalMax a b) := by
  rcases ordinalMax_eq_either ha.ordinal hb.ordinal with he | he
  · exact he.symm ▸ ha
  · exact he.symm ▸ hb

/-- **Source:** Jech, Chapter 7, singular-cardinal bounds used in Theorem 7.15, p.84.
**Statement:** Every singular cardinal is strictly above omega.
**Proof:** If it equalled omega, its smaller cofinality would contradict the proved cofinality of omega.
**Formalization:** Uses the existing definition of singularity and the exact ordinal comparison. -/
theorem singularCardinal_omega_lt {k : V} (hk : IsSingularCardinal k) : (omega : V) ∈ˢ k := by
  apply ordinal_omega.mem_of_subset_of_ne hk.1.ordinal hk.2.1
  intro he
  have hh := hk.2.2
  rw [← he, cofinality_omega] at hh
  exact ordinal_omega.not_mem_self hh

/-- **Source:** Jech, Chapter 7, the regular-cardinal choice in Theorem 7.15, p.84.
**Statement:** The successor of an infinite cardinal below a singular cardinal is still strictly below it.
**Proof:** Successor minimality gives inclusion; equality would make the singular target regular by successor regularity.
**Formalization:** Provides the precise smaller regular cardinal needed by the partition-trace argument.
**Axiom note:** AC is used through the established regularity of infinite cardinal successors. -/
theorem singularCardinal_successor_lt (hAC : AxiomOfChoice V) {m k : V}
    (hk : IsSingularCardinal k) (hm : IsCardinal m) (hω : omega ⊆ˢ m) (hmk : m ∈ˢ k) :
    cardinalSuccessor m ∈ˢ k := by
  apply (cardinalSuccessor_isCardinal m).ordinal.mem_of_subset_of_ne hk.1.ordinal
    (cardinalSuccessor_minimal hk.1 hmk)
  intro he
  have hr : IsRegularCardinal k := he ▸ cardinalSuccessor_regular hAC hm hω
  have hh := hk.2.2
  rw [hr.2.2] at hh
  exact hk.1.ordinal.not_mem_self hh

/-- **Source:** Jech, Chapter 7, uncountability assertion of Theorem 7.15, p.84.
**Statement:** The saturation cardinal of an infinite complete Boolean algebra is strictly above omega under AC.
**Proof:** The proved countably infinite antichain excludes the chain condition at omega, while saturation is an infinite cardinal satisfying that condition.
**Formalization:** Uses the actual antichain and its actual bijection with omega, rather than assuming that an infinite antichain exists.
**Axiom note:** AC is explicit in the countable-antichain construction. -/
theorem booleanSaturationCardinal_uncountable (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) (hinf : InfiniteSet B) :
    (omega : V) ∈ˢ booleanSaturationCardinal hB := by
  have hs := booleanSaturationCardinal_spec hB
  apply ordinal_omega.mem_of_subset_of_ne hs.1.ordinal hs.2.1
  intro he
  obtain ⟨W, hW, hcount⟩ := infiniteCompleteBooleanAlgebra_countable_antichain hAC hc hinf
  exact hs.2.2.1 W hW (he ▸ (show EquinumerousSets W omega from hcount).symm.cardinalLE)

/-- **Source:** Jech, Chapter 7, supremum of relative saturations in Theorem 7.15, p.84.
**Definition:** The ordinal union of the actual image of the relative-saturation assignment on T.
**Rationale:** Represents the displayed supremum as a set in the original universe.
**Formalization:** Uses Replacement and union, not a supremum over a proper class. -/
noncomputable def booleanPartitionSaturationSup
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (T : V) : V :=
  sUnion (image (booleanRelativeSaturation hB) T)

/-- **Source:** Jech, Chapter 7, cardinalhood of the relative supremum, p.84.
**Statement:** The relative-saturation supremum of any set of elements is a cardinal.
**Proof:** Every totalized relative value is a cardinal, and unions of cardinal families are cardinals.
**Formalization:** Covers the empty family and its zero supremum. -/
theorem booleanPartitionSaturationSup_cardinal (hB : IsBooleanAlgebraOn B zero one join meet neg) (T : V) :
    IsCardinal (booleanPartitionSaturationSup hB T) := by
  apply cardinal_sup
  intro k hk
  obtain ⟨t, _, rfl⟩ := mem_image.mp hk
  exact (booleanRelativeSaturation_cardinal hB t).1

/-- **Source:** Jech, Chapter 7, each relative value below the displayed supremum, p.84.
**Statement:** A member's relative saturation is included in the supremum over the family.
**Proof:** Its value belongs to the image whose union is taken.
**Formalization:** Gives the exact ordinal-inclusion comparison. -/
theorem booleanRelativeSaturation_le_partitionSup {T t : V} (ht : t ∈ˢ T) :
    booleanRelativeSaturation hB t ⊆ˢ booleanPartitionSaturationSup hB T :=
  fun _ hx => mem_sUnion.mpr ⟨booleanRelativeSaturation hB t, mem_image.mpr ⟨t, ht, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 7, upper bound for relative saturations, p.84.
**Statement:** The supremum of the relative saturation values on an antichain is no larger than ambient saturation.
**Proof:** Each antichain member is positive, so its relative saturation is bounded by the ambient one; take the union.
**Formalization:** No partition, completeness, or Choice assumption is needed. -/
theorem booleanPartitionSaturationSup_le {T : V} (hT : IsBooleanAntichain hB T) :
    booleanPartitionSaturationSup hB T ⊆ˢ booleanSaturationCardinal hB := by
  intro x hx
  obtain ⟨k, hk, hxk⟩ := mem_sUnion.mp hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
  exact booleanRelativeSaturation_le (hT.subset t ht) (hT.ne_zero ht) x hxk

/-- **Source:** Jech, Chapter 7, the relative-saturation supremum in Theorem 7.15, p.84.
**Statement:** If ambient saturation is singular, relative saturation values on any partition of one have exactly that supremum.
**Proof:** A smaller supremum and the smaller partition cardinality fit below one smaller regular successor cardinal; trace counting would give an impermissibly small ambient chain condition.
**Formalization:** Proves the source's counting step through the equivalent actual trace cover, with the chosen maximum and successor explicitly constructed.
**Axiom note:** AC is explicit in cardinal normalization, successor regularity, and regular union bounds. -/
theorem singular_partition_saturation_sup (hAC : AxiomOfChoice V) {T : V}
    (hT : IsBooleanPartition hB T one) (hsing : IsSingularCardinal (booleanSaturationCardinal hB)) :
    booleanPartitionSaturationSup hB T = booleanSaturationCardinal hB := by
  classical
  let k := booleanSaturationCardinal hB
  let r := booleanPartitionSaturationSup hB T
  have hk := booleanSaturationCardinal_spec hB
  have hr : IsCardinal r := booleanPartitionSaturationSup_cardinal hB T
  apply Classical.byContradiction
  intro hne
  have hrk : r ∈ˢ k := hr.ordinal.mem_of_subset_of_ne hk.1.ordinal (booleanPartitionSaturationSup_le hT.1) hne
  have hTk := (kappaChainCondition_iff_small_antichains hAC k).mp hk.2.2.1 T hT.1
  have hTsmall : cardinality hAC T ∈ˢ k := by
    have hh := (cardinality_lt_iff hAC).mpr hTk
    rwa [cardinality_of_cardinal hAC hk.1] at hh
  let m := ordinalMax omega (ordinalMax (cardinality hAC T) r)
  have hm : IsCardinal m := cardinal_max omega_isCardinal (cardinal_max (cardinality_isCardinal hAC T) hr)
  have hωm : (omega : V) ⊆ˢ m := fun x hx => mem_binUnion.mpr (Or.inl hx)
  have hTm : cardinality hAC T ⊆ˢ m :=
    fun x hx => mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inl hx)))
  have hrm : r ⊆ˢ m := fun x hx => mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inr hx)))
  have hmk : m ∈ˢ k := (ordinalMax_mem_iff ordinal_omega
    (ordinal_max (cardinality_isCardinal hAC T).ordinal hr.ordinal) hk.1.ordinal).mpr
      ⟨singularCardinal_omega_lt hsing,
        (ordinalMax_mem_iff (cardinality_isCardinal hAC T).ordinal hr.ordinal hk.1.ordinal).mpr
          ⟨hTsmall, hrk⟩⟩
  let l := cardinalSuccessor m
  have hl : IsRegularCardinal l := cardinalSuccessor_regular hAC hm hωm
  have hlk : l ∈ˢ k := singularCardinal_successor_lt hAC hsing hm hωm hmk
  have hml : m ⊆ˢ l := hl.1.ordinal.subset_of_mem (cardinalSuccessor_gt hm.ordinal)
  have hTl : CardinalLT T l := by
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hl.1]
    exact ordinal_le_lt_mem (cardinality_isCardinal hAC T).ordinal hm.ordinal hl.1.ordinal hTm
      (cardinalSuccessor_gt hm.ordinal)
  have hcc : IsKappaChainCondition hB l := by
    apply regular_partition_chainCondition hAC hT hl hTl
    intro t ht
    apply (booleanSaturationCardinal_le_iff hl.1 hl.2.1).mp
    rw [← booleanRelativeSaturation_eq (hT.1.subset t ht) (hT.1.ne_zero ht)]
    exact Subset.trans (booleanRelativeSaturation_le_partitionSup ht) (Subset.trans hrm hml)
  have hkl := hk.2.2.2 l hl.1 hl.2.1 hcc
  exact hl.1.ordinal.not_mem_self (hkl l hlk)

end Jech.Chapter07
