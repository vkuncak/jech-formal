import Jech.Chapter07.StoneRepresentation
import Jech.Chapter07.BooleanAtoms
import Jech.Chapter07.BooleanIndexedBounds
import Jech.Chapter07.BooleanSetCompleteness
import Jech.Chapter07.RegularSubalgebras
import Jech.Chapter07.FreeUltrafilters

/-!
# A complete algebra whose inclusion loses a supremum

## One example for two cautions

There are two different comparisons in the discussion of complete
subalgebras. Completeness of an algebra says that every family has
a least upper bound **among its own elements**. Completeness of
an inclusion says that this bound is still least when upper bounds
from a larger algebra are admitted. The latter condition is
stronger. We now construct the promised counterexample to its
converse, and at the same time exhibit a maximal antichain that
ceases to be maximal in a larger algebra.

Start with an infinite set $X$, for example $\omega$, and the
complete atomic algebra $B=\mathcal P(X)$. Let $S$ be the actual
set of Boolean ultrafilters on $B$. Stone representation assigns
to each $Y\subseteq X$ the subset

$$\widehat Y=\{U\in S:Y\in U\}.$$

Its range $A=\{\widehat Y:Y\subseteq X\}$ is a subalgebra of
$\mathcal P(S)$. Under the explicitly assumed Axiom of Choice,
the Stone map is an isomorphism from $B$ onto $A$. Therefore
$A$ is complete as an abstract Boolean algebra, just as $B$ is.
The ambient algebra $\mathcal P(S)$ is also complete.

Now consider the actual family

$$W=\{\widehat{\{x\}}:x\in X\}.$$

Each of these sets is nonempty, and distinct members are disjoint.
In $A$ their supremum is the unit $S$: an upper bound represented
by $Y$ must contain the image of each singleton, and hence must
have $X\subseteq Y$. Thus $W$ is maximal in $A$.

In the full power set, however, the supremum of $W$ is its ordinary
union. A nonprincipal ultrafilter $U$ on $X$ contains no singleton,
so it belongs to $S$ but to none of the members of $W$. Consequently

$$\bigcup W\subsetneq S.$$

This proves that the inclusion of $A$ fails to preserve this
supremum. It also shows concretely why $W$ is not maximal in the
ambient algebra: the nonempty set $\{U\}$ can be added as a new
disjoint member. Both cautions on pages 83–84 are therefore
existence statements witnessed by the same internal construction.

<details class="proof" markdown="1">
<summary>Proof that the represented algebra is complete</summary>

For an arbitrary family in the target of an isomorphism, take its
Replacement image under the inverse graph. Completeness supplies
both bounds of this preimage family. The previously proved bound
preservation theorem maps them to bounds of the original family.
The inverse equations show that the image family is exactly the
one with which we started. This transports completeness without
choosing bounds simultaneously or making a further Choice use.

An injective homomorphism carries an antichain to an antichain:
nonzero elements remain nonzero, and meet preservation carries
each zero meet to zero. For an atomic algebra its atoms have
supremum one, because they are dense. Applying the Stone
isomorphism therefore makes the images of the atoms a maximal
antichain in its range. In a power-set algebra the atoms are
exactly the singleton subsets, giving precisely the family $W$
described above.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, abstract completeness versus complete inclusions, p.83.
**Statement:** The target of a Boolean isomorphism from a complete algebra is complete.
**Proof:** Pull a target family back through the inverse graph, construct its two
source bounds, and transport their universal properties.
**Formalization:** Uses actual image families and the internal inverse, with no
new simultaneous selection or Choice premise. -/
theorem IsBooleanIsomorphism.target_complete {f : V}
    (hf : IsBooleanIsomorphism hB hC f) (hc : IsCompleteBooleanAlgebra hB) :
    IsCompleteBooleanAlgebra hC := by
  intro F hF
  let G := image (value (Jech.Chapter01.inverse f)) F
  have hi := inverse_isBijectionFrom hf.2
  have hG : G ⊆ˢ B := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact function_value_mem hi.1 (hF y hy)
  have he : image (value f) G = F := by
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      simpa only [bijection_value_inverse hf.2 (hF z hz)] using hz
    · intro hy
      exact mem_image.mpr ⟨value (Jech.Chapter01.inverse f) y,
        mem_image.mpr ⟨y, hy, rfl⟩, (bijection_value_inverse hf.2 (hF y hy)).symm⟩
  obtain ⟨⟨s, hs⟩, ⟨p, hp⟩⟩ := hc G hG
  exact ⟨⟨value f s, he ▸ hf.map_supremum hs⟩,
    ⟨value f p, he ▸ hf.map_infimum hp⟩⟩

/-- **Source:** Jech, Chapter 7, preservation of antichains by embeddings, p.84.
**Statement:** The actual image of an antichain under a Boolean embedding is an antichain.
**Proof:** Injectivity preserves nonzero elements and distinctness of preimages;
the homomorphism preserves each meet and zero.
**Formalization:** This asserts antichain preservation, with no assertion of maximality. -/
theorem IsBooleanEmbedding.image_antichain {f W : V}
    (hf : IsBooleanEmbedding hB hC f) (hW : IsBooleanAntichain hB W) :
    IsBooleanAntichain hC (image (value f) W) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_booleanPositive.mpr ⟨function_value_mem hf.1.function (hW.subset x hx),
      hf.value_ne_zero (hW.subset x hx) (hW.ne_zero hx)⟩
  · intro y hy z hz hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hxw : x ≠ w := fun he => hne (congrArg (value f) he)
    rw [← hf.1.map_meet (hW.subset x hx) (hW.subset w hw), hW.2 x hx w hw hxw,
      hf.1.map_zero]

/-- **Source:** Jech, Chapter 7, Stone representation and the complete-inclusion caution, pp.81,83.
**Statement:** The Stone representing algebra of a complete Boolean algebra is complete internally.
**Proof:** Transport completeness along the actual Stone isomorphism.
**Formalization:** The conclusion concerns the range algebra's own universal bounds.
**Axiom note:** AC is explicit in the Stone representation theorem. -/
theorem stoneAlgebra_complete (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) :
    IsCompleteBooleanAlgebra
      (setAlgebra_isBoolean (stoneAlgebra_isSetAlgebra hB)
        (booleanUltrafilterSet_ne_empty hAC hB)) :=
  (stone_representation hAC hB).target_complete hc

/-- **Source:** Jech, Chapter 7, the Stone range as a subalgebra, pp.81,83.
**Statement:** The representing algebra is a Boolean subalgebra of the full power set of its point space.
**Proof:** Its set-algebra closure laws are exactly the inherited Boolean operation laws.
**Formalization:** The two distinct internal carriers and the literal inclusion are retained. -/
theorem stoneAlgebra_subalgebra (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) :
    IsBooleanSubalgebra (stoneAlgebra hB) (power (booleanUltrafilterSet hB))
      empty (booleanUltrafilterSet hB) binUnion inter (diff (booleanUltrafilterSet hB)) := by
  have hA := stoneAlgebra_isSetAlgebra hB
  exact ⟨hA.subsets, hA.empty_mem, hA.whole_mem, hA.union_mem, hA.inter_mem, hA.complement_mem⟩

/-- **Source:** Jech, Chapter 7, shared counterexample for pp.83–84.
**Definition:** The actual image family of all atoms under the internal Stone map.
**Rationale:** For a power-set algebra these are exactly the represented singleton subsets.
**Formalization:** Replacement forms a set of subsets of the actual ultrafilter carrier. -/
noncomputable def stoneAtomFamily (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) : V :=
  image (value (stoneMap hB)) (booleanAtoms hB)

/-- **Source:** Jech, Chapter 7, maximality inside the represented algebra, pp.83–84.
**Statement:** The Stone images of all atoms of an atomic algebra are maximal in its representing algebra.
**Proof:** Atoms form an antichain with supremum one; the Stone isomorphism preserves both facts.
**Formalization:** Proves maximality in the actual smaller carrier, not in its full power set.
**Axiom note:** AC supplies the Stone isomorphism. -/
theorem stoneAtomFamily_maximal (hAC : AxiomOfChoice V)
    (hat : IsAtomicBooleanAlgebra hB) :
    IsMaximalBooleanAntichain
      (setAlgebra_isBoolean (stoneAlgebra_isSetAlgebra hB)
        (booleanUltrafilterSet_ne_empty hAC hB)) (stoneAtomFamily hB) := by
  have hf := stone_representation hAC hB
  have he : IsBooleanEmbedding hB _ (stoneMap hB) := ⟨hf.1, hf.2.2.1⟩
  apply maximalBooleanAntichain_iff_partition.mpr
  refine ⟨he.image_antichain (booleanAtoms_antichain hB), ?_⟩
  have hs := hf.map_supremum hat.atoms_dense.supremum_one
  simpa only [stoneAtomFamily, hf.1.map_one] using hs

/-- **Source:** Jech, Chapter 7, subset and Boolean ultrafilter conventions, pp.75,81.
**Statement:** A proper set ultrafilter is a Boolean ultrafilter of the corresponding power-set algebra.
**Proof:** Use the existing proper-filter bridge and the same complementary decisions.
**Formalization:** Identifies the actual ultrafilter family without introducing a second carrier. -/
theorem IsUltrafilterOn.booleanUltrafilter {U S : V} (hU : IsUltrafilterOn U S) :
    IsBooleanUltrafilter
      (setAlgebra_isBoolean (power_isSetAlgebra S) hU.carrier_ne_empty) U :=
  ⟨hU.toIsFilterOn.booleanFilter, fun hx => hU.decides (mem_power.mp hx)⟩

/-- **Source:** Jech, Chapter 7, explicit family in the pp.83–84 counterexample.
**Statement:** In the power-set example, membership in the atom-image family
means being the representing set of a singleton from the original carrier.
**Proof:** Decode an image member, use the exact singleton characterization
of power-set atoms, and evaluate the Stone graph.
**Formalization:** Establishes the promised literal family of sets, including both directions. -/
theorem mem_stoneAtomFamily_power {S Y : V} (hS : S ≠ empty) :
    Y ∈ˢ stoneAtomFamily (setAlgebra_isBoolean (power_isSetAlgebra S) hS) ↔
      ∃ x, x ∈ˢ S ∧
        Y = stoneSet (setAlgebra_isBoolean (power_isSetAlgebra S) hS) (sing x) := by
  constructor
  · intro hY
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hY
    have hat := mem_booleanAtoms.mp ha
    obtain ⟨x, hx, rfl⟩ := (powerBooleanAtom_iff hS).mp hat
    exact ⟨x, hx, value_graph_on _ _ hat.1⟩
  · rintro ⟨x, hx, rfl⟩
    have ha := (powerBooleanAtom_iff hS).mpr ⟨x, hx, rfl⟩
    exact mem_image.mpr ⟨sing x, mem_booleanAtoms.mpr ha, (value_graph_on _ _ ha.1).symm⟩

/-!
## The missing point and the failed ambient bound

The nonprincipal ultrafilter is not an assumed extra point. Extend
the Fréchet filter on the infinite original carrier using the
already proved ultrafilter-extension theorem. The resulting
actual family of subsets is a member of the Stone space. If it
lay in any represented singleton, it would contain that singleton
and would be principal, contradicting the construction.

<details class="proof" markdown="1">
<summary>Proof of both counterexamples</summary>

Let $U$ be this nonprincipal ultrafilter. Membership in the union
of the atom-image family would give a singleton $\{x\}$ in $U$.
The established characterization of nonprincipality says every
member of $U$ is infinite, contradicting finiteness of a singleton.
Thus $U$ witnesses the strict difference between the two candidate
suprema. In the full power set, union is the supremum. If the old
antichain were still maximal, its supremum there would instead be
the whole space. Uniqueness of suprema would identify these sets,
contradicting the missing point.

The same contradiction rules out a complete inclusion: a complete
subalgebra of a complete ambient algebra preserves every internal
supremum, including this one. The algebra itself is nevertheless
complete by its isomorphism with the original power set. Taking
$X=\omega$ gives the final existential witness with all carriers,
the inclusion, and the offending family explicitly represented.

</details>
-/

/-- **Source:** Jech, Chapter 7, missing ultrafilter in the pp.83–84 counterexample.
**Statement:** For an infinite original carrier, some Stone point is absent
from the ordinary union of the represented singleton family.
**Proof:** A nonprincipal ultrafilter contains no finite set, hence no singleton.
**Formalization:** Exhibits a member of the actual Stone carrier outside the actual union.
**Axiom note:** AC is used by the already proved nonprincipal-ultrafilter existence theorem. -/
theorem stoneAtomFamily_power_union_missing {S : V} (hAC : AxiomOfChoice V)
    (hS : S ≠ empty) (hinf : InfiniteSet S) :
    ∃ U, U ∈ˢ booleanUltrafilterSet (setAlgebra_isBoolean (power_isSetAlgebra S) hS) ∧
      ¬ U ∈ˢ sUnion (stoneAtomFamily (setAlgebra_isBoolean (power_isSetAlgebra S) hS)) := by
  obtain ⟨U, hU, hn⟩ := nonprincipal_ultrafilter_exists hAC hinf
  refine ⟨U, mem_booleanUltrafilterSet.mpr hU.booleanUltrafilter, ?_⟩
  intro hu
  obtain ⟨Y, hY, huY⟩ := mem_sUnion.mp hu
  obtain ⟨x, _, rfl⟩ := (mem_stoneAtomFamily_power hS).mp hY
  have hsingle := (mem_stoneSet.mp huY).2
  exact hU.nonprincipal_iff_infinite_members.mp hn (sing x) hsingle (finiteSet_singleton x)

/-- **Source:** Jech, Chapter 7, maximality can fail in an ambient algebra, p.84.
**Statement:** The represented singleton family of an infinite set is not maximal
in the full power-set algebra on its Stone space.
**Proof:** Ambient maximality would make the unit its supremum, whereas the union
is its ambient supremum and omits the exhibited free ultrafilter.
**Formalization:** This is the actual ambient failure for the same internal family.
**Axiom note:** AC supplies the Stone representation and the missing nonprincipal point. -/
theorem stoneAtomFamily_power_not_ambient_maximal {S : V} (hAC : AxiomOfChoice V)
    (hS : S ≠ empty) (hinf : InfiniteSet S) :
    ¬ IsMaximalBooleanAntichain
      (setAlgebra_isBoolean
        (power_isSetAlgebra (booleanUltrafilterSet (setAlgebra_isBoolean (power_isSetAlgebra S) hS)))
        (booleanUltrafilterSet_ne_empty hAC (setAlgebra_isBoolean (power_isSetAlgebra S) hS)))
      (stoneAtomFamily (setAlgebra_isBoolean (power_isSetAlgebra S) hS)) := by
  intro hm
  obtain ⟨U, hUS, hUn⟩ := stoneAtomFamily_power_union_missing hAC hS hinf
  have hs := (maximalBooleanAntichain_iff_partition.mp hm).2
  have hu := power_booleanSupremum
    (booleanUltrafilterSet_ne_empty hAC (setAlgebra_isBoolean (power_isSetAlgebra S) hS))
    hm.1.subset
  exact hUn (hs.unique hu ▸ hUS)

/-- **Source:** Jech, Chapter 7, complete internally but not a complete subalgebra, p.83.
**Statement:** The Stone range of the power-set algebra of an infinite set
is not a complete subalgebra of the full power set of its point space.
**Proof:** A complete inclusion would preserve the maximal atom antichain,
contrary to the proved ambient failure.
**Formalization:** Uses the same concrete carriers and inclusion as the preceding construction.
**Axiom note:** AC is explicit in the counterexample. -/
theorem stonePowerAlgebra_not_completeSubalgebra {S : V} (hAC : AxiomOfChoice V)
    (hS : S ≠ empty) (hinf : InfiniteSet S) :
    ¬ IsCompleteBooleanSubalgebra
      (setAlgebra_isBoolean
        (power_isSetAlgebra (booleanUltrafilterSet (setAlgebra_isBoolean (power_isSetAlgebra S) hS)))
        (booleanUltrafilterSet_ne_empty hAC (setAlgebra_isBoolean (power_isSetAlgebra S) hS)))
      (stoneAlgebra (setAlgebra_isBoolean (power_isSetAlgebra S) hS)) := by
  intro hc
  have hr := hc.regular
    (power_completeBooleanAlgebra
      (booleanUltrafilterSet_ne_empty hAC (setAlgebra_isBoolean (power_isSetAlgebra S) hS)))
  exact stoneAtomFamily_power_not_ambient_maximal hAC hS hinf
    (hr.maximal_preserving (stoneAtomFamily_maximal hAC (power_isAtomicBooleanAlgebra hS)))

/-- **Source:** Jech, Chapter 7, the two concrete inclusion counterexamples, pp.83–84.
**Statement:** Under AC there are a nonempty actual carrier, a complete Boolean
subalgebra of its power set in the abstract sense, and an internally maximal
antichain, such that the inclusion is not complete and that antichain is not
ambiently maximal.
**Proof:** Use the Stone space of the internal power set of omega and the image
of its singleton atoms; apply the verified completeness and missing-point results.
**Formalization:** Exhibits actual V-carriers and the inherited operations, with
both ambient and internal completeness statements distinguished in the type.
**Axiom note:** The counterexample uses the explicit AC premise. -/
theorem complete_subalgebra_and_maximal_antichain_counterexample (hAC : AxiomOfChoice V) :
    ∃ S A W : V, ∃ hS : S ≠ empty,
      ∃ hA : IsBooleanSubalgebra A (power S) empty S binUnion inter (diff S),
        IsCompleteBooleanAlgebra
          (hA.booleanAlgebra (setAlgebra_isBoolean (power_isSetAlgebra S) hS)) ∧
        ¬ IsCompleteBooleanSubalgebra
          (setAlgebra_isBoolean (power_isSetAlgebra S) hS) A ∧
        IsMaximalBooleanAntichain
          (hA.booleanAlgebra (setAlgebra_isBoolean (power_isSetAlgebra S) hS)) W ∧
        ¬ IsMaximalBooleanAntichain
          (setAlgebra_isBoolean (power_isSetAlgebra S) hS) W := by
  have hω : (omega : V) ≠ empty := fun he => not_mem_empty empty (he ▸ empty_mem_omega)
  have hinf : InfiniteSet (omega : V) :=
    (ordinal_infinite_iff_omega_subset ordinal_omega).mpr (Subset.refl _)
  let hP := setAlgebra_isBoolean (power_isSetAlgebra (omega : V)) hω
  refine ⟨booleanUltrafilterSet hP, stoneAlgebra hP, stoneAtomFamily hP,
    booleanUltrafilterSet_ne_empty hAC hP, stoneAlgebra_subalgebra hP, ?_⟩
  exact ⟨stoneAlgebra_complete hAC (power_completeBooleanAlgebra hω),
    stonePowerAlgebra_not_completeSubalgebra hAC hω hinf,
    stoneAtomFamily_maximal hAC (power_isAtomicBooleanAlgebra hω),
    stoneAtomFamily_power_not_ambient_maximal hAC hω hinf⟩

end Jech.Chapter07
