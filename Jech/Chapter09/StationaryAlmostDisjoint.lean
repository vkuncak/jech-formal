import Jech.Chapter09.DiagonalFamilies

/-!
# Stationary sets from almost disjoint functions

## A large fibre among few values

A map from a set of size $\kappa^+$ into at most $\kappa$
values has a fibre of size $\kappa^+$. Otherwise every fibre
would have size at most $\kappa$. The union bound would then
make the whole domain no larger than $\kappa$, contradicting
the definition of its successor cardinal. This observation will
let us make many stationary constant-value sets use the same value.

<details class="proof" markdown="1">
<summary>Proof of the successor-sized pigeonhole principle</summary>

Form the actual family of fibres as a Replacement image of the
value carrier. Each fibre is a subset of the domain. If no fibre
has the full successor size, the absence of intermediate cardinals
bounds each by $\kappa$. The family of fibres itself has size
at most the value carrier, hence at most $\kappa$. Apply the
proved union bound, whose simultaneous injections consume the
explicit AC assumption. Every domain point belongs to the fibre
of its actual function value.

</details>

## Pressing down a small value range

Let $\kappa$ be regular and uncountable and let
$f:\kappa\to\mu$, where $\mu<\kappa$. On the club of
ordinals strictly above $\mu$, the function is regressive.
Fodor's theorem therefore gives a stationary constant-value fibre.
There is a least value having this property because the value
carrier $\mu$ is an ordinal. Taking that least value for each
function introduces no further simultaneous choice.

<details class="proof" markdown="1">
<summary>Proof of the stationary-fibre assertion</summary>

Restrict the value assignment to the final-segment club above
$\mu$, using its actual internal graph. Its values are ordinals
below $\mu$, and hence below the arguments. Fodor's theorem
gives a stationary fibre. Since that fibre is nonempty, its
constant value belongs to $\mu$. The corresponding full-domain
fibre contains this stationary set and is stationary as well.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the common-value thinning in Exercise 9.12, p.123.
**Statement:** A function from a successor-sized set into at most the predecessor cardinal many values has a successor-sized fibre.
**Proof:** If every fibre were smaller, the successor bound would put each below the predecessor, and the union bound would contradict Hartogs.
**Formalization:** Uses the actual Replacement family of separated fibres and returns an actual equinumerosity witness.
**Axiom note:** The explicit AC premise supplies the simultaneous injections in the union estimate. -/
theorem successor_function_large_fiber (hAC : AxiomOfChoice V) {k F I f : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hF : EquinumerousSets F (cardinalSuccessor k))
    (hf : IsFunctionFrom f F I) (hI : CardinalLE I k) :
    ∃ i, i ∈ˢ I ∧ EquinumerousSets (stationaryFiber f F i) (cardinalSuccessor k) := by
  classical
  apply Classical.byContradiction
  intro hn
  let H := image (stationaryFiber f F) I
  have hHI : CardinalLE H I :=
    (cardinality_le_iff hAC).mp (cardinality_image_le hAC I (stationaryFiber f F))
  have hsmall : ∀ X, X ∈ˢ H → CardinalLE X k := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    apply cardinalLE_of_lt_successor hAC
    exact ⟨(cardinalLE_of_subset sep_subset).trans hF.cardinalLE,
      fun he => hn ⟨i, hi, he⟩⟩
  have hcover : F ⊆ˢ sUnion H := by
    intro x hx
    exact mem_sUnion.mpr ⟨stationaryFiber f F (value f x),
      mem_image.mpr ⟨value f x, function_value_mem hf hx, rfl⟩,
      mem_stationaryFiber.mpr ⟨hx, rfl⟩⟩
  exact hartogs_not_cardinalLE k (hF.symm.cardinalLE.trans
    ((cardinalLE_of_subset hcover).trans
      (union_cardinalLE_infinite hAC hk hω (hHI.trans hI) hsmall)))

private theorem club_stationary {k C : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hC : IsClub k C) : IsStationary k C := by
  refine ⟨hC.subset, ?_⟩
  intro D hD
  have hI := hC.inter hD hk hu
  obtain ⟨x, hx, _⟩ := (cofinalSubset_iff_above hk.1.ordinal hI.subset).mp hI.unbounded
    empty (hk.2.1 empty empty_mem_omega)
  exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩

/-- **Source:** Jech, Chapter 9, stationary constant sets in the hint to Exercise 9.12, p.123.
**Statement:** A function on a regular uncountable cardinal with values in a smaller ordinal has a stationary constant-value fibre.
**Proof:** Its actual graph on the final-segment club above the value bound is regressive; apply Fodor and enlarge its fibre to the full domain.
**Formalization:** The conclusion gives a value in the exact codomain and stationarity of the separated full-domain fibre.
**Axiom note:** Fodor's proved club-selection argument uses the explicit AC premise. -/
theorem stationary_fiber_small_range (hAC : AxiomOfChoice V) {k m f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hm : m ∈ˢ k)
    (hf : IsFunctionFrom f k m) :
    ∃ n, n ∈ˢ m ∧ IsStationary k (stationaryFiber f k n) := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  let C := finalSegment k m
  let g := graph C (value f)
  have hC : IsClub k C := isClub_finalSegment hlim hm
  have hg : IsRegressiveOn g C := by
    refine ⟨graph_isFunction C (value f), dom_graph C (value f), ?_, ?_⟩
    · intro a ha
      rw [value_graph_on C (value f) ha]
      exact (hk.1.ordinal.mem hm).mem (function_value_mem hf (hC.subset a ha))
    · intro a ha _
      rw [value_graph_on C (value f) ha]
      exact (hk.1.ordinal.mem (hC.subset a ha)).transitive m (value f a)
        (mem_finalSegment.mp ha).2 (function_value_mem hf (hC.subset a ha))
  obtain ⟨n, _, hstat⟩ := fodor_fibre hAC hk hu (club_stationary hk hu hC) hg
  obtain ⟨a, ha⟩ := hstat.inhabited hlim
  have ha' := mem_stationaryFiber.mp ha
  have hval : value f a = n := (value_graph_on C (value f) ha'.1).symm.trans ha'.2
  refine ⟨n, hval ▸ function_value_mem hf (hC.subset a ha'.1), ?_⟩
  apply hstat.mono ?_ sep_subset
  intro x hx
  have hx' := mem_stationaryFiber.mp hx
  exact mem_stationaryFiber.mpr ⟨hC.subset x hx'.1,
    (value_graph_on C (value f) hx'.1).symm.trans hx'.2⟩

/-!
## Exercise 9.12: the stationary almost-disjoint family

**Statement.** Given a family of $\aleph_2$ pairwise almost
disjoint functions $\omega_1\to\omega$, construct a family
of $\aleph_2$ stationary subsets of $\omega_1$ whose distinct
members have at most countable intersection.

The supplied edition prints “pairwise disjoint” in this conclusion.
The word “almost” is necessary. Any family of nonempty pairwise
disjoint subsets of $\omega_1$ has size at most $\aleph_1$:
send each member to its least ordinal. The formal results below
prove both the intended conclusion and this obstruction to the
literal printed statement.

<details class="proof" markdown="1">
<summary>Solution</summary>

For each function $f$, use its least natural value $n_f$ with
stationary fibre. By the successor-sized pigeonhole principle,
there is a subfamily $G$ of size $\aleph_2$ on which $n_f$
is a single value $n$. For $f\in G$, put

$$S_f=\{\alpha<\omega_1:f(\alpha)=n\}.$$

Each $S_f$ is stationary. If $f\ne g$, then $S_f\cap S_g$
is contained in the agreement set of $f$ and $g$, so its size
is below $\aleph_1$ and hence is at most countable. Also
$S_f\ne S_g$: otherwise a stationary set, which has full
size $\aleph_1$, would lie in that small agreement set.
Consequently $f\mapsto S_f$ is an actual bijection from $G$
onto its image family, preserving the required size $\aleph_2$.

The same proof works on any regular uncountable $\kappa$, with
values in any ordinal $\mu<\kappa$. Its conclusion is a
$\kappa^+$-sized family of stationary subsets of $\kappa$
with intersections of size below $\kappa$. The exact
$\omega_1$ specialization additionally identifies “smaller
than $\aleph_1$” with “at most countable.”

</details>
-/

/-- **Source:** Jech, Chapter 9, the choice of stationary constants in Exercise 9.12, p.123.
**Definition:** Read the least value in the ordinal codomain whose full-domain fibre is stationary.
**Rationale:** Ordinal leastness makes the family of stationary constants canonical once existence is proved.
**Formalization:** Totalized ordinal least selection is applied to an explicit predicate on an actual set. -/
noncomputable def stationaryConstantValue (k m f : V) : V :=
  ordinalLeast m (fun n => IsStationary k (stationaryFiber f k n))

/-- **Source:** Jech, Chapter 9, the stationary constants in Exercise 9.12, p.123.
**Statement:** For a function into a smaller ordinal, the selected constant belongs to that ordinal and its fibre is stationary.
**Proof:** Apply the stationary-fibre existence theorem and the specification of ordinal least selection.
**Formalization:** This step introduces no simultaneous selection beyond the explicit AC already used by Fodor. -/
theorem stationaryConstantValue_spec (hAC : AxiomOfChoice V) {k m f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hm : m ∈ˢ k)
    (hf : IsFunctionFrom f k m) :
    stationaryConstantValue k m f ∈ˢ m ∧
      IsStationary k (stationaryFiber f k (stationaryConstantValue k m f)) := by
  have h := ordinalLeast_spec (hk.1.ordinal.mem hm)
    (fun n => IsStationary k (stationaryFiber f k n))
    (stationary_fiber_small_range hAC hk hu hm hf)
  exact ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.12 and its hint, p.123.
**Statement:** A successor-sized almost disjoint function family on a regular uncountable cardinal, with values in a smaller ordinal, produces a successor-sized almost disjoint family of stationary sets.
**Proof:** Thin the least stationary-value graph to a full-sized common-value fibre; send each remaining function to its stationary fibre and bound intersections by agreement sets.
**Formalization:** Both the thinned family and its stationary-set image are actual bounded sets, and the size comparison is witnessed by an internal bijection.
**Axiom note:** AC is explicit in Fodor and in the successor-sized pigeonhole union bound. -/
theorem stationary_almostDisjoint_of_function_family (hAC : AxiomOfChoice V) {k m F : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hm : m ∈ˢ k)
    (hF : F ⊆ˢ functionSet k m) (hAD : IsAlmostDisjointFunctionFamily k F)
    (hsize : EquinumerousSets F (cardinalSuccessor k)) :
    ∃ S, IsAlmostDisjointFamilyOn k k S ∧
      (∀ A, A ∈ˢ S → IsStationary k A) ∧
      EquinumerousSets S (cardinalSuccessor k) := by
  let L := stationaryConstantValue k m
  have hL : ∀ f, f ∈ˢ F → L f ∈ˢ m ∧ IsStationary k (stationaryFiber f k (L f)) := by
    intro f hf
    exact stationaryConstantValue_spec hAC hk hu hm (mem_functionSet.mp (hF f hf))
  let l := graph F L
  obtain ⟨n, _, hGsize⟩ := successor_function_large_fiber hAC hk.1 hk.2.1 hsize
    (graph_isFunctionFrom (fun f hf => (hL f hf).1))
    (cardinalLE_of_subset (hk.1.ordinal.subset_of_mem hm))
  let G := stationaryFiber l F n
  have hGF : G ⊆ˢ F := sep_subset
  let S := fun f => stationaryFiber f k n
  have hS : ∀ f, f ∈ˢ G → IsStationary k (S f) := by
    intro f hf
    have he : L f = n := (value_graph_on F L (hGF f hf)).symm.trans
      (mem_stationaryFiber.mp hf).2
    change IsStationary k (stationaryFiber f k n)
    exact he ▸ (hL f (hGF f hf)).2
  have hsub : ∀ f g, inter (S f) (S g) ⊆ˢ functionAgreement k f g := by
    intro f g a ha
    have hfa := mem_stationaryFiber.mp (mem_inter.mp ha).1
    have hga := mem_stationaryFiber.mp (mem_inter.mp ha).2
    exact mem_functionAgreement.mpr ⟨hfa.1, hfa.2.trans hga.2.symm⟩
  have hinj : ∀ f g, f ∈ˢ G → g ∈ˢ G → S f = S g → f = g := by
    intro f g hf hg he
    apply Classical.byContradiction
    intro hne
    have hsmall := hAD.2 f (hGF f hf) g (hGF g hg) hne
    have hSA : S f ⊆ˢ functionAgreement k f g := by
      intro a ha
      exact hsub f g a (mem_inter.mpr ⟨ha, he ▸ ha⟩)
    exact (cardinalLT_iff.mp hsmall).2
      (((hS f hf).equinumerous hk).symm.cardinalLE.trans (cardinalLE_of_subset hSA))
  have hmap : EquinumerousSets G (image S G) := by
    refine ⟨graph G S, graph_isBijectionFrom
      (fun f hf => mem_image.mpr ⟨f, hf, rfl⟩) hinj ?_⟩
    intro A hA
    obtain ⟨f, hf, he⟩ := mem_image.mp hA
    exact ⟨f, hf, he.symm⟩
  refine ⟨image S G, ⟨?_, ?_, ?_⟩, ?_, hmap.symm.trans hGsize⟩
  · intro A hA
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hA
    exact mem_power.mpr (hS f hf).subset
  · intro A hA
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hA
    exact (hS f hf).equinumerous hk
  · intro A hA B hB hne
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hA
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hB
    have hfg : f ≠ g := fun he => hne (congrArg S he)
    have hsmall := hAD.2 f (hGF f hf) g (hGF g hg) hfg
    apply cardinalLT_iff.mpr
    refine ⟨(cardinalLE_of_subset (hsub f g)).trans hsmall.1, ?_⟩
    intro hr
    exact (cardinalLT_iff.mp hsmall).2 (hr.trans (cardinalLE_of_subset (hsub f g)))
  · intro A hA
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hA
    exact hS f hf

/-- **Source:** Jech, Chapter 9, Exercise 9.12, p.123, with the necessary word “almost” restored.
**Statement:** An aleph-two-sized almost disjoint family of functions from omega one to omega yields aleph-two many stationary subsets of omega one with pairwise at most countable intersections.
**Proof:** Specialize the regular-cardinal stationary-family theorem to the successor of omega, then use the predecessor bound below that successor to obtain countability of each intersection.
**Formalization:** Omega one is the actual Hartogs ordinal of omega, and omega two its actual cardinal successor; all families and size witnesses remain internal.
**Axiom note:** Successor regularity, stationary thinning, and cardinality notation use the stated AC. -/
theorem exercise_9_12 (hAC : AxiomOfChoice V) {F : V}
    (hF : F ⊆ˢ functionSet (hartogs omega) omega)
    (hAD : IsAlmostDisjointFunctionFamily (hartogs omega) F)
    (hsize : cardinality hAC F = cardinalSuccessor (hartogs omega)) :
    ∃ S, cardinality hAC S = cardinalSuccessor (hartogs omega) ∧
      (∀ A, A ∈ˢ S → IsStationary (hartogs omega) A) ∧
      ∀ A, A ∈ˢ S → ∀ B, B ∈ˢ S → A ≠ B → AtMostCountable (inter A B) := by
  have hreg : IsRegularCardinal (hartogs (omega : V)) :=
    cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl omega)
  have hu : (omega : V) ∈ˢ hartogs omega := cardinalSuccessor_gt ordinal_omega
  have he : EquinumerousSets F (cardinalSuccessor (hartogs omega)) :=
    hsize ▸ cardinality_equinumerous hAC F
  obtain ⟨S, hAS, hstat, hcard⟩ := stationary_almostDisjoint_of_function_family
    hAC hreg hu hu hF hAD he
  refine ⟨S, cardinality_eq_of_cardinal hAC (cardinalSuccessor_isCardinal _) hcard,
    hstat, ?_⟩
  intro A hA B hB hne
  exact atMostCountable_iff_cardinalLE_omega.mpr
    (cardinalLE_of_lt_successor hAC (hAS.2.2 A hA B hB hne))

/-!
## Why literal disjointness is impossible

The obstruction does not depend on stationarity or Choice. In
any family of nonempty pairwise disjoint subsets of an ordinal,
different sets have different least members. The graph taking
each member to that least ordinal is an injection into the
ambient ordinal. A successor-sized family therefore cannot be
pairwise disjoint. Stationarity supplies the nonemptiness needed
to apply this argument to the printed exercise.

<details class="proof" markdown="1">
<summary>Proof of the obstruction</summary>

Use ordinal least selection for each nonempty subset. Equal
selected points would belong to both sets; disjointness then
forces the two sets to be equal. The resulting injection
contradicts the defining noninjection property of Hartogs if
the family has size the cardinal successor of its carrier.

</details>
-/

/-- **Source:** Jech, Chapter 9, necessary correction to the printed conclusion of Exercise 9.12, p.123.
**Statement:** A pairwise disjoint family of nonempty subsets of an ordinal injects into that ordinal.
**Proof:** Map each family member to its least ordinal; equal selected points would contradict disjointness of distinct members.
**Formalization:** Constructs the actual internal injection graph by ordinal least selection, without AC. -/
theorem disjoint_nonempty_family_cardinalLE_ordinal {a F : V} (ha : IsOrdinal a)
    (hF : F ⊆ˢ power a) (hne : ∀ A, A ∈ˢ F → ∃ x, x ∈ˢ A)
    (hdis : PairwiseDisjoint F) : CardinalLE F a := by
  let L := fun A => ordinalLeast a (fun x => x ∈ˢ A)
  have hL : ∀ A, A ∈ˢ F → L A ∈ˢ a ∧ L A ∈ˢ A := by
    intro A hA
    obtain ⟨x, hx⟩ := hne A hA
    have h := ordinalLeast_spec ha (fun x => x ∈ˢ A)
      ⟨x, mem_power.mp (hF A hA) x hx, hx⟩
    exact ⟨h.1, h.2.1⟩
  refine ⟨graph F L, graph_isInjectionFrom (fun A hA => (hL A hA).1) ?_⟩
  intro A B hA hB he
  apply Classical.byContradiction
  intro hAB
  exact hdis A B hA hB hAB (L A) (hL A hA).2 (he.symm ▸ (hL B hB).2)

/-- **Source:** Jech, Chapter 9, impossibility of the literal wording of Exercise 9.12, p.123.
**Statement:** A successor-sized family of stationary subsets of a limit ordinal cannot be pairwise disjoint.
**Proof:** Stationarity gives nonempty carrier subsets; the least-member injection would inject the Hartogs ordinal back into its carrier.
**Formalization:** This general obstruction needs no AC and applies in particular to aleph-two many stationary subsets of omega one. -/
theorem no_successor_disjoint_stationary_family {k F : V} (hk : IsLimitOrdinal k)
    (hF : ∀ A, A ∈ˢ F → IsStationary k A)
    (hsize : EquinumerousSets F (cardinalSuccessor k)) : ¬ PairwiseDisjoint F := by
  intro hd
  have hle := disjoint_nonempty_family_cardinalLE_ordinal hk.1
    (fun A hA => mem_power.mpr (hF A hA).subset)
    (fun A hA => (hF A hA).inhabited hk) hd
  exact hartogs_not_cardinalLE k (hsize.symm.cardinalLE.trans hle)

end Jech.Chapter09
