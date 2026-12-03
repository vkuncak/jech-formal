import Jech.Chapter08.SilverProducts

/-!
# Coding a full power by truncation profiles

## From one function to an eventually different profile

To apply Lemma 8.15 to $\kappa^\lambda$, take a function
$h:\lambda\to\kappa$. At coordinate $i$ retain each value
of $h$ that lies below $\kappa_i$ and replace other values by
zero. The resulting function $h_i$ still has domain $\lambda$.
The **profile** of $h$ is the sequence
$\langle h_i:i<\lambda\rangle$.

Different original functions have eventually different profiles.
Choose one argument where their values differ. Cofinality of the
cardinal sequence eventually places both values below every
later coordinate bound, so every later pair of truncations still
differs at that argument. In particular the profile map is
injective; its image has exactly the cardinality of the original
function space.

For complete boundary handling the truncation target is
$\kappa_i\cup\{0\}$. This equals $\kappa_i$ whenever
$\kappa_i$ is nonzero. It allows a possible zero initial
cardinal in a general sequence without pretending that a
nonempty domain maps into the empty set. The stationary set used
for the final power comparison consists of positive coordinates,
where the padding disappears exactly.

<details class="proof" markdown="1">
<summary>The coding and its recovery</summary>

Each truncation is an actual full-domain graph, and its profile
is an actual graph whose coordinate values belong to the stated
function-set fibres. Replacement collects all profiles of the
internal function space into a set.

If the originals differ, function extensionality supplies an
argument with unequal values. A cofinal sequence coordinate lies
above both ordinal values. Strict increase makes every later
coordinate bound at least as large, so both values survive in
the later truncations. Equality of those truncation graphs would
give equality at the chosen argument, a contradiction. This
proves eventual difference, injectivity of the full profile map,
and the required bijection with its image.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

attribute [local instance] Classical.propDecidable

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 8, normal-sequence comparisons in the proof of Lemma 8.14, pp.97–98.
**Statement:** A normal cardinal sequence preserves non-strict comparison of its indices.
**Proof:** Equal indices give equal values and a strict index inequality gives strict value inequality, hence inclusion.
**Formalization:** The comparison is proved only on the exact internal sequence domain. -/
theorem IsNormalCardinalSequence.mono {K l k i j : V}
    (hK : IsNormalCardinalSequence K l k) (hi : i ∈ˢ l) (hj : j ∈ˢ l) (hij : i ⊆ˢ j) :
    value K i ⊆ˢ value K j := by
  rcases ((hK.cofinal.2.1.1.mem hi).subset_iff (hK.cofinal.2.1.1.mem hj)).mp hij with he | hlt
  · exact he ▸ Subset.refl _
  · exact (hK.cardinal j hj).ordinal.subset_of_mem (hK.cofinal.2.2.2 i hi j hj hlt)

/-- **Source:** Jech, Chapter 8, eventual preservation of two values in the truncation proof, p.97.
**Statement:** Some coordinate of a cofinal cardinal sequence contains any two prescribed target ordinals.
**Proof:** Choose a coordinate above their ordinal maximum.
**Formalization:** Returns one actual coordinate and both strict membership bounds. -/
theorem IsNormalCardinalSequence.above_two {K l k x y : V}
    (hK : IsNormalCardinalSequence K l k) (hk : IsOrdinal k) (hx : x ∈ˢ k) (hy : y ∈ˢ k) :
    ∃ i, i ∈ˢ l ∧ x ∈ˢ value K i ∧ y ∈ˢ value K i := by
  have hm : ordinalMax x y ∈ˢ k :=
    (ordinalMax_mem_iff (hk.mem hx) (hk.mem hy) hk).mpr ⟨hx, hy⟩
  obtain ⟨i, hi, hmax⟩ := (cofinalMap_iff_above hk hK.cofinal.1.1).mp
    hK.cofinal.1 (ordinalMax x y) hm
  have hmo := hk.mem hm
  refine ⟨i, hi, ?_, ?_⟩
  · exact ordinal_le_lt_mem (hk.mem hx) hmo (hK.cardinal i hi).ordinal
      (fun _ hz => mem_binUnion.mpr (Or.inl hz)) hmax
  · exact ordinal_le_lt_mem (hk.mem hy) hmo (hK.cardinal i hi).ordinal
      (fun _ hz => mem_binUnion.mpr (Or.inr hz)) hmax

/-- **Source:** Jech, Chapter 8, the functions h-alpha in the proof of Lemma 8.14, p.97.
**Definition:** A truncation retains values below one sequence coordinate and replaces all other values by zero.
**Rationale:** It records the part of an original function visible at that smaller cardinal.
**Formalization:** The result is an actual graph with the same full index domain. -/
noncomputable def silverTruncation (l K h i : V) : V :=
  graph l (fun x => if value h x ∈ˢ value K i then value h x else empty)

/-- **Source:** Jech, Chapter 8, truncation evaluation, p.97.
**Statement:** A truncation evaluates by the source's retain-or-zero rule.
**Proof:** Evaluate the defining graph at an actual domain member.
**Formalization:** The value formula includes the complete zero case. -/
theorem silverTruncation_value {l K h i x : V} (hx : x ∈ˢ l) :
    value (silverTruncation l K h i) x =
      if value h x ∈ˢ value K i then value h x else empty :=
  value_graph_on l _ hx

/-- **Source:** Jech, Chapter 8, typing the truncated functions, p.97.
**Statement:** Every truncation maps the full domain into the coordinate bound with zero adjoined.
**Proof:** A retained value is in the old bound and a replaced value is zero.
**Formalization:** The zero padding makes the actual function certificate valid even at an empty initial cardinal. -/
theorem silverTruncation_function (l K h i : V) :
    IsFunctionFrom (silverTruncation l K h i) l (binUnion (value K i) (sing empty)) := by
  apply graph_isFunctionFrom
  intro x _
  split
  · exact mem_binUnion.mpr (Or.inl ‹value h x ∈ˢ value K i›)
  · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))

/-- **Source:** Jech, Chapter 8, profile f-h in the proof of Lemma 8.14, p.97.
**Definition:** The profile is the internal sequence of all coordinate truncations of a function.
**Rationale:** Different original functions will produce eventually different profile functions.
**Formalization:** Both the outer profile and its inner truncation values are actual function graphs. -/
noncomputable def silverProfile (l K h : V) : V :=
  graph l (fun i => silverTruncation l K h i)

/-- **Source:** Jech, Chapter 8, profile coordinates, p.97.
**Statement:** A profile value is exactly the truncation at that coordinate.
**Proof:** Evaluate the outer graph.
**Formalization:** Keeps the two levels of internal function evaluation explicit. -/
theorem silverProfile_value {l K h i : V} (hi : i ∈ˢ l) :
    value (silverProfile l K h) i = silverTruncation l K h i := value_graph_on l _ hi

/-- **Source:** Jech, Chapter 8, product of truncated-function spaces, pp.97–98.
**Definition:** The profile-fibre family assigns each coordinate its padded-base full-domain function set.
**Rationale:** This is the actual product into which all profiles map.
**Formalization:** It is an internal family graph, with only the zero initial-coordinate boundary padded. -/
noncomputable def silverProfileFibres (l K : V) : V :=
  graph l (fun i => functionSet l (binUnion (value K i) (sing empty)))

/-- **Source:** Jech, Chapter 8, inclusion of the profile family in its product, p.97.
**Statement:** Every profile belongs to the stated internal indexed product.
**Proof:** Each coordinate truncation has the proved full-domain function certificate.
**Formalization:** Verifies all graph and fibre conditions of product membership. -/
theorem silverProfile_mem_product (l K h : V) :
    silverProfile l K h ∈ˢ indexedProduct l (silverProfileFibres l K) := by
  apply graph_mem_indexedProduct
  intro i hi
  rw [show value (silverProfileFibres l K) i = functionSet l (binUnion (value K i) (sing empty))
    from value_graph_on l _ hi]
  exact mem_functionSet.mpr (silverTruncation_function l K h i)

/-- **Source:** Jech, Chapter 8, almost disjointness of profiles, p.97.
**Statement:** Distinct functions into the target of a normal cofinal cardinal sequence have eventually different truncation profiles.
**Proof:** Find a distinguishing argument and a sequence coordinate above both values; every later truncation still distinguishes that argument.
**Formalization:** Proves the exact eventual-disagreement predicate with an actual bound in the domain. -/
theorem silverProfiles_eventuallyDifferent {l K k h g : V}
    (hK : IsNormalCardinalSequence K l k) (hk : IsOrdinal k)
    (hh : IsFunctionFrom h l k) (hg : IsFunctionFrom g l k) (hne : h ≠ g) :
    IsEventuallyDifferentOn l (silverProfile l K h) (silverProfile l K g) := by
  have hex : ∃ x, x ∈ˢ l ∧ value h x ≠ value g x := by
    apply Classical.byContradiction
    intro hn
    apply hne
    apply function_ext hh.1 hg.1 (hh.2.1.trans hg.2.1.symm)
    intro x hx
    have hxl := hh.2.1 ▸ hx
    exact Classical.byContradiction (fun he => hn ⟨x, hxl, he⟩)
  obtain ⟨x, hx, hneq⟩ := hex
  obtain ⟨a, ha, hha, hga⟩ := hK.above_two hk (function_value_mem hh hx) (function_value_mem hg hx)
  refine ⟨a, ha, ?_⟩
  intro i hi hai he
  have hhKi := hK.mono ha hi hai _ hha
  have hgKi := hK.mono ha hi hai _ hga
  rw [silverProfile_value hi, silverProfile_value hi] at he
  have hvalues := congrArg (fun f => value f x) he
  rw [silverTruncation_value hx, silverTruncation_value hx,
    ite_eq_left hhKi, ite_eq_left hgKi] at hvalues
  exact hneq hvalues

/-- **Source:** Jech, Chapter 8, injectivity of h mapped to f-h, pp.97–98.
**Statement:** Equal profiles of functions with the specified common domain and target imply equal original functions.
**Proof:** Unequal originals would have eventually different profiles, contradicting equality at the obtained bound itself.
**Formalization:** Establishes recovery for the full internal function graphs. -/
theorem silverProfile_injective {l K k h g : V}
    (hK : IsNormalCardinalSequence K l k) (hk : IsOrdinal k)
    (hh : IsFunctionFrom h l k) (hg : IsFunctionFrom g l k)
    (he : silverProfile l K h = silverProfile l K g) : h = g := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨a, ha, hd⟩ := silverProfiles_eventuallyDifferent hK hk hh hg hne
  exact hd a ha (Subset.refl a) (congrArg (fun f => value f a) he)

/-- **Source:** Jech, Chapter 8, the almost disjoint family F in the proof of Lemma 8.14, p.97.
**Definition:** The profile family is the image of the actual target function space under the profile map.
**Rationale:** This is the family to which the successor product bound will be applied.
**Formalization:** Replacement forms a set of actual function graphs. -/
noncomputable def silverProfileFamily (l K k : V) : V :=
  image (silverProfile l K) (functionSet l k)

/-- **Source:** Jech, Chapter 8, product inclusion for the constructed family, p.97.
**Statement:** The entire profile family is included in the actual product of profile fibres.
**Proof:** Unpack its image witness and use the individual profile typing theorem.
**Formalization:** Gives the precise carrier inclusion required by Lemma 8.15. -/
theorem silverProfileFamily_subset_product (l K k : V) :
    silverProfileFamily l K k ⊆ˢ indexedProduct l (silverProfileFibres l K) := by
  intro f hf
  obtain ⟨h, _, rfl⟩ := mem_image.mp hf
  exact silverProfile_mem_product l K h

/-- **Source:** Jech, Chapter 8, almost disjoint constructed family, p.97.
**Statement:** The actual family of profiles is eventually different.
**Proof:** Distinct profiles come from distinct originals; apply the proved two-function eventual-disagreement theorem.
**Formalization:** All original witnesses belong to the internal function space. -/
theorem silverProfileFamily_eventuallyDifferent {l K k : V}
    (hK : IsNormalCardinalSequence K l k) (hk : IsOrdinal k) :
    IsEventuallyDifferentFamily l (silverProfileFamily l K k) := by
  intro f hf g hg hne
  obtain ⟨h, hh, rfl⟩ := mem_image.mp hf
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
  exact silverProfiles_eventuallyDifferent hK hk (mem_functionSet.mp hh) (mem_functionSet.mp ht)
    (fun he => hne (congrArg (silverProfile l K) he))

/-- **Source:** Jech, Chapter 8, preservation of full-power cardinality by profiles, pp.97–98.
**Statement:** The original function space and its profile family are equinumerous.
**Proof:** The profile assignment is injective by recovery and is onto its image by construction.
**Formalization:** Supplies an actual internal bijection graph, not only a cardinal estimate. -/
theorem silverProfileFamily_equinumerous {l K k : V}
    (hK : IsNormalCardinalSequence K l k) (hk : IsOrdinal k) :
    EquinumerousSets (functionSet l k) (silverProfileFamily l K k) := by
  refine ⟨graph (functionSet l k) (silverProfile l K), graph_isBijectionFrom
    (fun h hh => mem_image.mpr ⟨h, hh, rfl⟩) ?_ ?_⟩
  · intro h g hh hg he
    exact silverProfile_injective hK hk (mem_functionSet.mp hh) (mem_functionSet.mp hg) he
  · intro f hf
    obtain ⟨h, hh, he⟩ := mem_image.mp hf
    exact ⟨h, hh, he.symm⟩

/-!
## The power bound once the good coordinates are known

Suppose stationarily many positive coordinates satisfy
$\kappa_i^\lambda=\kappa_i^+$. At those coordinates the
profile fibre has exactly that successor cardinality. Lemma 8.15
bounds the profile family by $\kappa^+$, and its actual
bijection with ${}^\lambda\kappa$ gives
$\kappa^\lambda\leq\kappa^+$.

The remaining step of Lemma 8.14 is to obtain these good
coordinates from the source's local gimel equalities. That step
uses a club of power-closure points and is proved separately.
-/

/-- **Source:** Jech, Chapter 8, stationary power coordinates in the proof of Lemma 8.14, pp.97–98.
**Definition:** A good profile coordinate is positive and its cardinal power at the common domain equals its successor cardinal.
**Rationale:** These are exactly the coordinates where Lemma 8.15 bounds the profile fibre.
**Formalization:** Positivity makes the harmless zero padding disappear; no change is made to the prescribed exponent. -/
noncomputable def silverPowerCoordinates (hAC : AxiomOfChoice V) (l K : V) : V :=
  sep l (fun i => value K i ≠ empty ∧
    cardinalPow hAC (value K i) l = cardinalSuccessor (value K i))

/-- **Source:** Jech, Chapter 8, deduction of the full-power upper bound from Lemma 8.15, pp.97–98.
**Statement:** Stationarily many successor-power coordinates along the normal sequence imply that the full target power is at most the target successor.
**Proof:** Type the actual profile family, prove it eventually different and equinumerous with the original function space, identify its good fibre bounds, and apply the general Lemma 8.15.
**Formalization:** Covers a possible zero initial sequence value through explicit padding and removes the padding exactly at positive good coordinates. -/
theorem silver_power_le_successor (hAC : AxiomOfChoice V) {l K k : V}
    (hl : IsRegularCardinal l) (hu : (omega : V) ∈ˢ l)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hK : IsNormalCardinalSequence K l k)
    (hp : ∀ i, i ∈ˢ l → cardinalPow hAC (value K i) l ∈ˢ k)
    (hgood : IsStationary l (silverPowerCoordinates hAC l K)) :
    cardinalPow hAC k l ⊆ˢ cardinalSuccessor k := by
  have hs : IsStationary l (successorCoordinateBoundSet l (silverProfileFibres l K) K) := by
    apply hgood.mono ?_ sep_subset
    intro i hi
    have hd := mem_sep.mp hi
    refine mem_successorCoordinateBoundSet.mpr ⟨hd.1, ?_⟩
    have hz : (empty : V) ∈ˢ value K i := (hK.cardinal i hd.1).ordinal.zero_mem_iff.mpr hd.2.1
    have hpad : binUnion (value K i) (sing empty) = value K i := by
      apply ext
      intro x
      rw [mem_binUnion, mem_sing]
      exact ⟨fun h => h.elim id (fun he => he.symm ▸ hz), Or.inl⟩
    rw [show value (silverProfileFibres l K) i = functionSet l (binUnion (value K i) (sing empty))
      from value_graph_on l _ hd.1, hpad]
    have he : cardinality hAC (functionSet l (value K i)) = cardinalSuccessor (value K i) := hd.2.2
    rw [← he]
    exact (cardinality_equinumerous hAC (functionSet l (value K i))).cardinalLE
  have hbound := lemma_8_15_general hAC hl hu hk hω hK hp
    (silverProfileFamily_subset_product l K k) (silverProfileFamily_eventuallyDifferent hK hk.ordinal) hs
  have hfunctions := (silverProfileFamily_equinumerous hK hk.ordinal).cardinalLE.trans hbound
  have hcard := (cardinality_le_iff hAC).mpr hfunctions
  rwa [cardinality_of_cardinal hAC (cardinalSuccessor_isCardinal k)] at hcard

end Jech.Chapter08
