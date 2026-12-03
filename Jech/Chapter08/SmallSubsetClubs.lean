import Jech.Chapter07.CompleteFilterExamples

/-!
# Clubs on spaces of small subsets

## Definition 8.21: replace ordinal size by inclusion

Fix a regular uncountable cardinal $\kappa$ and a set $A$ of
cardinality at least $\kappa$. We now work on

$$P_\kappa(A)=\{x\subseteq A:|x|<\kappa\}.$$

This is the same internal small-subset family constructed in
Chapter 5. Its points are sets, ordered by inclusion. A family
$U\subseteq P_\kappa(A)$ is **unbounded** if every small
set is contained in some member of $U$. Thus unboundedness
means that any prescribed small collection of elements of $A$
can be retained while moving to a member of the family.

A family is **closed** if it contains the union of every
nonempty increasing ordinal-indexed chain of its members whose
length is below $\kappa$. The union still belongs to
$P_\kappa(A)$ by regularity. Inclusions may be equalities,
so constant chains are allowed. The nonempty qualification is
necessary: applying closure to the empty chain would force
every club to contain the empty set, contrary to the cone
examples below.

A **club** is closed and unbounded. A **stationary** family
meets every club. The **club filter** consists of families
containing a club. Its filter and completeness axioms will be
proved next, after proving intersections of clubs remain club.

### Why chain unions remain small

Chapter 7 already proved that the subsets of $A$ of size below
$\kappa$ form a $\kappa$-complete ideal. A chain of length
$\alpha<\kappa$ has a range of cardinality at most
$|\alpha|<\kappa$. Applying that ideal's union closure gives
the required small union. This observation is about the actual
range of the chain graph, including possible repeated values.

<details class="proof" markdown="1">
<summary>The carrier and elementary closure laws</summary>

The chain graph maps its ordinal domain onto its range. Choose
the least ordinal preimage to inject the range into the domain,
and use the initiality of $\kappa$ to obtain the strict size
bound. The previously proved small-family union theorem then
applies. Binary intersections of closed families are closed
because the same chain is a chain in either family.

The whole small-subset space is club: the union lemma gives
closedness, and a point contains itself. Every club is inhabited
by applying unboundedness to the empty point. Consequently a
stationary family is inhabited as well.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, increasing chains in Definition 8.21, p.100.
**Definition:** The values of a graph increase by inclusion along its ordinal domain.
**Rationale:** This is the inclusion analogue of a nondecreasing ordinal sequence.
**Formalization:** Functionality, domain and range are imposed separately in the chain-closure statement. -/
def IsInclusionIncreasing (f a : V) : Prop :=
  ∀ i, i ∈ˢ a → ∀ j, j ∈ˢ a → i ∈ˢ j → value f i ⊆ˢ value f j

/-- **Source:** Jech, Chapter 8, closed families in Definition 8.21, p.100.
**Definition:** A small-subset family is closed when it contains the union of every nonempty increasing ordinal chain of its members with length below k.
**Rationale:** Unions replace limits in the inclusion order.
**Formalization:** Uses the existing Chapter 5 carrier, an actual chain graph, and the exact union of its range; the empty-chain boundary is excluded explicitly. -/
structure IsClosedOnSmallSubsets (hAC : AxiomOfChoice V) (k A C : V) : Prop where
  subset : C ⊆ˢ smallCardinalSubsets hAC A k
  chain_union : ∀ {a f : V}, IsOrdinal a → a ≠ empty → a ∈ˢ k →
    IsFunctionFrom f a C → IsInclusionIncreasing f a → sequenceSup f ∈ˢ C

/-- **Source:** Jech, Chapter 8, unbounded families in Definition 8.21, p.100.
**Definition:** A family is unbounded if every small subset of A is included in some member of the family.
**Rationale:** This expresses cofinality in the inclusion order.
**Formalization:** The family and the extensions both stay in the canonical small-subset carrier. -/
def IsUnboundedOnSmallSubsets (hAC : AxiomOfChoice V) (k A U : V) : Prop :=
  U ⊆ˢ smallCardinalSubsets hAC A k ∧
    ∀ x, x ∈ˢ smallCardinalSubsets hAC A k → ∃ y, y ∈ˢ U ∧ x ⊆ˢ y

/-- **Source:** Jech, Chapter 8, clubs in Definition 8.21, p.100.
**Definition:** A club on the small-subset space is a closed family with an extension above every point.
**Rationale:** Combines the two preceding inclusion-order properties.
**Formalization:** Closedness carries the exact carrier bound, and unboundedness produces an internal set witness. -/
structure IsClubOnSmallSubsets (hAC : AxiomOfChoice V) (k A C : V) : Prop
    extends IsClosedOnSmallSubsets hAC k A C where
  unbounded : ∀ x, x ∈ˢ smallCardinalSubsets hAC A k → ∃ y, y ∈ˢ C ∧ x ⊆ˢ y

/-- **Source:** Jech, Chapter 8, stationary families in Definition 8.21, p.100.
**Definition:** A stationary family is a small-subset family meeting every club on that space.
**Rationale:** Extends the ordinal club-meeting definition without changing what counts as a point of the space.
**Formalization:** A meeting is witnessed by an actual member of the two internal families. -/
structure IsStationaryOnSmallSubsets (hAC : AxiomOfChoice V) (k A S : V) : Prop where
  subset : S ⊆ˢ smallCardinalSubsets hAC A k
  meets : ∀ C, IsClubOnSmallSubsets hAC k A C → ∃ x, x ∈ˢ S ∧ x ∈ˢ C

/-- **Source:** Jech, Chapter 8, club filter in Definition 8.21, p.100.
**Definition:** The club-filter carrier consists of subfamilies of the small-subset space that contain a club.
**Rationale:** The later intersection theorem will verify that this upward closure is a proper filter.
**Formalization:** Separation within the power set forms an actual internal family of families. -/
noncomputable def smallSubsetClubFilter (hAC : AxiomOfChoice V) (k A : V) : V :=
  sep (power (smallCardinalSubsets hAC A k))
    (fun X => ∃ C, IsClubOnSmallSubsets hAC k A C ∧ C ⊆ˢ X)

/-- **Source:** Jech, Chapter 8, club-filter membership in Definition 8.21, p.100.
**Statement:** Club-filter membership is exactly the ambient family bound and the existence of an included club.
**Proof:** Expand Separation and power-set membership.
**Formalization:** Gives the actual club witness for subsequent filter proofs. -/
theorem mem_smallSubsetClubFilter (hAC : AxiomOfChoice V) {k A X : V} :
    X ∈ˢ smallSubsetClubFilter hAC k A ↔ X ⊆ˢ smallCardinalSubsets hAC A k ∧
      ∃ C, IsClubOnSmallSubsets hAC k A C ∧ C ⊆ˢ X := by
  rw [smallSubsetClubFilter, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 8, unboundedness component of a club, p.100.
**Statement:** A club is unbounded on the small-subset space.
**Proof:** Combine its inherited carrier bound with its extension field.
**Formalization:** Connects the bundled club structure to the separate source predicate. -/
theorem IsClubOnSmallSubsets.toUnbounded {hAC : AxiomOfChoice V} {k A C : V}
    (hC : IsClubOnSmallSubsets hAC k A C) : IsUnboundedOnSmallSubsets hAC k A C :=
  ⟨hC.subset, hC.unbounded⟩

/-- **Source:** Jech, Chapter 8, regularity and small unions in Definition 8.21, p.100.
**Statement:** The union of a family of fewer than k small subsets of A is a small subset of A.
**Proof:** Apply the already proved k-completeness of the small-subset ideal.
**Formalization:** Reuses the exact Chapter 5 carrier and Chapter 7 closure theorem, including the empty-family boundary. -/
theorem smallSubsets_smallUnion_mem (hAC : AxiomOfChoice V) {k A H : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A)
    (hH : H ⊆ˢ smallCardinalSubsets hAC A k) (hsmall : CardinalLT H k) :
    sUnion H ∈ˢ smallCardinalSubsets hAC A k :=
  (smallCardinalSubsets_kappaComplete hAC hk hlarge).small_union_mem hH hsmall

/-- **Source:** Jech, Chapter 8, chain-size bound in Definition 8.21, p.100.
**Statement:** A function with ordinal domain below an initial cardinal has range smaller than that cardinal.
**Proof:** The graph is onto its range, whose least-preimage section injects it into the smaller ordinal domain; initiality gives the strict cardinal bound.
**Formalization:** Does not silently identify the ordinal length with its cardinal representative. -/
theorem smallSubsets_chain_range_small {k a f C : V} (hk : IsCardinal k)
    (ha : IsOrdinal a) (hak : a ∈ˢ k) (hf : IsFunctionFrom f a C) : CardinalLT (ran f) k := by
  have hR : CardinalLE (ran f) a := cardinalLE_of_ordinal_surjection ha
    ⟨⟨hf.1, hf.2.1, Subset.refl _⟩, rfl⟩
  have hakCard : CardinalLT a k :=
    ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem hak), fun he => hk.2 a hak he.symm⟩
  exact cardinalLT_iff.mpr ⟨hR.trans hakCard.1,
    fun h => (cardinalLT_iff.mp hakCard).2 (h.trans hR)⟩

/-- **Source:** Jech, Chapter 8, ambient membership of chain unions, p.100.
**Statement:** The union of a small ordinal-indexed sequence of small subsets is still in the small-subset space.
**Proof:** Its range is a small family, so apply small-family union closure.
**Formalization:** Monotonicity and nonempty length are unnecessary for this carrier fact. -/
theorem smallSubsets_sequenceUnion_mem (hAC : AxiomOfChoice V) {k A a f : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (ha : IsOrdinal a) (hak : a ∈ˢ k)
    (hf : IsFunctionFrom f a (smallCardinalSubsets hAC A k)) :
    sequenceSup f ∈ˢ smallCardinalSubsets hAC A k :=
  smallSubsets_smallUnion_mem hAC hk hlarge hf.2.2 (smallSubsets_chain_range_small hk.1 ha hak hf)

/-- **Source:** Jech, Chapter 8, elementary closed-family laws, p.101.
**Statement:** The intersection of two closed small-subset families is closed.
**Proof:** Any chain in the intersection is a chain in each factor, so its union belongs to both.
**Formalization:** Reuses the same actual chain graph for both closure applications. -/
theorem IsClosedOnSmallSubsets.inter {hAC : AxiomOfChoice V} {k A C D : V}
    (hC : IsClosedOnSmallSubsets hAC k A C) (hD : IsClosedOnSmallSubsets hAC k A D) :
    IsClosedOnSmallSubsets hAC k A (Jech.Chapter01.inter C D) := by
  refine ⟨Subset.trans (inter_subset_left _ _) hC.subset, ?_⟩
  intro a f ha han hak hf hmono
  have hfC : IsFunctionFrom f a C := ⟨hf.1, hf.2.1, fun x hx => (mem_inter.mp (hf.2.2 x hx)).1⟩
  have hfD : IsFunctionFrom f a D := ⟨hf.1, hf.2.1, fun x hx => (mem_inter.mp (hf.2.2 x hx)).2⟩
  exact mem_inter.mpr ⟨hC.chain_union ha han hak hfC hmono, hD.chain_union ha han hak hfD hmono⟩

/-- **Source:** Jech, Chapter 8, whole-space club, pp.100–101.
**Statement:** The entire small-subset space is a club on itself.
**Proof:** Regularity keeps all small chain unions in the carrier, and each point is its own extension.
**Formalization:** Uses the original cardinality-at-least-k context through the small-subset ideal theorem. -/
theorem smallSubsets_whole_isClub (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) :
    IsClubOnSmallSubsets hAC k A (smallCardinalSubsets hAC A k) := by
  refine ⟨⟨Subset.refl _, ?_⟩, fun x hx => ⟨x, hx, Subset.refl _⟩⟩
  intro a f ha _ hak hf _
  exact smallSubsets_sequenceUnion_mem hAC hk hlarge ha hak hf

/-- **Source:** Jech, Chapter 8, nonemptiness of unbounded small-subset families, p.100.
**Statement:** Every club on the small-subset space is inhabited.
**Proof:** Extend its empty point into the club.
**Formalization:** The empty set is a point of the space, distinct from the empty family of points. -/
theorem IsClubOnSmallSubsets.inhabited {hAC : AxiomOfChoice V} {k A C : V}
    (hC : IsClubOnSmallSubsets hAC k A C) (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) :
    ∃ x, x ∈ˢ C := by
  obtain ⟨x, hx, _⟩ := hC.unbounded empty (smallCardinalSubsets_kappaComplete hAC hk hlarge).empty_mem
  exact ⟨x, hx⟩

/-- **Source:** Jech, Chapter 8, stationarity consequences on the small-subset space, p.100.
**Statement:** Every stationary family is inhabited.
**Proof:** Meet the whole-space club.
**Formalization:** Produces an actual small subset as a member of the stationary family. -/
theorem IsStationaryOnSmallSubsets.inhabited {hAC : AxiomOfChoice V} {k A S : V}
    (hS : IsStationaryOnSmallSubsets hAC k A S) (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) :
    ∃ x, x ∈ˢ S := by
  obtain ⟨x, hx, _⟩ := hS.meets _ (smallSubsets_whole_isClub hAC hk hlarge)
  exact ⟨x, hx⟩

/-- **Source:** Jech, Chapter 8, monotonicity of generalized stationarity, p.100.
**Statement:** A family containing a stationary family is stationary, provided it remains in the small-subset space.
**Proof:** Keep the same club-meeting witnesses.
**Formalization:** Separates the required carrier bound from upward preservation. -/
theorem IsStationaryOnSmallSubsets.mono {hAC : AxiomOfChoice V} {k A S T : V}
    (hS : IsStationaryOnSmallSubsets hAC k A S) (hST : S ⊆ˢ T)
    (hT : T ⊆ˢ smallCardinalSubsets hAC A k) : IsStationaryOnSmallSubsets hAC k A T := by
  refine ⟨hT, ?_⟩
  intro C hC
  obtain ⟨x, hx, hxC⟩ := hS.meets C hC
  exact ⟨x, hST x hx, hxC⟩

/-- **Source:** Jech, Chapter 8, failure of generalized stationarity, pp.100–101.
**Statement:** A carrier subfamily is nonstationary exactly when an actual club avoids it.
**Proof:** Negate the club-meeting quantifiers and retain the family bound.
**Formalization:** The avoiding club is available for the later filter and pressing-down proofs. -/
theorem smallSubsets_nonstationary_iff_avoidingClub (hAC : AxiomOfChoice V) {k A S : V}
    (hS : S ⊆ˢ smallCardinalSubsets hAC A k) :
    ¬ IsStationaryOnSmallSubsets hAC k A S ↔
      ∃ C, IsClubOnSmallSubsets hAC k A C ∧ ∀ x, x ∈ˢ S → ¬ x ∈ˢ C := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hnone
    apply hn
    refine ⟨hS, ?_⟩
    intro C hC
    apply Classical.byContradiction
    intro hnot
    exact hnone ⟨C, hC, fun x hx hxC => hnot ⟨x, hx, hxC⟩⟩
  · rintro ⟨C, hC, hav⟩ hstat
    obtain ⟨x, hxS, hxC⟩ := hstat.meets C hC
    exact hav x hxS hxC

/-!
## Exercise 8.15: cones are club

**Statement.** For every $a\in P_\kappa(A)$, the family
$\{x\in P_\kappa(A):a\subseteq x\}$ is closed unbounded.

These **cones** are the basic examples of clubs. They say that
the requirement to contain a prescribed small set is compatible
both with extending any starting point and with taking
nonempty increasing unions.

<details class="proof" markdown="1">
<summary>Solution</summary>

Given a starting point $x$, the union $a\cup x$ is still
small and lies in the cone. For closedness, every value of a
nonempty chain contains $a$, hence its union contains $a$.
The union remains small by regularity. If $a$ is nonempty,
the cone does not contain the empty point, illustrating why
the closure definition excludes the empty chain.

</details>
-/

/-- **Source:** Jech, Chapter 8, Exercise 8.15, p.104.
**Definition:** The cone above a set consists of the small subsets which contain that set.
**Rationale:** It imposes a fixed small collection of membership requirements.
**Formalization:** The cone is an actual separated subfamily of the existing small-subset carrier. -/
noncomputable def smallSubsetCone (hAC : AxiomOfChoice V) (k A a : V) : V :=
  sep (smallCardinalSubsets hAC A k) (fun x => a ⊆ˢ x)

/-- **Source:** Jech, Chapter 8, cone membership in Exercise 8.15, p.104.
**Statement:** Cone membership is exactly small-subset membership and inclusion of the prescribed set.
**Proof:** Expand Separation.
**Formalization:** Retains the actual carrier condition. -/
theorem mem_smallSubsetCone (hAC : AxiomOfChoice V) {k A a x : V} :
    x ∈ˢ smallSubsetCone hAC k A a ↔ x ∈ˢ smallCardinalSubsets hAC A k ∧ a ⊆ˢ x := mem_sep

/-- **Source:** Jech, Chapter 8, complete Exercise 8.15, p.104.
**Statement:** The cone above every small subset is a club.
**Proof:** Binary union extends any point into the cone; a nonempty chain union retains the prescribed set and is small by regularity.
**Formalization:** Uses the explicit small-subset ideal to justify both union bounds. -/
theorem exercise_8_15 (hAC : AxiomOfChoice V) {k A a : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (ha : a ∈ˢ smallCardinalSubsets hAC A k) :
    IsClubOnSmallSubsets hAC k A (smallSubsetCone hAC k A a) := by
  have hI := smallCardinalSubsets_kappaComplete hAC hk hlarge
  refine ⟨⟨sep_subset, ?_⟩, ?_⟩
  · intro b f hb hbn hbk hf _
    have hfP : IsFunctionFrom f b (smallCardinalSubsets hAC A k) :=
      ⟨hf.1, hf.2.1, fun x hx => ((mem_smallSubsetCone hAC).mp (hf.2.2 x hx)).1⟩
    refine (mem_smallSubsetCone hAC).mpr ⟨smallSubsets_sequenceUnion_mem hAC hk hlarge hb hbk hfP, ?_⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hbn
    have hai := ((mem_smallSubsetCone hAC).mp (function_value_mem hf hi)).2
    exact Subset.trans hai (value_subset_sequenceSup hf.1 (hf.2.1.symm ▸ hi))
  · intro x hx
    exact ⟨binUnion a x, (mem_smallSubsetCone hAC).mpr
      ⟨hI.union_mem ha hx, subset_binUnion_left _ _⟩, subset_binUnion_right _ _⟩

/-- **Source:** Jech, Chapter 8, point-membership cones used in normality, p.104.
**Statement:** For each element of A, the family of small subsets containing it is club.
**Proof:** Apply the cone theorem to its small singleton.
**Formalization:** This is the fineness requirement later imposed on normal filters. -/
theorem smallSubset_singletonCone_isClub (hAC : AxiomOfChoice V) {k A a : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (ha : a ∈ˢ A) :
    IsClubOnSmallSubsets hAC k A (smallSubsetCone hAC k A (sing a)) :=
  exercise_8_15 hAC hk hlarge (singleton_mem_smallCardinalSubsets hAC hk ha)

end Jech.Chapter08
