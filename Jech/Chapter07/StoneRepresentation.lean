import Jech.Chapter07.BooleanPrimeQuotients
import Jech.Chapter07.BooleanIsomorphisms

/-!
# Stone's representation by sets of ultrafilters

## Turning algebra elements into subsets

**Theorem 7.11 (Stone).** Every Boolean algebra is isomorphic to
an algebra of sets, using the Prime Ideal Theorem. In the present
development that existence principle is available under the
explicit AC premise of the preceding theorem.

The construction explains what the representing points are. Let
$S$ be the set of all ultrafilters on $B$, as in (7.20), and put

$$X_x=\{U\in S:x\in U\}\qquad(x\in B).$$

The representing algebra is the family $\{X_x:x\in B\}$ of
(7.21). All three collections are actual sets: $S$ is separated
from $\mathcal P(B)$, each $X_x$ is separated from $S$, and the
representing family is the Replacement image of $B$.

Ultrafilters obey the required truth rules. A meet belongs to an
ultrafilter exactly when both operands do; a join belongs exactly
when at least one does; a complement belongs exactly when its
original does not. Therefore

$$X_{x\cdot y}=X_x\cap X_y,\qquad X_{x+y}=X_x\cup X_y,
  \qquad X_{-x}=S\setminus X_x.$$

Also $X_0$ is empty and $X_1=S$. Thus the map preserves all
Boolean operations. The remaining issue is whether distinct
algebra elements remain distinct sets.

### Ultrafilters distinguish the elements

If $x\not\le y$, the difference $x-y$ is nonzero. An ultrafilter
containing that difference contains $x$ and omits $y$. Hence
$X_x\not\subseteq X_y$. Together with the easy forward order
preservation, this proves

$$X_x\subseteq X_y\quad\Longleftrightarrow\quad x\le y.$$

Antisymmetry now gives injectivity. Surjectivity onto the image
family is built into its definition, so the actual graph
$x\mapsto X_x$ is the required Boolean isomorphism.

<details class="proof" markdown="1">
<summary>Proof of Theorem 7.11</summary>

The membership characterizations of filters and ultrafilters
prove each displayed set equality point by point. Their image
family consequently contains the whole point carrier and is
closed under union and complement, so it is an algebra of sets.
An ultrafilter exists because the nonzero unit lies in a proper
principal filter, which has an ultrafilter extension. Thus the
point carrier is nonempty and its set algebra is nontrivial.

Order preservation follows from upward filter closure. For the
converse use the ultrafilter separating any failed comparison,
as proved immediately before this construction. Equality of two
representing sets gives both order comparisons and hence equality
of their source elements. The graph has domain exactly $B$ and
range exactly the representing family; operation preservation
therefore supplies a genuine internal bijective homomorphism.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, Stone point carrier (7.20), p.81.
**Definition:** The set of all Boolean ultrafilters on B.
**Rationale:** These are the representing points in Stone's construction.
**Formalization:** Separation from power B forms an actual carrier in V. -/
noncomputable def booleanUltrafilterSet (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  sep (power B) (fun U => IsBooleanUltrafilter hB U)

/-- **Source:** Jech, Chapter 7, membership in (7.20), p.81.
**Statement:** A set is a Stone point exactly when it is a Boolean ultrafilter.
**Proof:** The ultrafilter carrier bound supplies power-set membership.
**Formalization:** Gives the precise predicate of the internal separated carrier. -/
theorem mem_booleanUltrafilterSet {hB : IsBooleanAlgebraOn B zero one join meet neg} {U : V} :
    U ∈ˢ booleanUltrafilterSet hB ↔ IsBooleanUltrafilter hB U :=
  ⟨fun h => (mem_sep.mp h).2,
    fun h => mem_sep.mpr ⟨mem_power.mpr h.subset, h⟩⟩

/-- **Source:** Jech, Chapter 7, representing subsets before (7.21), p.81.
**Definition:** The representing set of x consists of the ultrafilters containing x.
**Rationale:** It translates each algebra element into a subset of the Stone point carrier.
**Formalization:** Uses bounded Separation, with no enumeration of ultrafilters. -/
noncomputable def stoneSet (hB : IsBooleanAlgebraOn B zero one join meet neg) (x : V) : V :=
  sep (booleanUltrafilterSet hB) (fun U => x ∈ˢ U)

/-- **Source:** Jech, Chapter 7, representing-set membership, p.81.
**Statement:** A point belongs to the representing set of x exactly
when it is an ultrafilter containing x.
**Proof:** Unpack the two Separation predicates.
**Formalization:** This is the bridge for all operation equalities. -/
theorem mem_stoneSet {hB : IsBooleanAlgebraOn B zero one join meet neg} {U x : V} :
    U ∈ˢ stoneSet hB x ↔ IsBooleanUltrafilter hB U ∧ x ∈ˢ U := by
  rw [stoneSet, mem_sep, mem_booleanUltrafilterSet]

/-- **Source:** Jech, Chapter 7, representing field (7.21), p.81.
**Definition:** The family of representing subsets of all members of B.
**Rationale:** This will be the algebra of sets isomorphic to B.
**Formalization:** Replacement forms its actual internal image family. -/
noncomputable def stoneAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  image (stoneSet hB) B

/-- **Source:** Jech, Chapter 7, Stone representation map, p.81.
**Definition:** The graph sending each member of B to its representing set.
**Rationale:** Supplies the actual isomorphism witness.
**Formalization:** Its domain is exactly B by the graph construction. -/
noncomputable def stoneMap (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  graph B (stoneSet hB)

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, constant preservation in Theorem 7.11, p.81.
**Statement:** Zero represents the empty set and one represents the whole Stone carrier.
**Proof:** Proper ultrafilters omit zero and contain one.
**Formalization:** These are exact equalities of internal sets. -/
theorem stoneSet_constants (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    stoneSet hB zero = empty ∧ stoneSet hB one = booleanUltrafilterSet hB := by
  constructor
  · apply eq_empty
    intro U hU
    have h := mem_stoneSet.mp hU
    exact h.1.zero_not_mem h.2
  · apply ext
    intro U
    rw [mem_stoneSet, mem_booleanUltrafilterSet]
    exact ⟨And.left, fun h => ⟨h, h.one_mem⟩⟩

/-- **Source:** Jech, Chapter 7, meet preservation in Theorem 7.11, p.81.
**Statement:** The representing set of a meet is the intersection of the representing sets.
**Proof:** A proper filter contains a meet exactly when it contains both operands.
**Formalization:** Proves equality by membership in the actual Stone carrier. -/
theorem stoneSet_meet {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    stoneSet hB (meet x y) = inter (stoneSet hB x) (stoneSet hB y) := by
  apply ext
  intro U
  rw [mem_stoneSet, mem_inter, mem_stoneSet, mem_stoneSet]
  constructor
  · rintro ⟨hU, hm⟩
    have h := (hU.toIsBooleanFilter.meet_mem_iff hx hy).mp hm
    exact ⟨⟨hU, h.1⟩, ⟨hU, h.2⟩⟩
  · rintro ⟨⟨hU, hxU⟩, _, hyU⟩
    exact ⟨hU, hU.meet_mem hxU hyU⟩

/-- **Source:** Jech, Chapter 7, join preservation in Theorem 7.11, p.81.
**Statement:** The representing set of a join is the union of the representing sets.
**Proof:** The ultrafilter join decision is exactly union membership.
**Formalization:** Both operands are explicitly in the source carrier. -/
theorem stoneSet_join {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    stoneSet hB (join x y) = binUnion (stoneSet hB x) (stoneSet hB y) := by
  apply ext
  intro U
  rw [mem_stoneSet, mem_binUnion, mem_stoneSet, mem_stoneSet]
  constructor
  · rintro ⟨hU, hj⟩
    exact ((hU.join_mem_iff hx hy).mp hj).elim
      (fun hxU => Or.inl ⟨hU, hxU⟩) (fun hyU => Or.inr ⟨hU, hyU⟩)
  · intro h
    rcases h with ⟨hU, hxU⟩ | ⟨hU, hyU⟩
    · exact ⟨hU, (hU.join_mem_iff hx hy).mpr (Or.inl hxU)⟩
    · exact ⟨hU, (hU.join_mem_iff hx hy).mpr (Or.inr hyU)⟩

/-- **Source:** Jech, Chapter 7, complement preservation in Theorem 7.11, p.81.
**Statement:** The representing set of a complement is the relative complement
of the original representing set.
**Proof:** An ultrafilter contains the complement exactly when it omits the original.
**Formalization:** The complement is taken in the actual set of ultrafilters. -/
theorem stoneSet_neg {x : V} (hx : x ∈ˢ B) :
    stoneSet hB (neg x) = diff (booleanUltrafilterSet hB) (stoneSet hB x) := by
  apply ext
  intro U
  rw [mem_stoneSet, mem_diff, mem_booleanUltrafilterSet, mem_stoneSet]
  constructor
  · rintro ⟨hU, hn⟩
    exact ⟨hU, fun h => (hU.not_mem_iff_neg hx).mpr hn h.2⟩
  · rintro ⟨hU, hn⟩
    exact ⟨hU, (hU.not_mem_iff_neg hx).mp (fun hxU => hn ⟨hU, hxU⟩)⟩

/-- **Source:** Jech, Chapter 7, the field of sets in Theorem 7.11, p.81.
**Statement:** The actual family of representing sets is an algebra of subsets
of the actual ultrafilter carrier.
**Proof:** The proved constant, join and complement equations give each closure law.
**Formalization:** The set-algebra interface is the one used in Chapter 4. -/
theorem stoneAlgebra_isSetAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsSetAlgebra (stoneAlgebra hB) (booleanUltrafilterSet hB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨x, _, rfl⟩ := mem_image.mp hX
    exact mem_power.mpr sep_subset
  · exact mem_image.mpr ⟨one, hB.one_mem, (stoneSet_constants hB).2.symm⟩
  · intro X Y hX hY
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    exact mem_image.mpr ⟨join x y, hB.join_closed hx hy, (stoneSet_join hx hy).symm⟩
  · intro X hX
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    exact mem_image.mpr ⟨neg x, hB.neg_closed hx, (stoneSet_neg hx).symm⟩

/-- **Source:** Jech, Chapter 7, nonempty Stone carrier in Theorem 7.11, p.81.
**Statement:** A nontrivial Boolean algebra has a nonempty set of ultrafilters under AC.
**Proof:** The unit is nonzero and belongs to an ultrafilter extension of its principal filter.
**Formalization:** Establishes nontriviality of the representing set algebra.
**Axiom note:** Uses the explicit AC-based extension theorem. -/
theorem booleanUltrafilterSet_ne_empty (hAC : AxiomOfChoice V)
    (hB : IsBooleanAlgebraOn B zero one join meet neg) : booleanUltrafilterSet hB ≠ empty := by
  obtain ⟨U, hU, _⟩ := boolean_ultrafilter_contains hAC hB.one_mem (Ne.symm hB.zero_ne_one)
  intro he
  exact not_mem_empty U (he ▸ mem_booleanUltrafilterSet.mpr hU)

/-- **Source:** Jech, Chapter 7, order separation in Theorem 7.11, p.81.
**Statement:** Inclusion between representing sets is exactly Boolean comparison.
**Proof:** Upward filter closure gives preservation; a failed comparison
has an ultrafilter containing the first element and omitting the second.
**Formalization:** Gives the actual separation statement from which injectivity follows. -/
theorem stoneSet_subset_iff (hAC : AxiomOfChoice V)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    stoneSet hB x ⊆ˢ stoneSet hB y ↔ BooleanLE zero meet neg x y := by
  constructor
  · intro hsub
    apply Classical.byContradiction
    intro hn
    obtain ⟨U, hU, hxU, hyU⟩ := boolean_ultrafilter_separates_order hAC hx hy hn
    exact hyU (mem_stoneSet.mp (hsub U (mem_stoneSet.mpr ⟨hU, hxU⟩))).2
  · intro hxy U hU
    have hu := mem_stoneSet.mp hU
    exact mem_stoneSet.mpr ⟨hu.1, hu.1.upwards hu.2 hy hxy⟩

/-- **Source:** Jech, Chapter 7, injectivity in Theorem 7.11, p.81.
**Statement:** Equal representing sets have equal source elements.
**Proof:** Equality gives both inclusions, hence both comparisons and antisymmetry.
**Formalization:** Injectivity is proved for the actual representation assignment. -/
theorem stoneSet_injective (hAC : AxiomOfChoice V)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (he : stoneSet hB x = stoneSet hB y) : x = y := by
  apply hB.le_antisymm hx hy
  · apply (stoneSet_subset_iff hAC hx hy).mp
    rw [he]
    exact Subset.refl _
  · apply (stoneSet_subset_iff hAC hy hx).mp
    rw [he]
    exact Subset.refl _

/-- **Source:** Jech, Chapter 7, actual bijection in Theorem 7.11, p.81.
**Statement:** The Stone graph is a bijection onto the representing family.
**Proof:** Graph values lie in the image, separation gives injectivity,
and each image member supplies its own preimage.
**Formalization:** Proves exact domain, range, and injectivity of the internal graph. -/
theorem stoneMap_bijective (hAC : AxiomOfChoice V)
    (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBijectionFrom (stoneMap hB) B (stoneAlgebra hB) := by
  apply graph_isBijectionFrom
  · intro x hx
    exact mem_image.mpr ⟨x, hx, rfl⟩
  · intro x y hx hy he
    exact stoneSet_injective hAC hx hy he
  · intro X hX
    obtain ⟨x, hx, he⟩ := mem_image.mp hX
    exact ⟨x, hx, he.symm⟩

/-- **Source:** Jech, Chapter 7, Theorem 7.11, p.81.
**Statement:** The actual Stone map is a Boolean isomorphism of B
onto the constructed algebra of subsets of its ultrafilter set.
**Proof:** Combine the checked bijection with all five operation equations.
**Formalization:** Exhibits the carrier, family, operations and isomorphism graph.
**Axiom note:** AC is exposed through the proved Prime Ideal Theorem;
no representation theorem is assumed as an axiom. -/
theorem stone_representation (hAC : AxiomOfChoice V)
    (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanIsomorphism hB
      (setAlgebra_isBoolean (stoneAlgebra_isSetAlgebra hB) (booleanUltrafilterSet_ne_empty hAC hB))
      (stoneMap hB) := by
  have hf := stoneMap_bijective hAC hB
  refine ⟨⟨hf.1, ?_, ?_, ?_, ?_, ?_⟩, hf⟩
  · change value (graph B (stoneSet hB)) zero = empty
    rw [value_graph_on _ _ hB.zero_mem]
    exact (stoneSet_constants hB).1
  · change value (graph B (stoneSet hB)) one = booleanUltrafilterSet hB
    rw [value_graph_on _ _ hB.one_mem]
    exact (stoneSet_constants hB).2
  · intro x y hx hy
    change value (graph B (stoneSet hB)) (join x y) =
      binUnion (value (graph B (stoneSet hB)) x) (value (graph B (stoneSet hB)) y)
    rw [value_graph_on _ _ (hB.join_closed hx hy), value_graph_on _ _ hx, value_graph_on _ _ hy]
    exact stoneSet_join hx hy
  · intro x y hx hy
    change value (graph B (stoneSet hB)) (meet x y) =
      inter (value (graph B (stoneSet hB)) x) (value (graph B (stoneSet hB)) y)
    rw [value_graph_on _ _ (hB.meet_closed hx hy), value_graph_on _ _ hx, value_graph_on _ _ hy]
    exact stoneSet_meet hx hy
  · intro x hx
    change value (graph B (stoneSet hB)) (neg x) =
      diff (booleanUltrafilterSet hB) (value (graph B (stoneSet hB)) x)
    rw [value_graph_on _ _ (hB.neg_closed hx), value_graph_on _ _ hx]
    exact stoneSet_neg hx

end Jech.Chapter07
