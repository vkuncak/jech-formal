import Jech.Chapter03.CardinalOperations
import Jech.Chapter03.Hartogs
import Jech.Chapter03.OrdinalSelections
import Jech.Chapter03.CanonicalPairing
import Jech.Chapter01.Partitions

/-!
# Projections and partitions

## Surjections compare sets in the opposite direction

A set $B$ is a **projection** of $A$ when there is a function from $A$
onto $B$. Every member of $B$ is an output, but several inputs may have
the same output. This is the terminology used between Exercises 3.6 and
3.7. We reuse the internal surjection predicate from Chapter 1.

There are two useful ways to describe such a function. One description
lists its outputs. The other divides its domain into its nonempty fibres:
the fibre of $b$ consists of all inputs sent to $b$. Distinct fibres are
disjoint, their union is the domain, and their collection is bijective with
the codomain.

**Proposition.** A set $B$ is a projection of $A$ if and only if some
partition of $A$ is equinumerous with $B$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Given a surjection $f:A\to B$, form each fibre by Separation and collect
the fibres by Replacement over $B$. Surjectivity makes every fibre
nonempty. An input cannot belong to fibres of two different outputs, so
distinct fibres are disjoint. Every input belongs to the fibre of its own
output. Sending an output to its fibre is a bijection onto this partition.

Conversely, a partition supplies a uniquely determined part containing
each input. Send the input to that part, then apply the given bijection
from the partition to $B$. Each part is nonempty, so this composite is
onto. No member is chosen simultaneously from all parts: the forward
map sends an input to its already determined part.

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, projection terminology before Exercise 3.7,
p. 34. **Definition:** `B` is a projection of `A` when an internal surjection
from `A` onto `B` exists. **Rationale:** This comparison records an onto map
without assuming it has an inverse selector. **Formalization:** Reuses
Chapter 1's exact-domain, exact-range function predicate. -/
def ProjectsOnto (A B : V) : Prop := ∃ f, IsFunctionOnto f A B

/-- **Source:** Jech, Chapter 3, elementary surjection constructions, p. 34.
**Statement:** An onto assignment with values in a stated codomain has an
internal surjection graph. **Proof:** The graph has the required domain and
range inclusion; onto witnesses give the reverse range inclusion.
**Formalization:** Replacement forms a graph only over the internal domain. -/
theorem graph_isFunctionOnto {A B : V} {F : V → V}
    (hm : ∀ x, x ∈ˢ A → F x ∈ˢ B)
    (hs : ∀ y, y ∈ˢ B → ∃ x, x ∈ˢ A ∧ F x = y) :
    IsFunctionOnto (graph A F) A B := by
  refine ⟨graph_isFunctionFrom hm, ?_⟩
  apply Subset.antisymm (graph_isFunctionFrom hm).2.2
  intro y hy
  obtain ⟨x, hx, he⟩ := hs y hy
  exact mem_ran.mpr ⟨x, kpair_mem_graph.mpr ⟨hx, he.symm⟩⟩

/-- **Source:** Jech, Chapter 3, evaluation of an onto function, p. 34.
**Statement:** Each codomain member is the value at some domain member.
**Proof:** Unpack range membership and use uniqueness of function values.
**Formalization:** Converts the internal graph to a pointwise onto statement. -/
theorem surjection_value_surjective {f A B : V} (hf : IsFunctionOnto f A B)
    {y : V} (hy : y ∈ˢ B) : ∃ x, x ∈ˢ A ∧ value f x = y := by
  obtain ⟨x, hp⟩ := mem_ran.mp (hf.2.symm ▸ hy)
  exact ⟨x, hf.1.2.1 ▸ mem_dom.mpr ⟨y, hp⟩, value_eq_of_pair hf.1.1 hp⟩

/-- **Source:** Jech, Chapter 3, composition of projections, p. 34.
**Statement:** The composite of two surjections is a surjection.
**Proof:** Compose the functions and lift an output through their two onto
witnesses. **Formalization:** The resulting witness is the internal composite. -/
theorem compose_isFunctionOnto {f g A B C : V}
    (hg : IsFunctionOnto g B C) (hf : IsFunctionOnto f A B) :
    IsFunctionOnto (compose g f) A C := by
  refine ⟨compose_isFunctionFrom hg.1 hf.1, ?_⟩
  apply Subset.antisymm (compose_isFunctionFrom hg.1 hf.1).2.2
  intro z hz
  obtain ⟨y, hy, hgy⟩ := surjection_value_surjective hg hz
  obtain ⟨x, hx, hfx⟩ := surjection_value_surjective hf hy
  refine mem_ran.mpr ⟨x, kpair_mem_compose.mpr ⟨y, ?_, ?_⟩⟩
  · rw [← hfx]
    exact pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hx)
  · rw [← hgy]
    exact pair_value_mem hg.1.1 (hg.1.2.1.symm ▸ hy)

/-- **Source:** Jech, Chapter 3, projection terminology, p. 34.
**Statement:** Every bijective size correspondence is a projection.
**Proof:** Forget injectivity of the witnessing bijection.
**Formalization:** Applies to empty sets as well. -/
theorem EquinumerousSets.projectsOnto {A B : V} (h : EquinumerousSets A B) :
    ProjectsOnto A B := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.1, hf.2.2⟩

/-- **Source:** Jech, Chapter 3, composition of projections, p. 34.
**Statement:** Projection is transitive.
**Proof:** Compose the two internal surjections.
**Formalization:** No selection from arbitrary fibres is used. -/
theorem ProjectsOnto.trans {A B C : V} (hAB : ProjectsOnto A B)
    (hBC : ProjectsOnto B C) : ProjectsOnto A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨compose g f, compose_isFunctionOnto hg hf⟩

/-- **Source:** Jech, Chapter 3, partition description of a projection, p. 34.
**Definition:** The fibre of an output is the subset of the domain taking
that value. **Rationale:** Equal outputs define the parts of the partition.
**Formalization:** Separation is bounded by the given domain. -/
noncomputable def projectionFiber (f A y : V) : V := sep A (fun x => value f x = y)

/-- **Source:** Jech, Chapter 3, partition description of a projection, p. 34.
**Definition:** Collect the fibres indexed by the codomain.
**Rationale:** For an onto function every one of these parts is nonempty.
**Formalization:** This is an internal Replacement image, not a class quotient. -/
noncomputable def projectionPartition (f A B : V) : V := image (projectionFiber f A) B

/-- **Source:** Jech, Chapter 3, projection/partition equivalence, p. 34.
**Statement:** The fibres of a surjection partition its domain.
**Proof:** Onto gives nonempty parts, functionality gives disjointness, and
each input lies in the fibre of its value. **Formalization:** Verifies the
existing Chapter 1 partition predicate exactly. -/
theorem projectionPartition_isPartition {f A B : V} (hf : IsFunctionOnto f A B) :
    IsPartition (projectionPartition f A B) A := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hC
    obtain ⟨x, hx, he⟩ := surjection_value_surjective hf hy
    exact ⟨x, mem_sep.mpr ⟨hx, he⟩⟩
  · intro C D hC hD hne x hxC hxD
    obtain ⟨y, _, rfl⟩ := mem_image.mp hC
    obtain ⟨z, _, rfl⟩ := mem_image.mp hD
    have hyz := (mem_sep.mp hxC).2.symm.trans (mem_sep.mp hxD).2
    exact hne (congrArg (projectionFiber f A) hyz)
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hC
      exact (mem_sep.mp hxC).1
    · intro hx
      refine mem_sUnion.mpr ⟨projectionFiber f A (value f x), ?_, mem_sep.mpr ⟨hx, rfl⟩⟩
      exact mem_image.mpr ⟨value f x, function_value_mem hf.1 hx, rfl⟩

/-- **Source:** Jech, Chapter 3, projection/partition equivalence, p. 34.
**Statement:** The fibre partition is equinumerous with the codomain.
**Proof:** Map an output to its nonempty fibre; any common member recovers
that output. **Formalization:** Constructs the actual bijection graph. -/
theorem projectionPartition_equinumerous {f A B : V} (hf : IsFunctionOnto f A B) :
    EquinumerousSets (projectionPartition f A B) B := by
  apply EquinumerousSets.symm
  refine ⟨graph B (projectionFiber f A), graph_isBijectionFrom ?_ ?_ ?_⟩
  · intro y hy
    exact mem_image.mpr ⟨y, hy, rfl⟩
  · intro y z hy _ he
    obtain ⟨x, hx, hfx⟩ := surjection_value_surjective hf hy
    have hxy : x ∈ˢ projectionFiber f A y := mem_sep.mpr ⟨hx, hfx⟩
    have hxz : x ∈ˢ projectionFiber f A z := he ▸ hxy
    exact hfx.symm.trans (mem_sep.mp hxz).2
  · intro C hC
    obtain ⟨y, hy, he⟩ := mem_image.mp hC
    exact ⟨y, hy, he.symm⟩

/-- **Source:** Jech, Chapter 3, converse partition/projection construction,
p. 34. **Statement:** A set projects onto each of its partitions.
**Proof:** Send an element to its equivalence class under the partition
relation. Each nonempty part is such a class. **Formalization:** Reuses the
proved Chapter 1 correspondence; no choice of a member from each part occurs. -/
theorem partition_projectsOnto {P A : V} (hP : IsPartition P A) : ProjectsOnto A P := by
  let F := fun x : V => equivClass (partitionRelation P A) A x
  refine ⟨graph A F, graph_isFunctionOnto ?_ ?_⟩
  · intro x hx
    rw [← quotient_partitionRelation hP]
    exact mem_quotient.mpr ⟨x, hx, rfl⟩
  · intro C hC
    obtain ⟨x, hx⟩ := hP.1 C hC
    exact ⟨x, partition_part_subset hP hC x hx, equivClass_partitionRelation hP hC hx⟩

/-- **Source:** Jech, Chapter 3, projection/partition equivalence, p. 34.
**Statement:** A projection is exactly a partition with equinumerous output
set. **Proof:** Use fibres forward; compose the part map with the given
bijection backward. **Formalization:** Includes the empty-domain case. -/
theorem projectsOnto_iff_partition {A B : V} :
    ProjectsOnto A B ↔ ∃ P, IsPartition P A ∧ EquinumerousSets P B := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨projectionPartition f A B, projectionPartition_isPartition hf,
      projectionPartition_equinumerous hf⟩
  · rintro ⟨P, hP, he⟩
    exact (partition_projectsOnto hP).trans he.projectsOnto

/-!
## From an injection to a surjection

**Proposition.** If $B$ is nonempty and $|B|\leq|A|$, then $B$ is a
projection of $A$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Fix one element $b_0\in B$ and an injection $i:B\to A$. For an input
in the range of $i$, use its unique inverse value. For every remaining
input use $b_0$. The value at $i(b)$ is $b$, so every element of $B$
appears. The one fixed default is all that is needed; there is no family
of unrelated choices.

</details>

The nonempty hypothesis matters: a function from a nonempty set onto the
empty set cannot exist. Reversing a general surjection is a different issue.
That requires selecting one point in every nonempty fibre and therefore
uses a Choice principle. Ordinal domains supply canonical least preimages,
which will give a separate result without such a selection principle.
-/

/-- **Source:** Jech, Chapter 3, injection-to-projection assertion, p. 34.
**Statement:** An injection of a nonempty set into `A` yields a projection
from `A` onto that set. **Proof:** Invert on the range and use one fixed
codomain member elsewhere. **Formalization:** The arbitrary choice is a
single existential witness, not a simultaneous choice function. -/
theorem projectsOnto_of_cardinalLE {A B : V} (hBA : CardinalLE B A)
    (hne : ∃ b, b ∈ˢ B) : ProjectsOnto A B := by
  classical
  obtain ⟨f, hf⟩ := hBA
  obtain ⟨b, hb⟩ := hne
  have hi := inverse_isBijectionFrom hf.toRange
  let F := fun x : V => if x ∈ˢ ran f then value (Jech.Chapter01.inverse f) x else b
  refine ⟨graph A F, graph_isFunctionOnto ?_ ?_⟩
  · intro x _
    dsimp [F]
    split
    · exact function_value_mem hi.1 ‹x ∈ˢ ran f›
    · exact hb
  · intro y hy
    refine ⟨value f y, function_value_mem hf.1 hy, ?_⟩
    have hvr : value f y ∈ˢ ran f := value_mem_ran hf.1.1 (hf.1.2.1.symm ▸ hy)
    dsimp [F]
    rw [ite_eq_left hvr]
    exact bijection_inverse_value hf.toRange hy

/-!
## What Choice contributes to a general converse

**Proposition with Choice.** If every family of nonempty sets has a choice
function, then a projection $A\to B$ gives $|B|\leq|A|$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Apply the stated Choice principle to the nonempty fibres of the surjection.
For each output $b$, send $b$ to the chosen member of its fibre. Applying
the original surjection to that member returns $b$. Consequently different
outputs have different chosen preimages, giving the required injection.

</details>

The formal theorem below takes the set-level Choice principle as an explicit
hypothesis. Its proof does not silently apply the stronger ambient selector.
The source's observation that the general converse cannot be proved in ZF
is a metamathematical boundary, rather than a local independence theorem.
-/

/-- **Source:** Jech, Chapter 3, Choice-dependent converse for projections,
p. 34. **Statement:** Under the explicit family-choice principle, a
projection yields the reverse cardinal injection. **Proof:** Choose one
point in each nonempty fibre and evaluate that choice at the output's fibre.
**Formalization:** The Choice premise is an internal choice-function statement.
**Axiom note:** This is the mathematical use of Choice; it is supplied as a
hypothesis, unlike the following least-ordinal-preimage argument. -/
theorem cardinalLE_of_projectsOnto_with_choice
    (hChoice : ∀ P : V, (∀ C, C ∈ˢ P → ∃ x, x ∈ˢ C) →
      ∃ g, IsFunction g ∧ dom g = P ∧ ∀ C, C ∈ˢ P → value g C ∈ˢ C)
    {A B : V} (h : ProjectsOnto A B) : CardinalLE B A := by
  obtain ⟨f, hf⟩ := h
  let P := projectionPartition f A B
  have hP : IsPartition P A := projectionPartition_isPartition hf
  obtain ⟨g, _, _, hg⟩ := hChoice P hP.1
  have hFib : ∀ y, y ∈ˢ B → projectionFiber f A y ∈ˢ P :=
    fun y hy => mem_image.mpr ⟨y, hy, rfl⟩
  let F := fun y : V => value g (projectionFiber f A y)
  have hF : ∀ y, y ∈ˢ B → F y ∈ˢ A ∧ value f (F y) = y := by
    intro y hy
    exact mem_sep.mp (hg _ (hFib y hy))
  refine ⟨graph B F, graph_isInjectionFrom (fun y hy => (hF y hy).1) ?_⟩
  intro y z hy hz he
  exact (hF y hy).2.symm.trans ((congrArg (value f) he).trans (hF z hz).2)

/-!
## Exercise 3.7: projections of an initial ordinal

**Statement.** If $B$ is a projection of $\omega_\alpha$, prove
$|B|\leq\aleph_\alpha$.

The stronger result holds for every ordinal domain: an onto map from an
ordinal $\theta$ to $B$ has an internal section, and hence $|B|\leq|\theta|$.
This applies whether or not $\theta$ is an initial ordinal.

<details class="proof" markdown="1">
<summary>Solution</summary>

For each $b\in B$, its nonempty fibre is a subset of the ordinal domain.
Take the least member of this fibre in the membership order. Leastness
makes the preimage uniquely specified, and Replacement forms the graph of
the assignment on $B$. Applying the original function to this least
preimage returns $b$, so the section is injective. This is a canonical
selection supplied by the well-order and uses no arbitrary family Choice.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.7, p. 34.
**Statement:** A projection of any ordinal injects into that ordinal.
**Proof:** Use the checked graph of least preimages as a section.
**Formalization:** The ordinal version directly specializes to each initial
ordinal in the exercise; no aleph-recursion assumption enters the proof. -/
theorem ProjectsOnto.cardinalLE_of_ordinal {a B : V} (ha : IsOrdinal a)
    (h : ProjectsOnto a B) : CardinalLE B a := by
  obtain ⟨f, hf⟩ := h
  exact cardinalLE_of_ordinal_surjection ha hf

/-- **Source:** Jech, Chapter 3, consequence of Exercise 3.7, p. 34.
**Statement:** A projection of an ordinal is well-orderable.
**Proof:** Its least-preimage injection pulls back the ordinal well-order.
**Formalization:** Establishes the required ordinal-cardinality witness for
the image instead of presuming arbitrary sets are well-orderable. -/
theorem ProjectsOnto.hasOrdinalCardinality {a B : V} (ha : IsOrdinal a)
    (h : ProjectsOnto a B) : HasOrdinalCardinality B := by
  obtain ⟨f, hf⟩ := h.cardinalLE_of_ordinal ha
  exact (HasOrdinalCardinality.of_ordinal ha).of_injection hf

/-!
## Exercise 3.9: inverse images turn a projection into an injection

**Statement.** If $B$ is a projection of $A$, prove that
$|\mathcal P(B)|\leq|\mathcal P(A)|$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $f:A\to B$ be onto. Send each subset $X\subseteq B$ to its inverse
image $f^{-1}[X]\subseteq A$. If two inverse images are equal and $b$
belongs to one of the original subsets, take a preimage $a$ of this one
element $b$. Membership of $a$ in the common inverse image shows that
$b$ belongs to the other subset. The two subsets therefore have the same
members and are equal.

This uses surjectivity only one output at a time while proving equality;
it does not collect a family of chosen preimages. The inverse-image
assignment itself is canonically defined for every subset, and Replacement
gives its internal injection graph.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.9, p. 34.
**Statement:** A surjection induces an injection of power sets by inverse
image. **Proof:** Surjectivity lets equal inverse images recover each
codomain membership. **Formalization:** The graph is on the internal power
set and has values in the other internal power set; no fibre selector is used. -/
theorem inverseImage_power_injection {f A B : V} (hf : IsFunctionOnto f A B) :
    IsInjectionFrom (graph (power B) (inverseImage f)) (power B) (power A) := by
  refine graph_isInjectionFrom ?_ ?_
  · intro X _
    apply mem_power.mpr
    intro x hx
    exact hf.1.2.1 ▸ ((mem_inverseImage_iff_value hf.1.1).mp hx).1
  · intro X Y hX hY he
    apply ext
    intro b
    constructor
    · intro hb
      obtain ⟨a, ha, hav⟩ := surjection_value_surjective hf ((mem_power.mp hX) b hb)
      have hax : a ∈ˢ inverseImage f X := (mem_inverseImage_iff_value hf.1.1).mpr
        ⟨hf.1.2.1.symm ▸ ha, hav.symm ▸ hb⟩
      have hay : a ∈ˢ inverseImage f Y := he ▸ hax
      exact hav ▸ ((mem_inverseImage_iff_value hf.1.1).mp hay).2
    · intro hb
      obtain ⟨a, ha, hav⟩ := surjection_value_surjective hf ((mem_power.mp hY) b hb)
      have hay : a ∈ˢ inverseImage f Y := (mem_inverseImage_iff_value hf.1.1).mpr
        ⟨hf.1.2.1.symm ▸ ha, hav.symm ▸ hb⟩
      have hax : a ∈ˢ inverseImage f X := he.symm ▸ hay
      exact hav ▸ ((mem_inverseImage_iff_value hf.1.1).mp hax).2

/-- **Source:** Jech, Chapter 3, Exercise 3.9, p. 34.
**Statement:** If `B` is a projection of `A`, its power set injects into
the power set of `A`. **Proof:** Apply the inverse-image injection to a
witnessing surjection. **Formalization:** This is the exact comparison
requested by the exercise, independent of well-orderability. -/
theorem ProjectsOnto.power_cardinalLE {A B : V} (h : ProjectsOnto A B) :
    CardinalLE (power B) (power A) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨graph (power B) (inverseImage f), inverseImage_power_injection hf⟩

/-!
## Exercise 3.10: the next initial ordinal is a projection of a power set

**Statement.** Prove that $\omega_{\alpha+1}$ is a projection of
$\mathcal P(\omega_\alpha)$.

We first prove a more general coding fact: for every set $X$, the power
set of $X\times X$ projects onto $h(X)$. For an infinite cardinal
$\kappa$, the square theorem identifies $\kappa\times\kappa$ with
$\kappa$, and Hartogs' ordinal $h(\kappa)$ is its cardinal successor.

<details class="proof" markdown="1">
<summary>Solution</summary>

Hartogs' construction already collects exactly the order types of all
well-ordered subsets of $X$. Its codes record both a carrier $A$ and a
strict relation $R$ on $A$. Encode these two pieces inside $X\times X$
by taking the reflexive closure

$$R\cup\{(a,a):a\in A\}.$$

The diagonal recovers $A$. Removing the diagonal recovers $R$, because
a strict well-order is irreflexive. Thus distinct well-order codes have
distinct subset codes. This handles empty and singleton carriers too;
their strict relations alone would both be empty.

There is always at least the code of the empty well-order. The injection
of codes into $\mathcal P(X\times X)$ therefore gives a surjection in
the reverse direction by using a fixed default off its range. Composing
with the order-type assignment gives a surjection onto $h(X)$. Finally,
an internal bijection $\kappa\times\kappa\to\kappa$ gives a bijection
of the corresponding power sets. Compose once more to obtain the map
in the statement. Every coding and extension operation is explicitly
defined; no well-order is chosen separately for each ordinal type.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.10 and the Hartogs code bound,
pp. 29, 34. **Definition:** Encode a carrier/relation pair by adding its
carrier's diagonal to the strict relation. **Rationale:** The diagonal
retains the carrier, including singleton and empty cases.
**Formalization:** This is an internal subset of the ambient square for a
valid well-order code. -/
noncomputable def reflexiveWellOrderCode (p : V) : V :=
  binUnion (pairSecond p) (identityOrderMap (pairFirst p))

/-- **Source:** Jech, Chapter 3, carrier recovery in Exercise 3.10, p. 34.
**Statement:** The diagonal of the reflexive code recovers exactly its
carrier. **Proof:** Relation pairs already have coordinates in the carrier,
and the added identity graph supplies every carrier point.
**Formalization:** Only the relation's carrier bound is needed for this step. -/
theorem reflexiveWellOrderCode_diagonal {A R x : V} (hR : IsRelationOn R A) :
    kpair x x ∈ˢ reflexiveWellOrderCode (kpair A R) ↔ x ∈ˢ A := by
  simp only [reflexiveWellOrderCode, pairFirst_kpair, pairSecond_kpair,
    mem_binUnion, identityOrderMap, kpair_mem_graph]
  constructor
  · rintro (h | h)
    · exact (kpair_mem_prod.mp (hR _ h)).1
    · exact h.1
  · intro hx
    exact Or.inr ⟨hx, True.intro⟩

/-- **Source:** Jech, Chapter 3, injective relation coding in Exercise 3.10,
p. 34. **Statement:** Equal reflexive codes of strict well-orders have equal
carriers and equal strict relations. **Proof:** Read the carriers from the
diagonal, then use irreflexivity to recover every off-diagonal relation pair.
**Formalization:** Prevents the empty/singleton ambiguity of strict relations. -/
theorem reflexiveWellOrderCode_injective {A B R S : V}
    (hR : IsSetWellOrderOn R A) (hS : IsSetWellOrderOn S B)
    (he : reflexiveWellOrderCode (kpair A R) = reflexiveWellOrderCode (kpair B S)) :
    A = B ∧ R = S := by
  have hAB : A = B := by
    apply ext
    intro x
    exact ⟨fun hx => (reflexiveWellOrderCode_diagonal hS.1).mp
      (he ▸ (reflexiveWellOrderCode_diagonal hR.1).mpr hx),
      fun hx => (reflexiveWellOrderCode_diagonal hR.1).mp
        (he.symm ▸ (reflexiveWellOrderCode_diagonal hS.1).mpr hx)⟩
  refine ⟨hAB, ?_⟩
  have hrec : ∀ (C D T U : V), IsSetWellOrderOn T C → IsSetWellOrderOn U D →
      reflexiveWellOrderCode (kpair C T) = reflexiveWellOrderCode (kpair D U) →
      T ⊆ˢ U := by
    intro C D T U hT _ hTU p hp
    obtain ⟨x, hx, y, _, rfl⟩ := mem_prod.mp (hT.1 p hp)
    have hpCode : kpair x y ∈ˢ reflexiveWellOrderCode (kpair C T) := by
      simp only [reflexiveWellOrderCode, pairFirst_kpair, pairSecond_kpair, mem_binUnion]
      exact Or.inl hp
    have hpOther := hTU ▸ hpCode
    simp only [reflexiveWellOrderCode, pairFirst_kpair, pairSecond_kpair,
      mem_binUnion, identityOrderMap, kpair_mem_graph] at hpOther
    rcases hpOther with hpU | ⟨_, hy⟩
    · exact hpU
    · subst y
      exact False.elim (hT.2.irrefl hx hp)
  exact Subset.antisymm (hrec A B R S hR hS he) (hrec B A S R hS hR he.symm)

/-- **Source:** Jech, Chapter 3, Exercise 3.10, p. 34.
**Statement:** The bounded set of well-order codes injects into the power
set of the ambient square. **Proof:** Reflexive closure stays within the
square and the preceding recovery theorem gives injectivity.
**Formalization:** The injection is an internal graph on the full code set. -/
theorem wellOrderCodes_cardinalLE_power_square (X : V) :
    CardinalLE (wellOrderCodes X) (power (prod X X)) := by
  refine ⟨graph (wellOrderCodes X) reflexiveWellOrderCode, graph_isInjectionFrom ?_ ?_⟩
  · intro p hp
    obtain ⟨A, R, hAX, hR, rfl⟩ := mem_wellOrderCodes.mp hp
    apply mem_power.mpr
    intro q hq
    simp only [reflexiveWellOrderCode, pairFirst_kpair, pairSecond_kpair, mem_binUnion] at hq
    rcases hq with hq | hq
    · exact relationOn_subset_square hR.1 hAX q hq
    · obtain ⟨x, hx, rfl⟩ := mem_graph.mp hq
      exact kpair_mem_prod.mpr ⟨hAX x hx, hAX x hx⟩
  · intro p q hp hq he
    obtain ⟨A, R, _, hR, rfl⟩ := mem_wellOrderCodes.mp hp
    obtain ⟨B, S, _, hS, rfl⟩ := mem_wellOrderCodes.mp hq
    obtain ⟨hAB, hRS⟩ := reflexiveWellOrderCode_injective hR hS he
    rw [hAB, hRS]

/-- **Source:** Jech, Chapter 3, order-type projection in Exercise 3.10,
p. 34. **Statement:** The power set of any ambient square projects onto
its Hartogs ordinal. **Proof:** Project onto its nonempty set of well-order
codes, then take their order types. **Formalization:** The code-set image
is exactly the already constructed Hartogs set. -/
theorem power_square_projectsOnto_hartogs (X : V) :
    ProjectsOnto (power (prod X X)) (hartogs X) := by
  have hne : ∃ p, p ∈ˢ wellOrderCodes X := by
    let R := relationGraph (fun x y : V => x ∈ˢ y) empty
    refine ⟨kpair empty R, mem_wellOrderCodes.mpr ?_⟩
    exact ⟨empty, R, (fun x hx => (not_mem_empty x hx).elim),
      ordinal_empty.wellOrder.relationGraph, rfl⟩
  have hp := projectsOnto_of_cardinalLE (wellOrderCodes_cardinalLE_power_square X) hne
  apply hp.trans
  refine ⟨graph (wellOrderCodes X) wellOrderCodeType, graph_isFunctionOnto ?_ ?_⟩
  · intro p hp
    exact mem_image.mpr ⟨p, hp, rfl⟩
  · intro a ha
    obtain ⟨p, hp, he⟩ := mem_image.mp ha
    exact ⟨p, hp, he.symm⟩

/-- **Source:** Jech, Chapter 3, transport of power sets in Exercises 3.10–3.11,
p. 34. **Statement:** Equinumerous sets have equinumerous power sets.
**Proof:** Use binary characteristic functions and transport their domains
along the given bijection. **Formalization:** Every intermediate function
space and bijection is an internal set. -/
theorem EquinumerousSets.power {A B : V} (h : EquinumerousSets A B) :
    EquinumerousSets (power A) (power B) :=
  (powerSet_equinumerous_binaryFunctions A).trans
    ((cardinalPower_congr (EquinumerousSets.refl (vnat 2)) h).trans
      (powerSet_equinumerous_binaryFunctions B).symm)

/-- **Source:** Jech, Chapter 3, Exercise 3.10, p. 34.
**Statement:** The successor of an infinite cardinal is a projection of
its power set. **Proof:** Identify its square with itself and apply the
Hartogs order-type projection. **Formalization:** This is the initial-ordinal
form of the exercise and specializes to every aleph index. -/
theorem power_projectsOnto_cardinalSuccessor {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : ProjectsOnto (power k) (cardinalSuccessor k) :=
  (infinite_cardinal_square hk hω).power.symm.projectsOnto.trans
    (power_square_projectsOnto_hartogs k)

/-!
## Exercise 3.11: a strict double-power bound

**Statement.** Prove $\aleph_{\alpha+1}<2^{\,2^{\aleph_\alpha}}$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Put $\kappa=\aleph_\alpha$ and $\lambda=\aleph_{\alpha+1}$. The
preceding exercise gives a surjection $\mathcal P(\kappa)\to\lambda$.
Exercise 3.9 therefore gives an injection

$$\mathcal P(\lambda)\longrightarrow\mathcal P(\mathcal P(\kappa)).$$

Cantor's theorem says $|\lambda|<|\mathcal P(\lambda)|$. Composing
injections gives the desired weak comparison to the double power set.
Equality there would give an injection of $\mathcal P(\lambda)$ back
into $\lambda$, contrary to Cantor–Bernstein and Cantor's theorem.
Thus the comparison is strict. Applying the binary-function description
of a power set twice identifies its upper side with
$2^{\,2^\kappa}$, preserving both exponent levels.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.11, p. 34.
**Statement:** An infinite cardinal's successor is strictly smaller than
its double power set. **Proof:** Combine the preceding projection, inverse
images, and Cantor's strict inequality at the successor.
**Formalization:** The upper set is `power (power k)`, with both levels explicit. -/
theorem cardinalSuccessor_lt_double_power {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : CardinalLT (cardinalSuccessor k) (power (power k)) := by
  have hi := (power_projectsOnto_cardinalSuccessor hk hω).power_cardinalLE
  have hc := cantor (cardinalSuccessor k)
  refine ⟨hc.1.trans hi, ?_⟩
  intro he
  exact hc.2 (cantor_bernstein hc.1 (hi.trans he.symm.cardinalLE))

/-- **Source:** Jech, Chapter 3, Lemma 3.3 and Exercise 3.11, pp. 28, 34.
**Statement:** The double power set has the size of the two-level binary
function space. **Proof:** Apply characteristic functions at both levels
and transport the outer exponent domain. **Formalization:** Distinguishes
cardinal function-space powers from ordinal exponentiation. -/
theorem double_power_equinumerous_binary (A : V) :
    EquinumerousSets (power (power A))
      (cardinalPowerCarrier (vnat 2) (cardinalPowerCarrier (vnat 2) A)) :=
  (powerSet_equinumerous_binaryFunctions (power A)).trans
    (cardinalPower_congr (EquinumerousSets.refl (vnat 2))
      (powerSet_equinumerous_binaryFunctions A))

/-- **Source:** Jech, Chapter 3, Exercise 3.11, p. 34.
**Statement:** For every infinite cardinal `k`, its successor is strictly
smaller than the cardinal power `2^(2^k)`. **Proof:** Transport the preceding
strict double-power-set comparison through the binary-function bijection.
**Formalization:** This is the displayed exercise inequality in terms of
the chapter's actual cardinal-power carriers. -/
theorem cardinalSuccessor_lt_double_exponent {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : CardinalLT (cardinalSuccessor k)
      (cardinalPowerCarrier (vnat 2) (cardinalPowerCarrier (vnat 2) k)) := by
  have hc := cardinalSuccessor_lt_double_power hk hω
  have he := double_power_equinumerous_binary k
  exact ⟨hc.1.trans he.cardinalLE, fun hb => hc.2 (hb.trans he.symm)⟩

end Jech.Chapter03
