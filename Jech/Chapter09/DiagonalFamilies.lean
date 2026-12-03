import Jech.Chapter09.AlmostDisjointFunctions

/-!
# A successor-sized family of almost disjoint functions

## Lemma 9.23

**Statement.** For every infinite regular cardinal $\kappa$, there
is an almost disjoint family of $\kappa^+$ functions from $\kappa$
to $\kappa$.

The diagonal construction actually gives a stronger result for every
infinite cardinal: distinct constructed functions are eventually
different. Suppose a family of at most $\kappa$ earlier functions
has already been constructed. Assign these functions distinct labels
in $\kappa$. At coordinate $\xi$, avoid the values of those earlier
functions whose labels are below $\xi$. Fewer than $\kappa$ values
are forbidden, so a value in $\kappa$ remains available. Use the
least available ordinal value.

Once an earlier function has label $\nu$, every coordinate after
$\nu$ avoids its value. Thus the new function eventually differs
from every earlier function. Repeat this operation for
$\kappa^+$ stages. At each stage $\alpha<\kappa^+$, Hartogs gives
an injection $\alpha\to\kappa$, which supplies the required labels.

<details class="proof" markdown="1">
<summary>Proof with bounded choices and an actual recursive history</summary>

First use AC once to select an injection
$e_\alpha:\alpha\to\kappa$ for every $\alpha<\kappa^+$.
All candidate graphs are bounded by
$\mathcal P(\kappa^+\times\kappa)$, so this is the already
proved bounded relational form of AC on actual internal sets.

At a stage with history graph $H$, read earlier functions using the
inverse of the selected injection. At coordinate $\xi$, form the
actual image of $\xi$ under this value-reading assignment. It has
size at most $|\xi|<\kappa$: least preimages give an injection of
an ordinal image back into its ordinal domain. If that image covered
$\kappa$, cardinal initiality would be contradicted. Hence its
complement in $\kappa$ has a least element. Labels outside the
selected injection's range cause no difficulty; they contribute at
most one extra listed value per unused label, still fewer than
$\kappa$ values in total.

The actual graph of these least omitted values is the next function.
The verified ordinal-recursion theorem constructs every earlier
history as a set-coded graph. A previous label $\nu$ is considered
at every coordinate at least $\nu+1$, proving eventual disagreement.
In particular the functions at different stages are unequal. The
stage assignment therefore gives an internal bijection from
$\kappa^+$ onto its actual image family.

There is no new selection during the recursion: the injection family
was selected once, and each value is thereafter the unique least
omitted ordinal. The bound also proves the small agreement-set
condition directly, without using regularity. The source's
regular-cardinal statement is a specialization.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, indexing previous functions in Lemma 9.23, p.119.
**Statement:** Under explicit AC, all ordinals below the cardinal successor have simultaneously selected internal injections into the original set.
**Proof:** Hartogs supplies each injection, all its graph pairs lie in the fixed successor-times-carrier product, and bounded relational AC selects a graph for every index.
**Formalization:** The selected family is itself an actual function into the power set of that fixed product.
**Axiom note:** This is the sole simultaneous selection step in the subsequent recursive construction. -/
theorem successor_injection_family (hAC : AxiomOfChoice V) (k : V) :
    ∃ E, IsFunctionFrom E (cardinalSuccessor k) (power (prod (cardinalSuccessor k) k)) ∧
      ∀ a, a ∈ˢ cardinalSuccessor k → IsInjectionFrom (value E a) a k := by
  apply hAC.select (cardinalSuccessor k) (power (prod (cardinalSuccessor k) k))
    (fun a e => IsInjectionFrom e a k)
  intro a ha
  obtain ⟨e, he⟩ := (mem_hartogs_iff.mp ha).2
  refine ⟨e, mem_power.mpr ?_, he⟩
  intro p hp
  obtain ⟨x, y, rfl⟩ := he.1.1.1 p hp
  have hx : x ∈ˢ a := he.1.2.1 ▸ mem_dom.mpr ⟨y, hp⟩
  have hy : y ∈ˢ k := he.1.2.2 y (mem_ran.mpr ⟨x, hp⟩)
  exact kpair_mem_prod.mpr ⟨(hartogs_ordinal k).transitive a x ha hx, hy⟩

private theorem ordinal_image_cardinalLE {a : V} (ha : IsOrdinal a) (F : V → V) :
    CardinalLE (image F a) a := by
  apply cardinalLE_of_ordinal_surjection ha
  apply graph_isFunctionOnto (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩)
  intro y hy
  obtain ⟨x, hx, he⟩ := mem_image.mp hy
  exact ⟨x, hx, he.symm⟩

private theorem small_ordinal_image_omits {k a : V} (hk : IsCardinal k) (ha : a ∈ˢ k)
    (F : V → V) : ∃ y, y ∈ˢ k ∧ ¬ y ∈ˢ image F a := by
  classical
  apply Classical.byContradiction
  intro hn
  have hcover : k ⊆ˢ image F a := by
    intro y hy
    apply Classical.byContradiction
    intro hnot
    exact hn ⟨y, hy, hnot⟩
  exact hk.not_cardinalLE_smaller ha ((cardinalLE_of_subset hcover).trans
    (ordinal_image_cardinalLE (hk.ordinal.mem ha) F))

/-- **Source:** Jech, Chapter 9, the diagonal avoidance set in Lemma 9.23, p.119.
**Definition:** At a coordinate d, read the history values of all labels below d through the inverse of the selected index injection.
**Rationale:** This lists fewer than k forbidden values at coordinate d below a cardinal k.
**Formalization:** The forbidden collection is an actual Replacement image of d, including harmless totalized readings of unused labels. -/
noncomputable def diagonalExcluded (H e d : V) : V :=
  image (fun n => value (value H (value (inverse e) n)) d) d

/-- **Source:** Jech, Chapter 9, the new function in the diagonal step of Lemma 9.23, p.119.
**Definition:** At each coordinate below k, take the least ordinal in k omitted by the corresponding excluded-value set.
**Rationale:** The cardinal bound leaves an available value, and leastness makes the value canonical.
**Formalization:** The new function is an actual graph with domain k. -/
noncomputable def diagonalFunction (k H e : V) : V :=
  graph k (fun d => ordinalLeast k (fun y => ¬ y ∈ˢ diagonalExcluded H e d))

/-- **Source:** Jech, Chapter 9, range verification in Lemma 9.23, p.119.
**Statement:** The diagonal function is an internal function from a cardinal k to k for every supplied history and index graph.
**Proof:** At each smaller coordinate the excluded-value image cannot cover k, so the least omitted value belongs to k.
**Formalization:** Validity of the history is unnecessary for this range bound, making the total recursive rule fully defined. -/
theorem diagonalFunction_function {k : V} (hk : IsCardinal k) (H e : V) :
    IsFunctionFrom (diagonalFunction k H e) k k := by
  apply graph_isFunctionFrom
  intro d hd
  exact (ordinalLeast_spec hk.ordinal (fun y => ¬ y ∈ˢ diagonalExcluded H e d)
    (small_ordinal_image_omits hk hd _)).1

/-- **Source:** Jech, Chapter 9, the diagonal inequality in Lemma 9.23, p.119.
**Statement:** The new function differs at coordinate d from every history function whose selected label is below d.
**Proof:** The inverse index graph recovers that history position, so its value occurs in the excluded image and cannot equal the least omitted value.
**Formalization:** The selected index injection and all membership bounds are explicit. -/
theorem diagonalFunction_avoids {k a e H i d : V} (hk : IsCardinal k)
    (he : IsInjectionFrom e a k) (hi : i ∈ˢ a) (hd : d ∈ˢ k)
    (hlabel : value e i ∈ˢ d) :
    value (diagonalFunction k H e) d ≠ value (value H i) d := by
  have hs := ordinalLeast_spec hk.ordinal (fun y => ¬ y ∈ˢ diagonalExcluded H e d)
    (small_ordinal_image_omits hk hd (fun n => value (value H (value (inverse e) n)) d))
  rw [show value (diagonalFunction k H e) d =
    ordinalLeast k (fun y => ¬ y ∈ˢ diagonalExcluded H e d) from value_graph_on _ _ hd]
  intro heq
  apply hs.2.1
  refine mem_image.mpr ⟨value e i, hlabel, ?_⟩
  rw [bijection_inverse_value he.toRange hi]
  exact heq

/-- **Source:** Jech, Chapter 9, transfinite iteration in Lemma 9.23, p.119.
**Definition:** Recursively construct the function at each ordinal by applying the least-value diagonal rule to the actual earlier history and the selected injection at its domain.
**Rationale:** Each stage must eventually disagree with every earlier stage.
**Formalization:** Uses the verified internal-history ordinalRecursion operator; all prior values form an actual graph. -/
noncomputable def diagonalFamilyValue (k E a : V) : V :=
  ordinalRecursion (fun H => diagonalFunction k H (value E (dom H))) a

/-- **Source:** Jech, Chapter 9, recursive construction in Lemma 9.23, p.119.
**Statement:** At an ordinal stage, the recursive value is the diagonal function of the exact graph of its earlier values and that stage's selected injection.
**Proof:** Evaluate the ordinal-recursion equation and the graph-domain law.
**Formalization:** The history in the recurrence is the actual set-coded graph on the earlier ordinal. -/
theorem diagonalFamilyValue_equation (k E : V) {a : V} (ha : IsOrdinal a) :
    diagonalFamilyValue k E a = diagonalFunction k (graph a (diagonalFamilyValue k E)) (value E a) := by
  unfold diagonalFamilyValue
  rw [ordinalRecursion_equation _ ha, dom_graph]

/-- **Source:** Jech, Chapter 9, recursive function bounds in Lemma 9.23, p.119.
**Statement:** Every ordinal stage of the construction is an actual function from k to k.
**Proof:** Its recursive equation is an instance of the uniformly bounded diagonal-function construction.
**Formalization:** The output graph has exact domain k at every stage. -/
theorem diagonalFamilyValue_function {k : V} (hk : IsCardinal k) (E : V)
    {a : V} (ha : IsOrdinal a) : IsFunctionFrom (diagonalFamilyValue k E a) k k := by
  rw [diagonalFamilyValue_equation k E ha]
  exact diagonalFunction_function hk _ _

/-- **Source:** Jech, Chapter 9, pairwise eventual difference in Lemma 9.23, p.119.
**Statement:** At every stage below k-successor, the constructed function eventually differs from every earlier constructed function.
**Proof:** Past the successor of the earlier function's selected label, that label lies among the excluded indices at every coordinate.
**Formalization:** The bound is an explicit ordinal in k and the earlier history evaluation is an actual graph value. -/
theorem diagonalFamilyValue_eventuallyDifferent {k E a b : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k)
    (hE : ∀ c, c ∈ˢ cardinalSuccessor k → IsInjectionFrom (value E c) c k)
    (ha : a ∈ˢ cardinalSuccessor k) (hba : b ∈ˢ a) :
    IsEventuallyDifferentOn k (diagonalFamilyValue k E a) (diagonalFamilyValue k E b) := by
  have he := hE a ha
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hlabel := function_value_mem he.1 hba
  refine ⟨vsucc (value (value E a) b), hl.succ_mem hlabel, ?_⟩
  intro d hd hbound
  rw [diagonalFamilyValue_equation k E ((hartogs_ordinal k).mem ha)]
  have h := diagonalFunction_avoids (H := graph a (diagonalFamilyValue k E)) hk he hba hd
    (hbound _ (self_mem_vsucc _))
  rw [value_graph_on _ _ hba] at h
  exact h

private theorem eventuallyDifferent_ne {k f g : V} (h : IsEventuallyDifferentOn k f g) : f ≠ g := by
  obtain ⟨a, ha, hd⟩ := h
  intro he
  exact hd a ha (Subset.refl a) (congrArg (fun q => value q a) he)

private theorem eventuallyDifferent_swap {k f g : V} (h : IsEventuallyDifferentOn k f g) :
    IsEventuallyDifferentOn k g f := by
  obtain ⟨a, ha, hd⟩ := h
  exact ⟨a, ha, fun i hi hai he => hd i hi hai he.symm⟩

/-- **Source:** Jech, Chapter 9, distinct stages in Lemma 9.23, p.119.
**Statement:** The constructed functions at distinct stages below k-successor are unequal.
**Proof:** Ordinal comparison orders the stages, and eventual disagreement at the later stage rules out equality of the two graphs.
**Formalization:** This proves injectivity of the actual stage-to-function assignment. -/
theorem diagonalFamilyValue_injective {k E a b : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k)
    (hE : ∀ c, c ∈ˢ cardinalSuccessor k → IsInjectionFrom (value E c) c k)
    (ha : a ∈ˢ cardinalSuccessor k) (hb : b ∈ˢ cardinalSuccessor k)
    (he : diagonalFamilyValue k E a = diagonalFamilyValue k E b) : a = b := by
  rcases ((hartogs_ordinal k).mem ha).trichotomy ((hartogs_ordinal k).mem hb) with hab | heq | hba
  · exact (eventuallyDifferent_ne (diagonalFamilyValue_eventuallyDifferent hk hω hE hb hab) he.symm).elim
  · exact heq
  · exact (eventuallyDifferent_ne (diagonalFamilyValue_eventuallyDifferent hk hω hE ha hba) he).elim

/-- **Source:** Jech, Chapter 9, the family in Lemma 9.23, p.119.
**Definition:** The diagonal family is the actual image of all stages below the cardinal successor under the recursive function assignment.
**Rationale:** Distinct stages give distinct eventually different functions.
**Formalization:** Replacement constructs one internal set of function graphs. -/
noncomputable def diagonalFamily (k E : V) : V :=
  image (diagonalFamilyValue k E) (cardinalSuccessor k)

/-- **Source:** Jech, Chapter 9, common function-space bound in Lemma 9.23, p.119.
**Statement:** Every member of the diagonal family is an actual function from k to k.
**Proof:** Every family member is a recursive value at an ordinal stage, where the function-domain and range theorem applies.
**Formalization:** The entire family is bounded by the actual internal functionSet k k. -/
theorem diagonalFamily_subset_functionSet {k : V} (hk : IsCardinal k) (E : V) :
    diagonalFamily k E ⊆ˢ functionSet k k := by
  intro f hf
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
  exact mem_functionSet.mpr (diagonalFamilyValue_function hk E ((hartogs_ordinal k).mem ha))

/-- **Source:** Jech, Chapter 9, exact family size in Lemma 9.23, p.119.
**Statement:** With valid selected index injections, the diagonal family is equinumerous with k-successor.
**Proof:** The stage assignment is injective by eventual disagreement and onto its actual image by definition.
**Formalization:** The bijection is the actual graph of the recursive assignment on the successor ordinal. -/
theorem diagonalFamily_equinumerous {k E : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k)
    (hE : ∀ c, c ∈ˢ cardinalSuccessor k → IsInjectionFrom (value E c) c k) :
    EquinumerousSets (diagonalFamily k E) (cardinalSuccessor k) := by
  apply EquinumerousSets.symm
  refine ⟨graph (cardinalSuccessor k) (diagonalFamilyValue k E), graph_isBijectionFrom
    (fun a ha => mem_image.mpr ⟨a, ha, rfl⟩) ?_ ?_⟩
  · intro a b ha hb he
    exact diagonalFamilyValue_injective hk hω hE ha hb he
  · intro f hf
    obtain ⟨a, ha, he⟩ := mem_image.mp hf
    exact ⟨a, ha, he.symm⟩

/-- **Source:** Jech, Chapter 9, pairwise difference of the full family in Lemma 9.23, p.119.
**Statement:** Distinct members of the diagonal family are eventually different on k.
**Proof:** Recover their stage indices and compare them; the later-stage avoidance theorem gives eventual disagreement in the required orientation.
**Formalization:** Uses the exact Chapter 8 eventual-difference predicate. -/
theorem diagonalFamily_eventuallyDifferent {k E : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k)
    (hE : ∀ c, c ∈ˢ cardinalSuccessor k → IsInjectionFrom (value E c) c k) :
    IsEventuallyDifferentFamily k (diagonalFamily k E) := by
  intro f hf g hg hne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hg
  rcases ((hartogs_ordinal k).mem ha).trichotomy ((hartogs_ordinal k).mem hb) with hab | heq | hba
  · exact eventuallyDifferent_swap (diagonalFamilyValue_eventuallyDifferent hk hω hE hb hab)
  · exact (hne (congrArg (diagonalFamilyValue k E) heq)).elim
  · exact diagonalFamilyValue_eventuallyDifferent hk hω hE ha hba

/-- **Source:** Jech, Chapter 9, Definition 9.22 applied to Lemma 9.23, pp.118–119.
**Statement:** The diagonal family is an almost disjoint family of functions on k.
**Proof:** Every member has exact domain k, and each agreement set lies below the eventual-difference threshold.
**Formalization:** Small agreement is proved directly, so regularity is unnecessary for this constructed family. -/
theorem diagonalFamily_almostDisjoint {k E : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k)
    (hE : ∀ c, c ∈ˢ cardinalSuccessor k → IsInjectionFrom (value E c) c k) :
    IsAlmostDisjointFunctionFamily k (diagonalFamily k E) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    have hfun := mem_functionSet.mp (diagonalFamily_subset_functionSet hk E f hf)
    exact ⟨hfun.1, hfun.2.1⟩
  · intro f hf g hg hne
    exact eventuallyDifferent_small_agreement hk (diagonalFamily_eventuallyDifferent hk hω hE f hf g hg hne)

/-- **Source:** Jech, Chapter 9, Lemma 9.23, p.119, stronger eventually-different form.
**Statement:** Under explicit AC, every infinite cardinal admits a k-successor-sized family of functions k to k which are pairwise eventually different and hence almost disjoint.
**Proof:** Select the bounded index-injection family once and apply the actual diagonal recursion; the stage graph gives the exact family bijection.
**Formalization:** Common codomain, eventual difference, small agreement, and exact size are all proved for the same internal family.
**Axiom note:** AC appears only in the simultaneous selection of index injections. -/
theorem eventuallyDifferent_successor_family (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    ∃ F, F ⊆ˢ functionSet k k ∧ IsEventuallyDifferentFamily k F ∧
      IsAlmostDisjointFunctionFamily k F ∧ EquinumerousSets F (cardinalSuccessor k) := by
  obtain ⟨E, _, hE⟩ := successor_injection_family hAC k
  exact ⟨diagonalFamily k E, diagonalFamily_subset_functionSet hk E,
    diagonalFamily_eventuallyDifferent hk hω hE, diagonalFamily_almostDisjoint hk hω hE,
    diagonalFamily_equinumerous hk hω hE⟩

/-- **Source:** Jech, Chapter 9, Lemma 9.23, p.119.
**Statement:** Under explicit AC, every regular cardinal k has an almost disjoint family of exactly k-successor functions from k to k.
**Proof:** Specialize the stronger infinite-cardinal eventually-different construction and normalize its actual family bijection.
**Formalization:** The source's regular-cardinal context entails infinitude through the existing IsRegularCardinal predicate. -/
theorem lemma_9_23 (hAC : AxiomOfChoice V) {k : V} (hk : IsRegularCardinal k) :
    ∃ F, F ⊆ˢ functionSet k k ∧ IsAlmostDisjointFunctionFamily k F ∧
      cardinality hAC F = cardinalSuccessor k := by
  obtain ⟨F, hF, _, hd, he⟩ := eventuallyDifferent_successor_family hAC hk.1 hk.2.1
  exact ⟨F, hF, hd, cardinality_eq_of_cardinal hAC (cardinalSuccessor_isCardinal k) he⟩

/-!
## A successor-sized family of almost disjoint sets

The unnumbered consequence preceding Lemma 9.23 now follows. For
every infinite cardinal $\kappa$, there is an almost disjoint family
of $\kappa^+$ subsets of $\kappa$, without any assumption about
$2^{<\kappa}$.

<details class="proof" markdown="1">
<summary>Proof of the set-family consequence</summary>

Regard each constructed function as its actual graph, a
$\kappa$-sized subset of $\kappa\times\kappa$. Graph
intersections have the sizes of the corresponding agreement sets,
so these graphs form an almost disjoint family on the square.
Transport them through the proved internal bijection
$\kappa\times\kappa\cong\kappa$. Injection transport
preserves member sizes, small intersections, and the exact
$\kappa^+$ number of members.

</details>
-/

/-- **Source:** Jech, Chapter 9, unnumbered consequence before Definition 9.22, p.118, derived from Lemma 9.23.
**Statement:** Under explicit AC, every infinite cardinal k has an almost disjoint family of exactly k-successor subsets of k, each of size k.
**Proof:** Regard the eventually-different functions as almost disjoint graph subsets of the cardinal square, then transport that family through the actual square bijection.
**Formalization:** Uses no continuum hypothesis or bounded-power hypothesis; the final family, its members, and all size witnesses are internal sets. -/
theorem almostDisjoint_successor_set_family (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    ∃ F, IsAlmostDisjointFamilyOn k k F ∧ cardinality hAC F = cardinalSuccessor k := by
  obtain ⟨F, hF, _, hd, hsize⟩ := eventuallyDifferent_successor_family hAC hk hω
  have hgraphs := almostDisjointFunctionFamily_graphs hF hd
  obtain ⟨e, he⟩ := infinite_cardinal_square hk hω
  have hei : IsInjectionFrom e (prod k k) k := ⟨he.1, he.2.1⟩
  refine ⟨image (fun X => image (value e) X) F, almostDisjointFamily_image hei hgraphs, ?_⟩
  apply cardinality_eq_of_cardinal hAC (cardinalSuccessor_isCardinal k)
  exact (subsetFamily_image_equinumerous hei hgraphs.1).symm.trans hsize

end Jech.Chapter09
