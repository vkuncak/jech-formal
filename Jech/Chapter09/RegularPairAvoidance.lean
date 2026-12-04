import Jech.Chapter09.LargeForwardNeighbours
import Jech.Chapter05.StrongLimits
import Jech.Chapter05.BoundedPowers

/-!
# Avoiding small neighborhoods at a regular cardinal

## The regular-cardinal case of Theorem 9.7

Suppose $S\subseteq\kappa$ has size $\kappa$ and every forward
color-one neighborhood inside $S$ has size below $\kappa$:

$$\forall x\in S\quad |B_x\cap S|<\kappa.\tag{9.7}$$

When $\kappa$ is regular, recursively choose an increasing sequence
of length $\kappa$ in $S$ whose pairs all have color zero. At a
stage below $\kappa$, fewer than $\kappa$ points have been chosen.
Each chosen point excludes its forward color-one neighbors and all
points at or below itself. Regularity says that the union of these
excluded sets still has size below $\kappa$, so it cannot exhaust $S$.

<details class="proof" markdown="1">
<summary>The actual recursive avoidance construction</summary>

For a previously chosen point $x$, form the internal block

$$D_x=(x+1)\cup\{y\in S:x<y\text{ and }f(\{x,y\})=1\}.$$

Both parts have size below the regular cardinal. The first part does
because an infinite cardinal is a limit ordinal and $x<\kappa$;
the second part does by the case hypothesis. Their union is small.
An earlier history is an actual graph. Replace its domain by the
corresponding family of blocks and take that family's union.
The regular small-union theorem bounds this whole blocked set.

Take the least ordinal in $S$ outside it. Transfinite induction proves
that this rule always succeeds below $\kappa$. Avoiding $x+1$ makes
the new point strictly later than $x$, and avoiding the forward
color-one neighborhood makes their pair have color zero. The graph
of all recursive values is therefore an increasing bijection onto
its image, giving the exact cardinal and ordinal target.

This argument explicitly uses regularity. The singular-cardinal
case requires the separate block-gluing argument later in the
source; it is not asserted by this module.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem le_lt_mem {a b k : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hk : IsOrdinal k) (hab : a ⊆ˢ b) (hbk : b ∈ˢ k) : a ∈ˢ k := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbk
  · exact hk.transitive _ _ hbk hm

private theorem small_label_iff (hAC : AxiomOfChoice V) {X k : V} (hk : IsCardinal k) :
    CardinalLT X k ↔ cardinality hAC X ∈ˢ k := by
  rw [← cardinality_lt_iff hAC, cardinality_of_cardinal hAC hk]

private theorem pair_finite (A B : V) : FiniteSet (upair A B) := by
  have he : binUnion (sing A) (sing B) = upair A B := by
    apply ext
    intro x
    simp only [mem_binUnion, mem_sing, mem_upair]
  exact he ▸ finiteSet_binUnion (finiteSet_singleton A) (finiteSet_singleton B)

private theorem small_binUnion (hAC : AxiomOfChoice V) {k A B : V}
    (hk : IsRegularCardinal k) (hA : CardinalLT A k) (hB : CardinalLT B k) :
    CardinalLT (binUnion A B) k := by
  apply (small_label_iff hAC hk.1).mpr
  apply regular_smallUnion_closed hAC hk
  · exact hk.2.1 _ ((finiteSet_iff_cardinality_mem_omega hAC).mp (pair_finite A B))
  · intro X hX
    rcases mem_upair.mp hX with he | he
    · exact he ▸ (small_label_iff hAC hk.1).mp hA
    · exact he ▸ (small_label_iff hAC hk.1).mp hB

/-- **Source:** Jech, Chapter 9, the regular small-union estimate in Theorem 9.7, p.112.
**Statement:** A family of small sets indexed by an ordinal below a regular cardinal has a small actual union.
**Proof:** Replacement bounds the family's cardinality by the index ordinal, and the established regular small-union theorem applies.
**Formalization:** Both the family image and its union are internal sets; AC is passed explicitly to cardinality and regular-union arguments. -/
theorem regular_small_image_union (hAC : AxiomOfChoice V) {k a : V}
    (hk : IsRegularCardinal k) (ha : a ∈ˢ k) (F : V → V)
    (hF : ∀ b, b ∈ˢ a → CardinalLT (F b) k) :
    CardinalLT (sUnion (image F a)) k := by
  apply (small_label_iff hAC hk.1).mpr
  apply regular_smallUnion_closed hAC hk
  · exact le_lt_mem (cardinality_isCardinal hAC (image F a)).ordinal
      (cardinality_isCardinal hAC a).ordinal hk.1.ordinal
      (cardinality_image_le hAC a F) (cardinality_ordinal_lt hAC hk.1.ordinal ha)
  · intro X hX
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hX
    exact (small_label_iff hAC hk.1).mp (hF b hb)

/-- **Source:** Jech, Chapter 9, choosing a new point in Theorem 9.7, p.112.
**Statement:** A set of full cardinal size has a point outside every set of strictly smaller size.
**Proof:** Otherwise inclusion would give an injection of the large cardinal into the smaller set, contradicting strict cardinal comparison.
**Formalization:** The argument only uses the supplied internal size witnesses and requires no additional Choice. -/
theorem full_size_escapes_small {S B k : V} (hS : EquinumerousSets S k)
    (hB : CardinalLT B k) : ∃ x, x ∈ˢ S ∧ ¬ x ∈ˢ B := by
  apply Classical.byContradiction
  intro hnone
  have hSB : S ⊆ˢ B := by
    intro x hx
    exact Classical.byContradiction (fun hnot => hnone ⟨x, hx, hnot⟩)
  exact (cardinalLT_iff.mp hB).2 (hS.symm.cardinalLE.trans (cardinalLE_of_subset hSB))

/-- **Source:** Jech, Chapter 9, the regular-case forbidden points in Theorem 9.7.
**Definition:** A chosen point blocks every point at or below it and every forward color-one neighbor in the large carrier.
**Rationale:** Avoiding the block enforces both strict increase and color zero.
**Formalization:** The block is an actual binary union of internal sets. -/
noncomputable def pairAvoidanceBlock (S f x : V) : V :=
  binUnion (vsucc x) (forwardOneNeighbours S f x)

/-- **Source:** Jech, Chapter 9, regular-case block bounds in Theorem 9.7.
**Statement:** Each forbidden block has size below the regular infinite cardinal when its forward neighborhood does.
**Proof:** The ordinal successor of a carrier point stays below the infinite cardinal, and the union of these two small sets is small.
**Formalization:** The successor-ordinal bound and the finite-union bound are both proved dependencies. -/
theorem pairAvoidanceBlock_small (hAC : AxiomOfChoice V) {k S f x : V}
    (hk : IsRegularCardinal k) (hS : S ⊆ˢ k) (hx : x ∈ˢ S)
    (hsmall : CardinalLT (forwardOneNeighbours S f x) k) :
    CardinalLT (pairAvoidanceBlock S f x) k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  exact small_binUnion hAC hk
    ((small_label_iff hAC hk.1).mpr
      (cardinality_ordinal_lt hAC hk.1.ordinal (hlim.succ_mem (hS x hx)))) hsmall

/-- **Source:** Jech, Chapter 9, earlier-stage exclusions in Theorem 9.7.
**Definition:** The blocked set of a history is the union of the forbidden blocks associated with its earlier values.
**Rationale:** The domain, rather than an external collection of past choices, indexes all exclusions.
**Formalization:** Replacement over the actual graph domain and Union construct the blocked set. -/
noncomputable def pairBlockedHistory (S f h : V) : V :=
  sUnion (image (fun a => pairAvoidanceBlock S f (value h a)) (dom h))

/-- **Source:** Jech, Chapter 9, the regular-case transfinite sequence in Theorem 9.7.
**Definition:** At each ordinal stage choose the least point of the large carrier outside the blocked set of the earlier history.
**Rationale:** Leastness makes the recursive step canonical once existence is established.
**Formalization:** Uses the previously proved class recursion; only its bounded graph below the given cardinal is used in the theorem. -/
noncomputable def pairAvoidanceValue (k S f : V) : V → V :=
  ordinalRecursion (fun h => ordinalLeast k (fun x => x ∈ˢ S ∧ ¬ x ∈ˢ pairBlockedHistory S f h))

/-- **Source:** Jech, Chapter 9, regular-case recursion equation in Theorem 9.7.
**Statement:** The recursive value is the least allowed point relative to the exact graph of all preceding values.
**Proof:** Apply the verified ordinal recursion equation.
**Formalization:** The earlier graph is internal even though the recursive assignment represents a class operation. -/
theorem pairAvoidanceValue_equation (k S f : V) {a : V} (ha : IsOrdinal a) :
    pairAvoidanceValue k S f a = ordinalLeast k (fun x => x ∈ˢ S ∧
      ¬ x ∈ˢ pairBlockedHistory S f (graph a (pairAvoidanceValue k S f))) :=
  ordinalRecursion_equation _ ha

/-- **Source:** Jech, Chapter 9, the regular-case recursion invariant in Theorem 9.7, p.112.
**Statement:** Every recursive value below the regular cardinal lies in the large carrier, is greater than every earlier value, and has color zero with every earlier value.
**Proof:** The indexed union of all earlier small blocks is small, so it misses a carrier point. Leastness selects one; avoiding each block gives the order and color equations.
**Formalization:** Transfinite induction verifies the totalized recursive rule at every stage where it is used, with explicit AC in the small-union estimate. -/
theorem pairAvoidanceValue_spec (hAC : AxiomOfChoice V) {k S f : V}
    (hk : IsRegularCardinal k) (hS : S ⊆ˢ k) (hsize : EquinumerousSets S k)
    (hf : IsColoring f k (vsucc (vsucc empty)) (vsucc (vsucc empty)))
    (hsmall : ∀ x, x ∈ˢ S → CardinalLT (forwardOneNeighbours S f x) k) :
    ∀ a, a ∈ˢ k → pairAvoidanceValue k S f a ∈ˢ S ∧
      ∀ b, b ∈ˢ a → pairAvoidanceValue k S f b ∈ˢ pairAvoidanceValue k S f a ∧
        value f (upair (pairAvoidanceValue k S f b) (pairAvoidanceValue k S f a)) = empty := by
  let F := pairAvoidanceValue k S f
  have hall : ∀ a, IsOrdinal a → a ∈ˢ k → F a ∈ˢ S ∧
      ∀ b, b ∈ˢ a → F b ∈ˢ F a ∧ value f (upair (F b) (F a)) = empty := by
    apply ordinal_induction
    intro a ha ih hak
    have hprev : ∀ b, b ∈ˢ a → F b ∈ˢ S :=
      fun b hb => (ih b hb (hk.1.ordinal.transitive _ _ hak hb)).1
    let H := graph a F
    have hblock : CardinalLT (pairBlockedHistory S f H) k := by
      unfold pairBlockedHistory
      rw [show dom H = a from dom_graph a F]
      apply regular_small_image_union hAC hk hak
      intro b hb
      rw [show value H b = F b from value_graph_on a F hb]
      exact pairAvoidanceBlock_small hAC hk hS (hprev b hb) (hsmall _ (hprev b hb))
    obtain ⟨x, hxS, hxnot⟩ := full_size_escapes_small hsize hblock
    have hleast := (ordinalLeast_spec hk.1.ordinal
      (fun x => x ∈ˢ S ∧ ¬ x ∈ˢ pairBlockedHistory S f H)
      ⟨x, hS x hxS, hxS, hxnot⟩).2.1
    have hvalue : F a = ordinalLeast k (fun x => x ∈ˢ S ∧ ¬ x ∈ˢ pairBlockedHistory S f H) :=
      pairAvoidanceValue_equation k S f ha
    have hallowed : F a ∈ˢ S ∧ ¬ F a ∈ˢ pairBlockedHistory S f H := hvalue.symm ▸ hleast
    refine ⟨hallowed.1, ?_⟩
    intro b hb
    have hnot : ¬ F a ∈ˢ pairAvoidanceBlock S f (F b) := by
      intro hbad
      apply hallowed.2
      apply mem_sUnion.mpr
      refine ⟨pairAvoidanceBlock S f (F b), mem_image.mpr ⟨b, ?_, ?_⟩, hbad⟩
      · exact (dom_graph a F).symm ▸ hb
      · rw [show value H b = F b from value_graph_on a F hb]
    have hlt : F b ∈ˢ F a := by
      rcases (hk.1.ordinal.mem (hS _ (hprev b hb))).trichotomy
        (hk.1.ordinal.mem (hS _ hallowed.1)) with h | h | h
      · exact h
      · exact (hnot (mem_binUnion.mpr (Or.inl (mem_vsucc.mpr (Or.inr h.symm))))).elim
      · exact (hnot (mem_binUnion.mpr (Or.inl (mem_vsucc.mpr (Or.inl h))))).elim
    refine ⟨hlt, ?_⟩
    have hne : F b ≠ F a := fun he =>
      (hk.1.ordinal.mem (hS _ hallowed.1)).not_mem_self (he ▸ hlt)
    have hc := function_value_mem hf (mem_subsetsOfSize_two.mpr
      ⟨F b, hS _ (hprev b hb), F a, hS _ hallowed.1, hne, rfl⟩)
    rcases mem_two_iff.mp hc with hz | ho
    · exact hz
    · exact (hnot (mem_binUnion.mpr (Or.inr
        (mem_forwardOneNeighbours.mpr ⟨hallowed.1, hlt, ho⟩)))).elim
  exact fun a ha => hall a (hk.1.ordinal.mem ha) ha

/-- **Source:** Jech, Chapter 9, regular-cardinal conclusion in Theorem 9.7, p.112.
**Statement:** A full-sized carrier with only small forward color-one neighborhoods contains a color-zero subset of exact order type the regular cardinal.
**Proof:** The graph of the verified recursive avoidance values is increasing and onto its internal image; its pair equations give color zero throughout that image.
**Formalization:** Returns an internal subset, a bijection proving its full cardinality, and an exact order-isomorphism graph. -/
theorem regular_small_forward_zero (hAC : AxiomOfChoice V) {k S f : V}
    (hk : IsRegularCardinal k) (hS : S ⊆ˢ k) (hsize : EquinumerousSets S k)
    (hf : IsColoring f k (vsucc (vsucc empty)) (vsucc (vsucc empty)))
    (hsmall : ∀ x, x ∈ˢ S → CardinalLT (forwardOneNeighbours S f x) k) :
    ∃ H, H ⊆ˢ S ∧ EquinumerousSets H k ∧ OrderIsomorphic Mem Mem H k ∧
      IsMonochromaticOn f H (vsucc (vsucc empty)) empty := by
  let F := pairAvoidanceValue k S f
  let H := image F k
  have hspec := pairAvoidanceValue_spec hAC hk hS hsize hf hsmall
  have hHS : H ⊆ˢ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (hspec a ha).1
  have hiso := graph_isomorphism_of_increasing_surjective hk.1.ordinal.wellOrder.toLinearOrderOn
    (hk.1.ordinal.wellOrder.toLinearOrderOn.toIsStrictOrderOn.mono (Subset.trans hHS hS)) F
    (fun a ha => mem_image.mpr ⟨a, ha, rfl⟩)
    (fun a _ b hb hab => ((hspec b hb).2 a hab).1)
    (by intro x hx; obtain ⟨a, ha, he⟩ := mem_image.mp hx; exact ⟨a, ha, he.symm⟩)
  refine ⟨H, hHS, (show EquinumerousSets k H from ⟨graph k F, hiso.1⟩).symm,
    ⟨inverse (graph k F), hiso.inverse⟩, ?_⟩
  apply monochromatic_pairs_iff.mpr
  intro x hx y hy hne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rcases (hk.1.ordinal.mem ha).trichotomy (hk.1.ordinal.mem hb) with hab | he | hba
  · exact ((hspec b hb).2 a hab).2
  · exact (hne (congrArg F he)).elim
  · rw [upair_comm]
    exact ((hspec a ha).2 b hba).2

/-- **Source:** Jech, Chapter 9, the two main cases and equation (9.7) in Theorem 9.7, p.112.
**Statement:** Either every full-sized subset has a full-sized forward color-one neighborhood, or some full-sized subset has only strictly smaller such neighborhoods.
**Proof:** Negate the first condition; every neighborhood already injects into the ambient carrier, so failure of full size is exactly strict cardinal smallness.
**Formalization:** The second case returns the actual large carrier and every internal strict-size witness. -/
theorem forward_neighbourhood_dichotomy (k f : V) :
    HasLargeForwardPoint k f ∨
      ∃ S, S ⊆ˢ k ∧ EquinumerousSets S k ∧
        ∀ x, x ∈ˢ S → CardinalLT (forwardOneNeighbours S f x) k := by
  classical
  by_cases hlarge : HasLargeForwardPoint k f
  · exact Or.inl hlarge
  · have hbad : ∃ S, S ⊆ˢ k ∧ EquinumerousSets S k ∧
        ¬ ∃ x, x ∈ˢ S ∧ EquinumerousSets (forwardOneNeighbours S f x) k := by
      apply Classical.byContradiction
      intro hnone
      apply hlarge
      intro S hS hsize
      exact Classical.byContradiction (fun hnot => hnone ⟨S, hS, hsize, hnot⟩)
    obtain ⟨S, hS, hsize, hbad⟩ := hbad
    refine Or.inr ⟨S, hS, hsize, ?_⟩
    intro x hx
    exact ⟨cardinalLE_of_subset (Subset.trans sep_subset hS),
      fun he => hbad ⟨x, hx, he⟩⟩

/-- **Source:** Jech, Chapter 9, Theorem 9.7 for regular infinite cardinals, p.112.
**Statement:** Every regular infinite cardinal satisfies the asymmetric pair relation with itself in color zero and omega in color one.
**Proof:** The large-neighborhood case gives the increasing color-one omega-range; its failure supplies the small-neighborhood carrier for the verified regular avoidance recursion.
**Formalization:** Both alternatives have actual subset and exact ordinal-isomorphism witnesses. The singular case is intentionally a separate obligation. -/
theorem dushnik_miller_regular (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) : AsymmetricPartitionRelation k k omega (vsucc (vsucc empty)) := by
  intro f hf
  rcases forward_neighbourhood_dichotomy k f with hlarge | ⟨S, hS, hsize, hsmall⟩
  · exact Or.inr (large_forward_point_omega hk.1.ordinal hlarge)
  · obtain ⟨H, hHS, _, htype, hmono⟩ := regular_small_forward_zero hAC hk hS hsize hf hsmall
    exact Or.inl ⟨H, Subset.trans hHS hS, htype, hmono⟩

end Jech.Chapter09
