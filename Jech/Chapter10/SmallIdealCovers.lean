import Jech.Chapter10.CompleteFilterTransport
import Jech.Chapter07.FunctionPartitions

/-!
# Turning a small cover into null fibres

## The first containing member gives a label

In Lemma 10.5 a small family of ideal members has a union outside
the ideal. The source says that the family may be made disjoint.
Here is the actual construction behind that step.

Enumerate the family $H$ by a cardinal $\gamma<\kappa$, and write
its members as $X_i$ for $i<\gamma$. For a point $x$ in their union,
let $f(x)$ be the **least** $i$ with $x\in X_i$. Then

$$f^{-1}[\{i\}]\subseteq X_i.$$

Thus each fibre belongs to the ideal by downward closure. Different
fibres are disjoint and together they cover the original union.
Some labels may be unused; the actual nonempty fibres form the
partition, while retaining all of $\gamma$ as the target is often
more convenient for transport.

This argument uses no additional Choice. A family of size less than
an internal cardinal is already well-orderable. The enumerating
bijection is obtained from that size bound, and the point label is
uniquely determined by the ordinal least-element property. There is
no selection of one point from each part.

<details class="proof" markdown="1">
<summary>Proof of the small-fibre construction</summary>

For each $x\in\bigcup H$, union membership supplies a member of
$H$ containing $x$. The enumeration supplies an index for that
member. Its ordinal domain has a least such index, so Replacement
forms the label graph on $\bigcup H$. Evaluation of this graph
shows that a point with label $i$ lies in $X_i$.

If an ideal fails $\kappa$-completeness, unpack that failure to get
a family $H\subseteq I$ of size less than $\kappa$ whose union
is not in $I$. This union is still a subset of the carrier, since
every ideal member is. Apply the label construction and downward
closure to all fibres. The family of nonempty fibres is an image of
the range of $f$, hence also has size less than $\kappa$. This
gives both the function used for transport and the genuine partition
described in the source.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, disjointification and label map preceding (10.9), p.128.
**Statement:** A family smaller than a cardinal admits an actual map from its union to a smaller cardinal, with every fibre contained in a family member.
**Proof:** Enumerate the family by a smaller cardinal and give each point its least containing index.
**Formalization:** Constructs the internal graph; unused labels have empty fibres and no surjectivity is asserted.
**Axiom note:** The size bound supplies well-orderability, so no additional Choice is used. -/
theorem small_family_disjointifying_map {H k : V} (hk : IsCardinal k)
    (hsmall : CardinalLT H k) :
    ∃ a, IsCardinal a ∧ a ∈ˢ k ∧ ∃ f, IsFunctionFrom f (sUnion H) a ∧
      ∀ i, i ∈ˢ a → ∃ X, X ∈ˢ H ∧ inverseImage f (sing i) ⊆ˢ X := by
  classical
  obtain ⟨a, ha, hak, e, he⟩ := small_family_cardinal_enumeration hk hsmall
  have hfirst : ∀ x, x ∈ˢ sUnion H → ∃ i, i ∈ˢ a ∧ x ∈ˢ value e i ∧
      ∀ j, j ∈ˢ a → x ∈ˢ value e j → j = i ∨ i ∈ˢ j := by
    intro x hx
    obtain ⟨X, hX, hxX⟩ := mem_sUnion.mp hx
    obtain ⟨j, hj, hej⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hX
    exact ha.ordinal.2.least_of_predicate (fun i => x ∈ˢ value e i)
      ⟨j, hj, hej.symm ▸ hxX⟩
  let label : V → V := fun x =>
    if hx : x ∈ˢ sUnion H then Classical.choose (hfirst x hx) else empty
  have hlabel : ∀ x, x ∈ˢ sUnion H → label x ∈ˢ a := by
    intro x hx
    simpa only [label, dite_eq_left hx] using (Classical.choose_spec (hfirst x hx)).1
  have hcontains : ∀ x, x ∈ˢ sUnion H → x ∈ˢ value e (label x) := by
    intro x hx
    simpa only [label, dite_eq_left hx] using (Classical.choose_spec (hfirst x hx)).2.1
  let f := graph (sUnion H) label
  have hf : IsFunctionFrom f (sUnion H) a := graph_isFunctionFrom hlabel
  refine ⟨a, ha, hak, f, hf, ?_⟩
  intro i hi
  refine ⟨value e i, function_value_mem he.1 hi, ?_⟩
  intro x hx
  have hxf := (preimage_mem_iff hf).mp hx
  have hli : label x = i := by
    have hv := mem_sing.mp hxf.2
    rwa [value_graph_on _ _ hxf.1] at hv
  exact hli ▸ hcontains x hxf.1

/-- **Source:** Jech, Chapter 10, small label carrier in both parts of Lemma 10.5, pp.128–129.
**Statement:** An ideal failing kappa-completeness admits a positive carrier subset and a map from it to a smaller cardinal with all fibres in the ideal.
**Proof:** Take a small ideal family whose union is positive, apply first-index disjointification, and use downward closure.
**Formalization:** Returns the actual positive subset and function, with explicit carrier and fibre conditions. -/
theorem not_kappaCompleteIdeal_small_map {I S k : V} (hk : IsCardinal k)
    (hI : IsIdealOn I S) (hnc : ¬ IsKappaCompleteIdealOn I S k) :
    ∃ A, A ⊆ˢ S ∧ ¬ A ∈ˢ I ∧ ∃ a, IsCardinal a ∧ a ∈ˢ k ∧
      ∃ f, IsFunctionFrom f A a ∧ ∀ i, i ∈ˢ a → inverseImage f (sing i) ∈ˢ I := by
  have hex : ∃ H, H ⊆ˢ I ∧ CardinalLT H k ∧ ¬ sUnion H ∈ˢ I := by
    apply Classical.byContradiction
    intro hn
    apply hnc
    refine ⟨hI, ?_⟩
    intro H hH hs
    exact Classical.byContradiction (fun hno => hn ⟨H, hH, hs, hno⟩)
  obtain ⟨H, hHI, hsmall, hpos⟩ := hex
  have hAS : sUnion H ⊆ˢ S := by
    intro x hx
    obtain ⟨X, hX, hxX⟩ := mem_sUnion.mp hx
    exact hI.mem_subset (hHI X hX) x hxX
  obtain ⟨a, ha, hak, f, hf, hparts⟩ := small_family_disjointifying_map hk hsmall
  refine ⟨sUnion H, hAS, hpos, a, ha, hak, f, hf, ?_⟩
  intro i hi
  obtain ⟨X, hX, hsub⟩ := hparts i hi
  exact hI.downwards (hHI X hX) hsub

/-- **Source:** Jech, Chapter 10, actual small partition of the positive union in Lemma 10.5, p.128.
**Statement:** Failure of ideal kappa-completeness gives a positive carrier subset partitioned into fewer than kappa ideal members.
**Proof:** Use the nonempty fibre partition of the first-index map and bound its size by the smaller target cardinal.
**Formalization:** Empty fibres are omitted and all partition clauses concern the actual internal family. -/
theorem not_kappaCompleteIdeal_small_partition {I S k : V} (hk : IsCardinal k)
    (hI : IsIdealOn I S) (hnc : ¬ IsKappaCompleteIdealOn I S k) :
    ∃ A, A ⊆ˢ S ∧ ¬ A ∈ˢ I ∧ ∃ P, IsPartition P A ∧ CardinalLT P k ∧ P ⊆ˢ I := by
  obtain ⟨A, hAS, hpos, a, _ha, hak, f, hf, hsmall⟩ :=
    not_kappaCompleteIdeal_small_map hk hI hnc
  have hr := cardinalLE_of_subset hf.2.2
  have hrk : CardinalLT (ran f) k := cardinalLT_iff.mpr
    ⟨hr.trans (cardinalLE_of_subset (hk.ordinal.subset_of_mem hak)),
      fun h => hk.not_cardinalLE_smaller hak (h.trans hr)⟩
  refine ⟨A, hAS, hpos, functionFibres f, functionFibres_isPartition hf,
    cardinalSmall_image hk hrk (fun i => inverseImage f (sing i)), ?_⟩
  intro X hX
  obtain ⟨i, hi, rfl⟩ := mem_functionFibres.mp hX
  exact hsmall i (hf.2.2 i hi)

end Jech.Chapter10
