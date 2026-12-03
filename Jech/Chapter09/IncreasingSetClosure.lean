import Jech.Chapter05.UnionBounds
import Jech.Chapter03.Cofinality
import Jech.Chapter09.SmallSetRemoval

/-!
# Transfinite closure under a bounded witness rule

The reflected-pattern construction in Erdős–Rado starts with a set
of a prescribed size and repeatedly adds witnesses. At a limit stage
it takes the union of the earlier stages. The following construction
isolates the set-theoretic part of that argument.

For a seed $S$ and a set operation $G$, put

$$A_\alpha=S\cup\bigcup_{\beta<\alpha}G(A_\beta).$$

This formula is a direct ordinal recursion on the actual graph of
earlier stages. It makes the stages increasing even before imposing
any condition on $G$. Every $G(A_\beta)$ is included at the next stage.
When $G$ itself includes its input, the successor equation becomes
$A_{\alpha+1}=G(A_\alpha)$; at every positive limit the stage is
exactly the union of its predecessors.

Suppose the seed has size at most an infinite cardinal $\mu$, and
applying $G$ to a set containing the seed and of size at most $\mu$
preserves that bound. Then every stage indexed by an ordinal at most
$\mu$ also has size at most $\mu$. The estimate uses the actual family
of earlier rule values and the infinite-cardinal union theorem; no
regularity of $\mu$ is required.

## Why a small subset appears at one stage

A second fact controls the final closure. Let a chain be indexed by a
regular infinite cardinal $\theta$. Any subset of its union with size
below $\theta$ is already included in one stage. Give each of its
points its least entry index. These indices form an actual set of size
below $\theta$, hence a bounded subset by regularity. The stage at their
supremum contains them all.

In Erdős–Rado, $\theta=\lambda^+$ and the relevant subsets have size
at most $\lambda$. Their reflected patterns are therefore handled at
some earlier stage, and their witnesses appear before the final union.

<details class="proof" markdown="1">
<summary>Recursion, stage bounds, and absorption</summary>

Replacement forms the range of each earlier history and its image
under $G$; Union and binary union give the next set. Inclusion of
index ordinals gives inclusion of these exact history images. At a
positive limit, a witness added after stage $\beta$ is already in
stage $\beta+1$, still below that limit.

For cardinality, use ordinal induction. The family of earlier rule
values has size at most its index ordinal and hence at most $\mu$;
each member has size at most $\mu$ by induction and the rule bound.
The union and the seed remain of size at most $\mu$.

For absorption, the least entry index is a uniquely specified ordinal,
so the index graph needs no independent selection. Explicit AC is used
only for the cardinal estimate on its Replacement image and in the
stated general cardinal union theorem.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def increasingSetRule (S : V) (G : V → V) (f : V) : V :=
  binUnion S (sUnion (image G (ran f)))

/-- **Source:** Jech, Chapter 9, the transfinite reflected-pattern closure in Theorem 9.6, p.111.
**Definition:** Starting with a seed, a stage contains the seed together with every earlier rule value.
**Rationale:** This cumulative recursion supports arbitrary bounded witness-adjoining operations and makes increasingness explicit.
**Formalization:** The ordinal recursion receives an actual internal history graph; Replacement and Union construct each stage. -/
noncomputable def increasingSetStage (S : V) (G : V → V) (a : V) : V :=
  ordinalRecursion (increasingSetRule S G) a

/-- **Source:** Jech, Chapter 9, the recursive stage equation for the closure in Theorem 9.6.
**Statement:** Each ordinal stage is the seed union the actual family of all earlier rule values.
**Proof:** Apply the internal ordinal-recursion equation and identify the range of the history graph with its Replacement image.
**Formalization:** The displayed family is indexed by every earlier ordinal, including all predecessors of a limit. -/
theorem increasingSetStage_equation (S : V) (G : V → V) {a : V} (ha : IsOrdinal a) :
    increasingSetStage S G a =
      binUnion S (sUnion (image (fun b => G (increasingSetStage S G b)) a)) := by
  unfold increasingSetStage
  rw [ordinalRecursion_equation _ ha]
  unfold increasingSetRule
  rw [ran_graph_eq_image]
  apply congrArg (fun X => binUnion S (sUnion X))
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
    exact mem_image.mpr ⟨b, hb, hxB⟩
  · intro hx
    obtain ⟨b, hb, he⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨ordinalRecursion (increasingSetRule S G) b,
      mem_image.mpr ⟨b, hb, rfl⟩, he⟩

/-- **Source:** Jech, Chapter 9, the preserved seed in the closure construction of Theorem 9.6.
**Statement:** Every ordinal stage contains the original seed.
**Proof:** Read the left inclusion in the proved stage equation.
**Formalization:** No hypothesis on the witness rule is needed. -/
theorem increasingSetStage_seed (S : V) (G : V → V) {a : V} (ha : IsOrdinal a) :
    S ⊆ˢ increasingSetStage S G a := by
  rw [increasingSetStage_equation S G ha]
  exact subset_binUnion_left _ _

/-- **Source:** Jech, Chapter 9, witness addition in the closure construction of Theorem 9.6.
**Statement:** Every rule value at an earlier stage is included in any strictly later stage.
**Proof:** Its ordinal index is a member of the exact earlier rule-value family.
**Formalization:** This establishes the actual witness containment used after small-subset absorption. -/
theorem increasingSetStage_rule_subset (S : V) (G : V → V) {a b : V}
    (hb : IsOrdinal b) (hab : a ∈ˢ b) :
    G (increasingSetStage S G a) ⊆ˢ increasingSetStage S G b := by
  rw [increasingSetStage_equation S G hb]
  intro x hx
  exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr
    ⟨G (increasingSetStage S G a), mem_image.mpr ⟨a, hab, rfl⟩, hx⟩))

/-- **Source:** Jech, Chapter 9, monotonicity of the reflected-pattern closure stages.
**Statement:** Inclusion of ordinal indices gives inclusion of their stages.
**Proof:** Every earlier rule-value index for the first stage remains available for the second, and both contain the same seed.
**Formalization:** Increasingness follows from the cumulative recursion without assuming that the rule preserves inclusions. -/
theorem increasingSetStage_mono (S : V) (G : V → V) {a b : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hab : a ⊆ˢ b) :
    increasingSetStage S G a ⊆ˢ increasingSetStage S G b := by
  rw [increasingSetStage_equation S G ha]
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact increasingSetStage_seed S G hb x hx
  · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hB
    exact increasingSetStage_rule_subset S G hb (hab c hc) x hxB

/-- **Source:** Jech, Chapter 9, initial stage of the reflected-pattern closure in Theorem 9.6.
**Statement:** The zero stage is exactly the seed.
**Proof:** The earlier-index family is empty, so the stage equation contains only the seed.
**Formalization:** Zero is the original empty ordinal. -/
theorem increasingSetStage_zero (S : V) (G : V → V) : increasingSetStage S G empty = S := by
  rw [increasingSetStage_equation S G ordinal_empty]
  apply ext
  intro x
  constructor
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hx
    · obtain ⟨B, hB, _⟩ := mem_sUnion.mp hx
      obtain ⟨b, hb, _⟩ := mem_image.mp hB
      exact (not_mem_empty b hb).elim
  · exact fun hx => mem_binUnion.mpr (Or.inl hx)

/-- **Source:** Jech, Chapter 9, successor stages of the reflected-pattern closure in Theorem 9.6.
**Statement:** If the rule always includes its input, a successor stage is exactly the rule applied to its predecessor stage.
**Proof:** The new last rule value occurs in the successor family; all older rule values and the seed already belong to the predecessor and hence to that new rule value.
**Formalization:** The inflationary hypothesis is explicit and does not demand monotonicity of the rule. -/
theorem increasingSetStage_succ (S : V) (G : V → V)
    (hG : ∀ B, B ⊆ˢ G B) {a : V} (ha : IsOrdinal a) :
    increasingSetStage S G (vsucc a) = G (increasingSetStage S G a) := by
  apply Subset.antisymm
  · rw [increasingSetStage_equation S G ha.succ]
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hG _ x (increasingSetStage_seed S G ha x hx)
    · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
      rcases mem_vsucc.mp hb with hb | rfl
      · exact hG _ x (increasingSetStage_rule_subset S G ha hb x hxB)
      · exact hxB
  · exact increasingSetStage_rule_subset S G ha.succ (self_mem_vsucc a)

/-- **Source:** Jech, Chapter 9, limit stages of the reflected-pattern closure in Theorem 9.6.
**Statement:** At every positive limit ordinal, the stage equals the union of all earlier stages.
**Proof:** The seed occurs already at stage zero, and each earlier rule value is present at its successor stage below the limit; increasingness gives the reverse containment.
**Formalization:** The limit union includes every earlier ordinal and remains an actual internal Replacement family. -/
theorem increasingSetStage_limit (S : V) (G : V → V) {a : V}
    (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    increasingSetStage S G a = sUnion (image (increasingSetStage S G) a) := by
  apply Subset.antisymm
  · rw [increasingSetStage_equation S G ha.1]
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_sUnion.mpr ⟨increasingSetStage S G empty,
        mem_image.mpr ⟨empty, ha.1.zero_mem_iff.mpr hne, rfl⟩,
        increasingSetStage_seed S G ordinal_empty x hx⟩
    · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
      exact mem_sUnion.mpr ⟨increasingSetStage S G (vsucc b),
        mem_image.mpr ⟨vsucc b, ha.succ_mem hb, rfl⟩,
        increasingSetStage_rule_subset S G (ha.1.mem hb).succ (self_mem_vsucc b) x hxB⟩
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
    exact increasingSetStage_mono S G (ha.1.mem hb) ha.1 (ha.1.subset_of_mem hb) x hxB

/-- **Source:** Jech, Chapter 9, preservation of the ambient source in the closure construction of Theorem 9.6.
**Statement:** If the seed lies in a carrier and the rule maps each carrier subset into that carrier, every ordinal stage stays inside it.
**Proof:** Ordinal induction applies the rule bound to every earlier stage in the cumulative stage equation.
**Formalization:** The carrier is an actual internal set; no unbounded collection of stage elements is asserted. -/
theorem increasingSetStage_subset {S K : V} (G : V → V) (hS : S ⊆ˢ K)
    (hG : ∀ B, B ⊆ˢ K → G B ⊆ˢ K) {a : V} (ha : IsOrdinal a) :
    increasingSetStage S G a ⊆ˢ K := by
  apply ordinal_induction (fun a => increasingSetStage S G a ⊆ˢ K) _ a ha
  intro a ha ih
  rw [increasingSetStage_equation S G ha]
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact hS x hx
  · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
    exact hG _ (ih b hb) x hxB

/-- **Source:** Jech, Chapter 9, uniform size of the reflected-pattern closure stages in Theorem 9.6.
**Statement:** If a seed and its rule values preserve an infinite-cardinal bound, every stage indexed by an ordinal at most that bound also satisfies it.
**Proof:** Ordinal induction bounds the actual image family by the index ordinal, uses the rule bound on each earlier stage, and applies the infinite-cardinal union and binary-union estimates.
**Formalization:** Regularity of the size bound is not assumed; the explicit AC premise is used for arbitrary-family cardinal estimates. -/
theorem increasingSetStage_cardinalLE (hAC : AxiomOfChoice V) {S m : V} (G : V → V)
    (hm : IsCardinal m) (hω : (omega : V) ⊆ˢ m) (hS : CardinalLE S m)
    (hG : ∀ B, S ⊆ˢ B → CardinalLE B m → CardinalLE (G B) m)
    {a : V} (ha : IsOrdinal a) (ham : a ⊆ˢ m) :
    CardinalLE (increasingSetStage S G a) m := by
  have hall : ∀ b, IsOrdinal b → b ⊆ˢ m → CardinalLE (increasingSetStage S G b) m := by
    apply ordinal_induction
    intro b hb ih hbm
    rw [increasingSetStage_equation S G hb]
    apply cardinalLE_binUnion_infinite hm hω hS
    apply union_cardinalLE_infinite hAC hm hω
    · exact ((cardinality_le_iff hAC).mp
        (cardinality_image_le hAC b (fun c => G (increasingSetStage S G c)))).trans
        (cardinalLE_of_subset hbm)
    · intro B hB
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hB
      exact hG _ (increasingSetStage_seed S G (hb.mem hc))
        (ih c hc (Subset.trans (hb.subset_of_mem hc) hbm))
  exact hall a ha ham

/-- **Source:** Jech, Chapter 9, absorption of small subsets by an earlier closure stage in Theorem 9.6, p.111.
**Statement:** A subset smaller than a regular infinite chain length, contained in the union of an increasing chain, is included in one chain stage.
**Proof:** Assign each point its least entry index, bound the actual image of those indices below the regular cardinal, and use increasingness at their supremum.
**Formalization:** The chain, least-index assignment, bounded index image, and absorbing stage are internal; no arbitrary simultaneous entry-index choice is hidden. -/
theorem small_subset_increasing_union_stage (hAC : AxiomOfChoice V) {a K F C : V}
    (ha : IsRegularCardinal a) (hF : IsFunctionFrom F a (power K))
    (hmono : ∀ i, i ∈ˢ a → ∀ j, j ∈ˢ a → i ⊆ˢ j → value F i ⊆ˢ value F j)
    (hC : CardinalLT C a) (hCU : C ⊆ˢ sUnion (ran F)) :
    ∃ b, b ∈ˢ a ∧ C ⊆ˢ value F b := by
  let J := fun x => ordinalLeast a (fun i => x ∈ˢ value F i)
  have hJ (x : V) (hx : x ∈ˢ C) : J x ∈ˢ a ∧ x ∈ˢ value F (J x) := by
    obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hF.1).mp (hCU x hx)
    exact (ordinalLeast_spec ha.1.ordinal _ ⟨i, hF.2.1 ▸ hi, hxi⟩).imp_right And.left
  have hJa : image J C ⊆ˢ a := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    exact (hJ x hx).1
  have him : CardinalLE (image J C) C :=
    (cardinality_le_iff hAC).mp (cardinality_image_le hAC C J)
  have hsmall : CardinalLT (image J C) (cofinality a) := by
    rw [ha.2.2]
    exact cardinalLT_iff.mpr ⟨him.trans hC.1,
      fun hback => (cardinalLT_iff.mp hC).2 (hback.trans him)⟩
  have hlim := infinite_cardinal_isLimit ha.1
    ((ordinal_infinite_iff_omega_subset ha.1.ordinal).mpr ha.2.1)
  have hb := (small_subset_bounded hlim
    (ne_empty_of_mem (ha.2.1 _ empty_mem_omega)) hJa hsmall).2
  refine ⟨sUnion (image J C), hb, ?_⟩
  intro x hx
  have hJb : J x ⊆ˢ sUnion (image J C) := fun y hy =>
    mem_sUnion.mpr ⟨J x, mem_image.mpr ⟨x, hx, rfl⟩, hy⟩
  exact hmono _ (hJ x hx).1 _ hb hJb x (hJ x hx).2

end Jech.Chapter09
