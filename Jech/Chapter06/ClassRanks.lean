import Jech.Chapter06.ClassIsomorphisms
import Jech.Chapter06.OrdinalDescriptions

/-!
# Ranks for well-founded class relations

## Measuring predecessor depth

**Example 6.12.** The rank of a point in a well-founded class relation
is determined by the ranks of all its predecessors:

$$\rho(x)=\sup\{\rho(y)+1:y\in P\text{ and }yEx\}.$$

The supremum here is a union of a set of ordinals. Set-likeness gives
the predecessor set, Replacement collects the successor ranks, and
Union forms their supremum. A minimal point has rank zero. Whenever
$yEx$, its successor rank participates in that union, so
$\rho(y)<\rho(x)$.

Ranks can coincide at different points. Nevertheless, they cannot
skip an ordinal: if $\beta<\rho(x)$, some point of the carrier has
rank exactly $\beta$. Consequently the range is an initial part of
the ordinal class. It is either one ordinal, regarded as its class of
members, or the entire class of ordinals. The latter possibility is
essential when the carrier is a proper class.

<details class="proof" markdown="1">
<summary>Proof of ordinal values, strict increase, and no missing ranks</summary>

Apply class recursion to the rule taking the union of the successors
of the earlier values. Well-founded induction shows that every output
is an ordinal, because successors and unions preserve ordinalhood.
The same union equation immediately proves strict increase along an
edge.

To show that no rank is missing below an attained rank, induct on the
carrier point. A member $\beta$ of its rank belongs to the successor
rank of a predecessor $y$. Either $\beta=\rho(y)$, or it is below
$\rho(y)$ and the induction hypothesis supplies a point attaining it.

If some ordinal is omitted, choose the least omitted ordinal $\gamma$.
Every smaller ordinal occurs by leastness. No attained rank can equal
or exceed $\gamma$, because equality is omission's negation and a
larger attained rank would force $\gamma$ to occur by the no-gap
property. Thus the range is exactly $\gamma$. If there is no omitted
ordinal, the range is the whole ordinal class.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, Example 6.12, p. 68.
**Definition:** The class rank is recursion with the union-of-successors
rule on the range of the predecessor history.
**Rationale:** Each predecessor rank must be strictly below the new rank.
**Formalization:** The rule constructs actual ordinal candidates in V;
their ordinalhood is subsequently proved. -/
noncomputable def classRank (E : V → V → Prop) (P : V → Prop)
    (h : IsWellFoundedClassOn E P) (x : V) : V :=
  classRecursion E P h (fun _ s => sUnion (image vsucc (ran s))) x

/-- **Source:** Jech, Chapter 6, successor-supremum equation in Example
6.12, p. 68. **Statement:** Rank is the union of the successor ranks
of all carrier predecessors.
**Proof:** Rewrite the recursion equation and expand the two Replacement
images. **Formalization:** This is the full internal supremum formula. -/
theorem classRank_equation {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x : V} (hx : P x) :
    classRank E P h x = sUnion (image (fun y => vsucc (classRank E P h y))
      (classPredecessors E P x)) := by
  unfold classRank
  rw [classRecursion_equation h _ hx, ran_graph_eq_image]
  apply congrArg sUnion
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨y, hy, rfl⟩
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩

/-- **Source:** Jech, Chapter 6, ordinal-valuedness in Example 6.12,
p. 68. **Statement:** Every class-rank value at a carrier point is an
ordinal. **Proof:** Well-founded class induction applies the successor
and union closure laws for ordinals.
**Formalization:** Ordinalhood is a proved property of the constructed set. -/
theorem classRank_ordinal {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x : V} (hx : P x) :
    IsOrdinal (classRank E P h x) := by
  apply h.induction (fun a => IsOrdinal (classRank E P h a)) _ hx
  intro a ha ih
  rw [classRank_equation h ha]
  apply ordinal_union
  intro b hb
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨hyP, hya⟩ := (mem_classPredecessors h.setLike ha).mp hy
  exact (ih y hyP hya).succ

/-- **Source:** Jech, Chapter 6, strict increase in Example 6.12, p. 68.
**Statement:** Rank strictly increases along an edge of the relation.
**Proof:** The smaller rank belongs to its successor, one of the sets
in the union defining the larger rank.
**Formalization:** Ordinal strict comparison is actual membership. -/
theorem classRank_strict {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x y : V} (hx : P x) (hy : P y) (hxy : E x y) :
    classRank E P h x ∈ˢ classRank E P h y := by
  rw [classRank_equation h hy]
  exact mem_sUnion.mpr ⟨vsucc (classRank E P h x),
    mem_image.mpr ⟨x, (mem_classPredecessors h.setLike hy).mpr ⟨hx, hxy⟩, rfl⟩,
    self_mem_vsucc _⟩

/-- **Source:** Jech, Chapter 6, supremum meaning of Example 6.12,
p. 68. **Statement:** The rank at x is at most an ordinal a exactly
when every predecessor rank is below a.
**Proof:** Bound every successor contributing to the union, using the
ordinal successor-bound equivalence.
**Formalization:** Includes minimal points and the zero bound. -/
theorem classRank_subset_iff {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x a : V} (hx : P x) (ha : IsOrdinal a) :
    classRank E P h x ⊆ˢ a ↔
      ∀ y, P y → E y x → classRank E P h y ∈ˢ a := by
  rw [classRank_equation h hx, union_subset_iff]
  constructor
  · intro hbound y hy hyx
    exact ha.succ_subset_iff.mp (hbound _
      (mem_image.mpr ⟨y, (mem_classPredecessors h.setLike hx).mpr ⟨hy, hyx⟩, rfl⟩))
  · intro hbound z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hyP, hyx⟩ := (mem_classPredecessors h.setLike hx).mp hy
    exact ha.succ_subset_iff.mpr (hbound y hyP hyx)

/-- **Source:** Jech, Chapter 6, range assertion in Example 6.12, p. 68.
**Statement:** Every ordinal below an attained rank is attained at some
carrier point. **Proof:** Class induction unpacks the successor-supremum
formula, either obtaining equality at a predecessor or using its induction
hypothesis. **Formalization:** The conclusion supplies an actual carrier witness. -/
theorem classRank_member_attained {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x a : V} (hx : P x)
    (ha : a ∈ˢ classRank E P h x) : ClassImage (classRank E P h) P a := by
  have hall : ∀ a, a ∈ˢ classRank E P h x → ClassImage (classRank E P h) P a := by
    apply h.induction (fun x => ∀ a, a ∈ˢ classRank E P h x →
      ClassImage (classRank E P h) P a) _ hx
    intro y hy ih b hb
    rw [classRank_equation h hy] at hb
    obtain ⟨z, hz, hbz⟩ := mem_sUnion.mp hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨hwP, hwy⟩ := (mem_classPredecessors h.setLike hy).mp hw
    rcases mem_vsucc.mp hbz with hbRank | he
    · exact ih w hwP hwy b hbRank
    · exact ⟨w, hwP, he.symm⟩
  exact hall a ha

/-- **Source:** Jech, Chapter 6, range assertion in Example 6.12, p. 68.
**Statement:** The range class of the rank assignment is transitive.
**Proof:** Represent an attained rank by its point and use the no-gap
theorem for every member. **Formalization:** A class range need not be a set. -/
theorem classRank_image_transitive {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) :
    IsTransitiveClass (ClassImage (classRank E P h) P) := by
  rintro a ⟨x, hx, rfl⟩ b hb
  exact classRank_member_attained h hx hb

/-- **Source:** Jech, Chapter 6, range dichotomy in Example 6.12, p. 68.
**Statement:** The class of attained ranks is either exactly one ordinal
or exactly the entire class of ordinals.
**Proof:** If an ordinal is omitted, the least omitted ordinal bounds
all attained ranks and every smaller ordinal is attained. Otherwise all
ordinals occur. **Formalization:** The alternatives distinguish an actual
ordinal set from a proper-class range, rather than postulating a range set. -/
theorem classRank_range_ordinal_or_all {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) :
    (∃ a : V, IsOrdinal a ∧ ∀ b, ClassImage (classRank E P h) P b ↔ b ∈ˢ a) ∨
      (∀ b : V, ClassImage (classRank E P h) P b ↔ IsOrdinal b) := by
  classical
  let C := ClassImage (classRank E P h) P
  have hCO : ∀ a, C a → IsOrdinal a := by
    rintro a ⟨x, hx, rfl⟩
    exact classRank_ordinal h hx
  by_cases hall : ∀ a, IsOrdinal a → C a
  · exact Or.inr (fun b => ⟨hCO b, hall b⟩)
  · have hne : ∃ a, IsOrdinal a ∧ ¬ C a := by
      apply Classical.byContradiction
      intro hnone
      apply hall
      intro a ha
      apply Classical.byContradiction
      intro hna
      exact hnone ⟨a, ha, hna⟩
    let a := leastOrdinalWith (fun b => ¬ C b)
    have ha : IsLeastOrdinalWith (fun b => ¬ C b) a := leastOrdinalWith_spec hne
    apply Or.inl
    refine ⟨a, ha.1, ?_⟩
    intro b
    constructor
    · intro hb
      rcases (hCO b hb).trichotomy ha.1 with hba | he | hab
      · exact hba
      · exact (ha.2.1 (he ▸ hb)).elim
      · exact (ha.2.1 (classRank_image_transitive h b hb a hab)).elim
    · intro hba
      apply Classical.byContradiction
      intro hnb
      have hab := ha.2.2 b (ha.1.mem hba) hnb
      exact (ha.1.mem hba).not_mem_self (hab b hba)

end Jech.Chapter06
