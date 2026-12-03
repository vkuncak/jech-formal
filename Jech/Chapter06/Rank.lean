import Jech.Chapter06.CumulativeHierarchy
import Jech.Chapter06.ClassRanks

/-!
# The rank of a set

## The first stage containing an object

Every set occurs in the cumulative hierarchy. Its **rank** records
the first stage at which it can be assembled from earlier objects:

$$\operatorname{rank}(x)=\text{the least ordinal }\alpha
  \text{ such that }x\in V_{\alpha+1}.\tag{6.3}$$

Equivalently, rank is the least $\alpha$ for which
$x\subseteq V_\alpha$. The successor in the definition matters:
rank zero belongs to the empty set, and the empty set first appears
as an element of $V_1$.

The relationship between rank and the hierarchy is exact:

$$x\in V_\alpha\quad\Longleftrightarrow\quad
\operatorname{rank}(x)<\alpha.$$

In particular, membership strictly increases rank. If $x\in y$,
then $x$ lies in the stage that bounds all members of $y$, and hence
$\operatorname{rank}(x)<\operatorname{rank}(y)$. For ordinals no
new numbering is introduced: $\operatorname{rank}(\alpha)=\alpha$.

<details class="proof" markdown="1">
<summary>Proof of the rank-stage equivalence</summary>

If $x\in V_\alpha$, the hierarchy's membership formula gives an
earlier $\beta<\alpha$ with $x\subseteq V_\beta$. Leastness gives
$\operatorname{rank}(x)\leq\beta<\alpha$. Conversely,
$x\subseteq V_{\operatorname{rank}(x)}$ by the defining leastness
specification. If this index is below $\alpha$, that very index
witnesses $x\in V_\alpha$.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private theorem rank_witness_exists (x : V) :
    ∃ a, IsOrdinal a ∧ x ∈ˢ cumulativeHierarchy (vsucc a) := by
  obtain ⟨a, ha, hx⟩ := cumulativeHierarchy_exhausts x
  refine ⟨a, ha, ?_⟩
  rw [cumulativeHierarchy_succ ha]
  exact mem_power.mpr (fun y hy => cumulativeHierarchy_transitive ha x y hx hy)

/-- **Source:** Jech, Chapter 6, equation (6.3), p. 64.
**Definition:** A set's rank is the least ordinal a at whose successor
stage it is a member. **Rationale:** Hierarchy exhaustion guarantees a
witness for every set.
**Formalization:** This uses the canonical least-ordinal description and
the actual internal hierarchy; the definition is exactly the source convention. -/
noncomputable def setRank (x : V) : V :=
  leastOrdinalWith (fun a => x ∈ˢ cumulativeHierarchy (vsucc a))

/-- **Source:** Jech, Chapter 6, equation (6.3), p. 64.
**Statement:** Rank satisfies the full least-ordinal specification in
the source definition. **Proof:** Hierarchy exhaustion supplies an ordinal
witness; apply the least-description specification.
**Formalization:** Existence and leastness are both proved. -/
theorem setRank_isLeast (x : V) :
    IsLeastOrdinalWith (fun a => x ∈ˢ cumulativeHierarchy (vsucc a)) (setRank x) :=
  leastOrdinalWith_spec (rank_witness_exists x)

/-- **Source:** Jech, Chapter 6, rank definition, p. 64.
**Statement:** The rank of every set is an ordinal.
**Proof:** It is the least ordinal with the stated stage property.
**Formalization:** The rank is an object of V with proved ordinalhood. -/
theorem setRank_ordinal (x : V) : IsOrdinal (setRank x) := (setRank_isLeast x).1

/-- **Source:** Jech, Chapter 6, rank-stage relation, p. 64.
**Statement:** Every set lies in the successor stage of its rank.
**Proof:** This is the witness clause of the rank specification.
**Formalization:** This is membership, not just inclusion of its members. -/
theorem mem_cumulativeHierarchy_succ_rank (x : V) :
    x ∈ˢ cumulativeHierarchy (vsucc (setRank x)) := (setRank_isLeast x).2.1

/-- **Source:** Jech, Chapter 6, equivalent rank bound, p. 64.
**Statement:** Every set is a subset of the stage indexed by its rank.
**Proof:** Its membership in the next stage is membership in that stage's
power set. **Formalization:** Uses the exact hierarchy successor equation. -/
theorem subset_cumulativeHierarchy_rank (x : V) : x ⊆ˢ cumulativeHierarchy (setRank x) := by
  have hx := mem_cumulativeHierarchy_succ_rank x
  rw [cumulativeHierarchy_succ (setRank_ordinal x)] at hx
  exact mem_power.mp hx

/-- **Source:** Jech, Chapter 6, leastness of rank, p. 64.
**Statement:** A set's rank is at most an ordinal a exactly when the
set is a subset of V_a.
**Proof:** One direction uses hierarchy monotonicity, and the other uses
minimality in the defining successor-stage condition.
**Formalization:** Non-strict ordinal comparison is inclusion. -/
theorem setRank_le_iff {x a : V} (ha : IsOrdinal a) :
    setRank x ⊆ˢ a ↔ x ⊆ˢ cumulativeHierarchy a := by
  constructor
  · intro h y hy
    exact cumulativeHierarchy_mono (setRank_ordinal x) ha h y
      (subset_cumulativeHierarchy_rank x y hy)
  · intro h
    apply (setRank_isLeast x).2.2 a ha
    rw [cumulativeHierarchy_succ ha]
    exact mem_power.mpr h

/-- **Source:** Jech, Chapter 6, characterization following equation
(6.3), p. 64. **Statement:** A stage consists exactly of the sets with
rank below its index.
**Proof:** An earlier stage bounding the set bounds its least rank;
conversely the rank itself supplies an earlier bounding stage.
**Formalization:** Both directions hold for every ordinal, including zero. -/
theorem mem_cumulativeHierarchy_iff_rank {a x : V} (ha : IsOrdinal a) :
    x ∈ˢ cumulativeHierarchy a ↔ setRank x ∈ˢ a := by
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := (mem_cumulativeHierarchy ha).mp hx
    have hrb := (setRank_le_iff (ha.mem hb)).mpr hxb
    rcases ((setRank_ordinal x).subset_iff (ha.mem hb)).mp hrb with he | hrb
    · exact he.symm ▸ hb
    · exact ha.transitive b (setRank x) hb hrb
  · intro hx
    exact (mem_cumulativeHierarchy ha).mpr
      ⟨setRank x, hx, subset_cumulativeHierarchy_rank x⟩

/-- **Source:** Jech, Chapter 6, rank property (i), p. 64.
**Statement:** Membership strictly increases rank.
**Proof:** A member of x lies in the stage indexed by the rank of x;
the rank-stage equivalence makes its rank strictly smaller.
**Formalization:** This applies to arbitrary sets, not only ordinals. -/
theorem setRank_mem_of_mem {x y : V} (hxy : x ∈ˢ y) : setRank x ∈ˢ setRank y :=
  (mem_cumulativeHierarchy_iff_rank (setRank_ordinal y)).mp
    (subset_cumulativeHierarchy_rank y x hxy)

/-- **Source:** Jech, Chapter 6, rank comparison from the definition,
p. 64. **Statement:** Set inclusion weakly increases rank.
**Proof:** A subset of y is bounded by the same rank stage as y.
**Formalization:** The conclusion is ordinal inclusion, not strict comparison. -/
theorem setRank_mono {x y : V} (hxy : x ⊆ˢ y) : setRank x ⊆ˢ setRank y :=
  (setRank_le_iff (setRank_ordinal y)).mpr
    (fun z hz => subset_cumulativeHierarchy_rank y z (hxy z hz))

/-- **Source:** Jech, Chapter 6, rank bounds and Exercise 6.1,
pp. 64, 70. **Statement:** Rank is at most an ordinal exactly when
every member rank is strictly below that ordinal.
**Proof:** Replace the subset-of-stage condition by its pointwise
rank-stage equivalence.
**Formalization:** This is the least strict upper-bound characterization. -/
theorem setRank_subset_iff {x a : V} (ha : IsOrdinal a) :
    setRank x ⊆ˢ a ↔ ∀ y, y ∈ˢ x → setRank y ∈ˢ a := by
  rw [setRank_le_iff ha]
  exact ⟨fun h y hy => (mem_cumulativeHierarchy_iff_rank ha).mp (h y hy),
    fun h y hy => (mem_cumulativeHierarchy_iff_rank ha).mpr (h y hy)⟩

/-!
## Exercise 6.1: the successor-supremum formula

**Statement.** For every set $x$,

$$\operatorname{rank}(x)=
\sup\{\operatorname{rank}(y)+1:y\in x\}.$$

This formula says exactly how the rank records membership depth. The
empty union gives rank zero to the empty set; otherwise the rank is
the least ordinal strictly above every member rank. It also connects
the hierarchy definition with the general class-rank construction of
Example 6.12.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $\beta$ be the displayed union of successor ranks. It is an
ordinal, and each member rank is below it, so the rank-bound criterion
gives $\operatorname{rank}(x)\leq\beta$. Conversely each member
rank is below $\operatorname{rank}(x)$, so each successor rank is
at most it. Their union is therefore at most $\operatorname{rank}(x)$.
The two ordinal inclusions give equality.

</details>
-/

/-- **Source:** Jech, Chapter 6, Exercise 6.1, p. 70.
**Statement:** Set rank is the union of successor ranks of its members.
**Proof:** The two bounds follow from the least strict upper-bound
criterion and strict increase along membership.
**Formalization:** Replacement and Union express the actual internal supremum. -/
theorem setRank_equation (x : V) :
    setRank x = sUnion (image (fun y => vsucc (setRank y)) x) := by
  let b := sUnion (image (fun y => vsucc (setRank y)) x)
  have hb : IsOrdinal b := by
    apply ordinal_union
    intro a ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp ha
    exact (setRank_ordinal y).succ
  apply Subset.antisymm
  · apply (setRank_subset_iff hb).mpr
    intro y hy
    exact mem_sUnion.mpr
      ⟨vsucc (setRank y), mem_image.mpr ⟨y, hy, rfl⟩, self_mem_vsucc _⟩
  · apply union_subset_iff.mpr
    intro a ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    exact (setRank_ordinal x).succ_subset_iff.mpr (setRank_mem_of_mem hy)

/-- **Source:** Jech, Chapter 6, rank property (ii), p. 65.
**Statement:** The rank of an ordinal is that ordinal itself.
**Proof:** Ordinal induction substitutes predecessor ranks in the
successor-supremum formula; the union of predecessor successors is the
ordinal. **Formalization:** This identifies the two internal constructions. -/
theorem setRank_ordinal_eq {a : V} (ha : IsOrdinal a) : setRank a = a := by
  apply ordinal_induction (fun a => setRank a = a) _ a ha
  intro b hb ih
  rw [setRank_equation]
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨s, hs, hzs⟩ := mem_sUnion.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    rw [ih y hy] at hzs
    rcases mem_vsucc.mp hzs with hzy | he
    · exact hb.transitive y z hy hzy
    · exact he.symm ▸ hy
  · intro hz
    exact mem_sUnion.mpr ⟨vsucc (setRank z), mem_image.mpr ⟨z, hz, rfl⟩,
      (ih z hz).symm ▸ self_mem_vsucc z⟩

/-- **Source:** Jech, Chapter 6, initial rank value, pp. 64–65.
**Statement:** The empty set has rank zero.
**Proof:** It is the zero ordinal, whose rank equals itself.
**Formalization:** This is the exact boundary of the rank convention. -/
theorem setRank_empty : setRank (empty : V) = empty := setRank_ordinal_eq ordinal_empty

/-- **Source:** Jech, Chapter 6, hierarchy and rank, pp. 64–65.
**Statement:** The rank of the stage V_a is a.
**Proof:** V_a bounds itself, giving one inequality. Every ordinal b<a
belongs to V_a and has rank b, giving the reverse inclusion.
**Formalization:** The theorem applies to every ordinal stage, including zero. -/
theorem setRank_cumulativeHierarchy {a : V} (ha : IsOrdinal a) :
    setRank (cumulativeHierarchy a) = a := by
  apply Subset.antisymm
  · exact (setRank_le_iff ha).mpr (Subset.refl _)
  · intro b hb
    have hbm := ordinal_subset_cumulativeHierarchy ha b hb
    have hr := setRank_mem_of_mem hbm
    rw [setRank_ordinal_eq (ha.mem hb)] at hr
    exact hr

/-- **Source:** Jech, Chapter 6, comparison of set rank and Example
6.12, pp. 64, 68. **Statement:** Hierarchy rank equals the general
class-rank construction for membership on all sets.
**Proof:** Membership induction compares their identical successor-
supremum equations, with the full set x as predecessor domain.
**Formalization:** The least-stage definition and recursive definition
are connected by a checked equality, not identified by convention. -/
theorem setRank_eq_membershipClassRank (x : V) :
    setRank x = classRank (fun a b : V => a ∈ˢ b) (fun _ => True)
      (membership_isWellFoundedClass (fun _ => True)) x := by
  apply membership_induction (fun x => setRank x =
    classRank (fun a b : V => a ∈ˢ b) (fun _ => True)
      (membership_isWellFoundedClass (fun _ => True)) x) _ x
  intro a ih
  rw [setRank_equation, classRank_equation _ True.intro,
    membership_predecessors_eq (fun _ _ _ _ => True.intro) True.intro]
  apply congrArg sUnion
  apply image_congr
  intro y hy
  exact congrArg vsucc (ih y hy)

end Jech.Chapter06
