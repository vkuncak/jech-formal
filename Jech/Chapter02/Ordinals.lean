import Jech.Chapter02.Orders
import Jech.Chapter01.Naturals
import Jech.Chapter01.Elementary
import Jech.Chapter01.Classes

/-!
# Ordinals as sets of predecessors

An order type should record the positions in a well-order without retaining
irrelevant names for its elements. The von Neumann representation accomplishes
this by making each position the set of all earlier positions. Consequently,
the comparison of two ordinal numbers will be ordinary set membership.

There are two conditions in the definition. A set $T$ is **transitive** when
every member of $T$ is a subset of $T$. Thus $y\in x\in T$ implies $y\in T$.
An **ordinal** is a transitive set on which membership is a well-order. The
transitivity condition keeps predecessors inside the same object; the
well-order condition supplies strict comparison and least elements.

These conditions are different. The transitivity of a set describes which
objects it contains. Transitivity of the membership relation on that set
describes how three of its members may be related. Both will be used below.
We write $\alpha<\beta$ for $\alpha\in\beta$, and $\alpha\le\beta$ for
$\alpha=\beta$ or $\alpha\in\beta$, always with ordinal hypotheses.

No assertion is being made that membership orders all sets. The order laws
will be proved on the class of ordinals. In particular, their proofs do not
need a new application of the global Axiom of Regularity.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, Definition 2.9, p.19.
**Statement:** A set is transitive exactly when its union is a subset of it.
**Proof:** Unpack a member of a member as a union witness, in either direction.
**Formalization:** Gives the first stated equivalent form of transitivity. -/
theorem transitive_iff_union_subset {A : V} :
    TransitiveSet A ↔ sUnion A ⊆ˢ A := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    exact h y x hy hxy
  · intro h x y hx hy
    exact h y (mem_sUnion.mpr ⟨x, hx, hy⟩)

/-- **Source:** Jech, Chapter 2, Definition 2.9, p.19.
**Statement:** A set is transitive exactly when it is a subset of its power set.
**Proof:** Membership in the power set says that every member is a subset.
**Formalization:** Gives the second stated equivalent form of transitivity. -/
theorem transitive_iff_subset_power {A : V} :
    TransitiveSet A ↔ A ⊆ˢ power A := by
  constructor
  · intro h x hx
    exact mem_power.mpr (fun y hy => h x y hx hy)
  · intro h x y hx hy
    exact (mem_power.mp (h x hx)) y hy

/-- **Source:** Jech, Chapter 2, Definition 2.10, p.19.
**Definition:** An ordinal is a transitive set well-ordered by membership.
**Rationale:** Its elements represent its earlier positions.
**Formalization:** Uses the same set universe and the carrier-restricted
well-order predicate; it does not replace ordinals by a primitive Lean type. -/
def IsOrdinal (a : V) : Prop :=
  TransitiveSet a ∧ IsWellOrderOn (fun x y : V => x ∈ˢ y) a

/-- **Source:** Jech, Chapter 2, Definition 2.10, p.19.
**Statement:** An ordinal is a transitive set.
**Proof:** This is the first condition in its definition.
**Formalization:** Exposes the existing Chapter 1 transitivity predicate. -/
theorem IsOrdinal.transitive {a : V} (ha : IsOrdinal a) : TransitiveSet a := ha.1

/-- **Source:** Jech, Chapter 2, Definition 2.10, p.19.
**Statement:** Membership well-orders an ordinal.
**Proof:** This is the second defining condition.
**Formalization:** The carrier is the ordinal itself. -/
theorem IsOrdinal.wellOrder {a : V} (ha : IsOrdinal a) :
    IsWellOrderOn (fun x y : V => x ∈ˢ y) a := ha.2

/-!
## The empty ordinal and the predecessors of an ordinal

**Lemma 2.11(i–ii).** The empty set is an ordinal. Every member of an
ordinal is again an ordinal.

The first assertion provides ordinal zero. The second says that the
representation is hereditary: a position is itself an ordinal, not an
unrelated kind of object placed inside a larger ordinal.

<details class="proof" markdown="1">
<summary>Proof</summary>

The empty set is transitive, and all strict-order conditions on it hold
vacuously. It has no nonempty subset requiring a least-element witness.

Suppose $\beta\in\alpha$, where $\alpha$ is an ordinal. Transitivity of
$\alpha$ gives $\beta\subseteq\alpha$, so the membership well-order
restricts to $\beta$. If $y\in x\in\beta$, all three objects are members
of $\alpha$; transitivity of its strict membership order yields
$y\in\beta$. Hence $\beta$ is also a transitive set.

</details>

An ordinal cannot belong to itself. If $\alpha\in\alpha$, the purported
membership well-order on $\alpha$ would relate one of its elements to
itself, contradicting strictness. This local argument is sufficient; a
global theorem forbidding membership cycles is not needed.
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.11(i), p.19.
**Statement:** The empty set is an ordinal.
**Proof:** Transitivity and order conditions are vacuous, and a nonempty
subset of the empty set is impossible.
**Formalization:** The empty-set construction retains its documented bootstrap. -/
theorem ordinal_empty : IsOrdinal (empty : V) := by
  refine ⟨empty_transitive, ?_⟩
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
  · intro x hx
    exact (not_mem_empty x hx).elim
  · intro x y z hx
    exact (not_mem_empty x hx).elim
  · intro x y hx
    exact (not_mem_empty x hx).elim
  · intro B hB hne
    obtain ⟨x, hx⟩ := hne
    exact (not_mem_empty x (hB x hx)).elim

/-- **Source:** Jech, Chapter 2, Definition 2.9 and Lemma 2.11(ii), p.19.
**Statement:** Every member of an ordinal is a subset of that ordinal.
**Proof:** Apply transitivity of the containing set.
**Formalization:** This is an inclusion of set-coded objects. -/
theorem IsOrdinal.subset_of_mem {a b : V} (ha : IsOrdinal a) (hb : b ∈ˢ a) :
    b ⊆ˢ a := fun x hx => ha.1 b x hb hx

/-- **Source:** Jech, Chapter 2, Lemma 2.11(ii), p.19.
**Statement:** A member of an ordinal is an ordinal.
**Proof:** Restrict the well-order and use its transitivity for the member's
set transitivity.
**Formalization:** No global Regularity theorem is invoked. -/
theorem IsOrdinal.mem {a b : V} (ha : IsOrdinal a) (hb : b ∈ˢ a) :
    IsOrdinal b := by
  refine ⟨?_, ha.2.mono (ha.subset_of_mem hb)⟩
  intro x y hx hy
  have hxA := ha.1 b x hb hx
  have hyA := ha.1 x y hxA hy
  exact ha.2.trans hyA hxA hb hy hx

/-- **Source:** Jech, Chapter 2, Definition 2.10 and proof of Lemma 2.11, p.19.
**Statement:** No ordinal is a member of itself.
**Proof:** Such membership violates irreflexivity on the ordinal's carrier.
**Formalization:** Uses the ordinal hypothesis, not ambient Regularity. -/
theorem IsOrdinal.not_mem_self {a : V} (ha : IsOrdinal a) : ¬ a ∈ˢ a := by
  intro h
  exact ha.2.irrefl h h

/-- **Source:** Jech, Chapter 2, equation (2.1), p.20, asymmetry.
**Statement:** If an ordinal contains another set, that set cannot contain it.
**Proof:** Transitivity would make the ordinal a member of itself.
**Formalization:** Only the containing ordinal needs an ordinal hypothesis. -/
theorem IsOrdinal.mem_asymm {a b : V} (ha : IsOrdinal a) (hb : b ∈ˢ a) :
    ¬ a ∈ˢ b := fun hab => ha.not_mem_self (ha.1 b a hb hab)

/-!
## Comparing two ordinals

**Lemma 2.11(iii–iv).** If $\alpha$ is a proper subset of the ordinal
$\beta$ and is itself an ordinal, then $\alpha\in\beta$. Any two
ordinals are comparable by inclusion.

The proper-subset hypothesis in the first assertion is essential:
$\alpha\subseteq\alpha$ holds, while $\alpha\notin\alpha$.

<details class="proof" markdown="1">
<summary>Proof</summary>

For the first assertion, choose the least element $\gamma$ of
$\beta\setminus\alpha$. Every element of $\alpha$ precedes $\gamma$:
equality would put $\gamma$ in $\alpha$, and $\gamma\in x\in\alpha$
would do the same by transitivity. Conversely, a predecessor of $\gamma$
must belong to $\alpha$, since otherwise it would contradict the choice
of $\gamma$. Therefore $\alpha=\gamma\in\beta$.

For comparability, put $\delta=\alpha\cap\beta$. This intersection is
transitive, and the membership order restricts to it, so it is an ordinal.
If it were a proper subset of both $\alpha$ and $\beta$, the first
assertion would give $\delta\in\alpha\cap\beta=\delta$. Thus the
intersection equals one of the two ordinals, which proves comparability.

</details>

It follows that exactly one of $\alpha\in\beta$, $\alpha=\beta$, and
$\beta\in\alpha$ holds. Inclusion is the corresponding non-strict
comparison: $\alpha\subseteq\beta$ precisely when $\alpha\le\beta$.
-/

/-- **Source:** Jech, Chapter 2, proof of Lemma 2.11(iv), p.19.
**Statement:** The intersection of two ordinals is an ordinal.
**Proof:** Both sets supply transitivity, and one supplies the restricted
membership well-order.
**Formalization:** Uses the Chapter 1 binary intersection. -/
theorem IsOrdinal.inter {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrdinal (inter a b) := by
  refine ⟨?_, ha.2.mono (inter_subset_left a b)⟩
  intro x y hx hy
  obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨ha.1 x y hxa hy, hb.1 x y hxb hy⟩

/-- **Source:** Jech, Chapter 2, Lemma 2.11(iii), p.19.
**Statement:** A proper ordinal subset of an ordinal is one of its members.
**Proof:** The least element of the set difference has exactly the smaller
ordinal's members.
**Formalization:** Properness is expressed by inclusion and inequality. -/
theorem IsOrdinal.mem_of_subset_of_ne {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hab : a ⊆ˢ b) (hne : a ≠ b) : a ∈ˢ b := by
  classical
  have hex : ∃ x, x ∈ˢ diff b a := by
    apply Classical.byContradiction
    intro h
    apply hne
    apply ext
    intro x
    constructor
    · exact hab x
    · intro hxb
      apply Classical.byContradiction
      intro hxa
      exact h ⟨x, mem_diff.mpr ⟨hxb, hxa⟩⟩
  obtain ⟨g, hg, hmin⟩ := hb.2.least (diff b a)
    (fun x hx => (mem_diff.mp hx).1) hex
  obtain ⟨hgb, hga⟩ := mem_diff.mp hg
  have hag : a = g := by
    apply ext
    intro x
    constructor
    · intro hxa
      rcases hb.2.trichotomy (hab x hxa) hgb with hxg | hxg | hgx
      · exact hxg
      · exact (hga (hxg ▸ hxa)).elim
      · exact (hga (ha.1 x g hxa hgx)).elim
    · intro hxg
      apply Classical.byContradiction
      intro hxa
      have hxb := hb.1 g x hgb hxg
      rcases hmin x (mem_diff.mpr ⟨hxb, hxa⟩) with hxe | hgx
      · subst x
        exact hb.2.irrefl hgb hxg
      · exact hb.2.irrefl hgb (hb.2.trans hgb hxb hgb hgx hxg)
  exact hag.symm ▸ hgb

/-- **Source:** Jech, Chapter 2, Lemma 2.11(iv), p.19.
**Statement:** Two ordinals are comparable by inclusion.
**Proof:** Their intersection cannot be a proper subset of both, since that
would put it inside itself.
**Formalization:** No global ordering on arbitrary sets is introduced. -/
theorem IsOrdinal.subset_total {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    a ⊆ˢ b ∨ b ⊆ˢ a := by
  classical
  let c := Jech.Chapter01.inter a b
  have hc : IsOrdinal c := ha.inter hb
  by_cases hca : c = a
  · exact Or.inl (hca ▸ inter_subset_right a b)
  by_cases hcb : c = b
  · exact Or.inr (hcb ▸ inter_subset_left a b)
  have hca' := hc.mem_of_subset_of_ne ha (inter_subset_left a b) hca
  have hcb' := hc.mem_of_subset_of_ne hb (inter_subset_right a b) hcb
  exact (hc.not_mem_self (mem_inter.mpr ⟨hca', hcb'⟩)).elim

/-- **Source:** Jech, Chapter 2, equation (2.1), p.20.
**Statement:** Two ordinals compare by membership or equality.
**Proof:** Inclusion comparability and Lemma 2.11(iii) give the alternatives.
**Formalization:** Irreflexivity and asymmetry separately establish exclusivity. -/
theorem IsOrdinal.trichotomy {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    a ∈ˢ b ∨ a = b ∨ b ∈ˢ a := by
  classical
  by_cases he : a = b
  · exact Or.inr (Or.inl he)
  rcases ha.subset_total hb with hab | hba
  · exact Or.inl (ha.mem_of_subset_of_ne hb hab he)
  · exact Or.inr (Or.inr (hb.mem_of_subset_of_ne ha hba (Ne.symm he)))

/-- **Source:** Jech, Chapter 2, equations (2.1)–(2.2), p.20.
**Statement:** Inclusion between ordinals means equality or membership.
**Proof:** A strict inclusion gives membership; membership gives inclusion
by transitivity of the larger ordinal.
**Formalization:** Set inclusion is the non-strict ordinal comparison. -/
theorem IsOrdinal.subset_iff {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    a ⊆ˢ b ↔ a = b ∨ a ∈ˢ b := by
  classical
  constructor
  · intro h
    by_cases he : a = b
    · exact Or.inl he
    · exact Or.inr (ha.mem_of_subset_of_ne hb h he)
  · rintro (rfl | h)
    · exact fun _ hx => hx
    · exact hb.subset_of_mem h

/-- **Source:** Jech, Chapter 2, equation (2.2), p.20.
**Statement:** An ordinal is exactly the class of smaller ordinals.
**Proof:** Every member is an ordinal, and smaller means membership.
**Formalization:** States a membership characterization without forming
an unbounded collection as a set. -/
theorem IsOrdinal.mem_iff_predecessor {a x : V} (ha : IsOrdinal a) :
    x ∈ˢ a ↔ IsOrdinal x ∧ x ∈ˢ a :=
  ⟨fun hx => ⟨ha.mem hx, hx⟩, And.right⟩

/-- **Source:** Jech, Chapter 2, initial segments and equation (2.2), pp.18–20.
**Statement:** The membership initial segment of an ordinal at one of its
members is that member itself.
**Proof:** Its elements are precisely the member's elements; transitivity
supplies the carrier bound.
**Formalization:** Identifies the generic initial-segment construction with
the set-coded predecessor ordinal. -/
theorem IsOrdinal.initialSegment_eq {a b : V} (ha : IsOrdinal a) (hb : b ∈ˢ a) :
    initialSegment (fun x y : V => x ∈ˢ y) a b = b := by
  apply ext
  intro x
  change x ∈ˢ sep a (fun y => y ∈ˢ b) ↔ x ∈ˢ b
  rw [mem_sep]
  exact ⟨And.right, fun hx => ⟨ha.1 b x hb hx, hx⟩⟩

/-!
## Least ordinals in a class

**Equation (2.3).** Every nonempty class of ordinals has a least member.
This least member is also the intersection of the class: an object belongs
to it exactly when it belongs to every ordinal in the class.

The word **class** matters. We are not assuming that all qualifying ordinals
fit inside one set. The proof needs only one ordinal from the class as a
temporary bound.

<details class="proof" markdown="1">
<summary>Proof</summary>

Choose an ordinal $\alpha$ in the class $C$. If no member of $C$ lies
below $\alpha$, then $\alpha$ is least by ordinal comparison. Otherwise,
Separation forms the nonempty set $C\cap\alpha$, and the well-order of
$\alpha$ gives its least member $\mu$. Any member of $C$ below $\mu$
would also belong to $C\cap\alpha$, a contradiction. Thus $\mu$ is
least in the entire class.

Every other member of $C$ contains $\mu$ as a subset, so every element
of $\mu$ belongs to every member of $C$. Conversely, an object common
to all members of $C$ belongs to $\mu$, since $\mu$ itself is in $C$.

</details>
-/

/-- **Source:** Jech, Chapter 2, equation (2.3), p.20.
**Statement:** Every nonempty class of ordinals has a least member.
**Proof:** Choose one member and minimize among its predecessors in the class;
if there are none, the chosen member is already least.
**Formalization:** Classes are external predicates, as in Chapter 1. Only a
bounded subclass is separated into a set.
**Axiom note:** Uses semantic Separation; no set of all ordinals is assumed. -/
theorem ordinal_class_least (C : V → Prop) (hC : ∀ a, C a → IsOrdinal a)
    (hne : ∃ a, C a) : ∃ m, C m ∧ ∀ x, C x → x = m ∨ m ∈ˢ x := by
  classical
  obtain ⟨a, haC⟩ := hne
  have ha := hC a haC
  by_cases hex : ∃ x, x ∈ˢ a ∧ C x
  · obtain ⟨m, hm, hmin⟩ := ha.2.least (sep a C) sep_subset
      (by obtain ⟨x, hx, hxC⟩ := hex; exact ⟨x, mem_sep.mpr ⟨hx, hxC⟩⟩)
    obtain ⟨hma, hmC⟩ := mem_sep.mp hm
    have hmO := hC m hmC
    refine ⟨m, hmC, ?_⟩
    intro x hxC
    rcases hmO.trichotomy (hC x hxC) with hmx | he | hxm
    · exact Or.inr hmx
    · exact Or.inl he.symm
    · have hxB := mem_sep.mpr ⟨ha.1 m x hma hxm, hxC⟩
      rcases hmin x hxB with he | hmx
      · subst x
        exact (hmO.not_mem_self hxm).elim
      · exact (hmO.mem_asymm hxm hmx).elim
  · refine ⟨a, haC, ?_⟩
    intro x hxC
    rcases ha.trichotomy (hC x hxC) with hax | he | hxa
    · exact Or.inr hax
    · exact Or.inl he.symm
    · exact (hex ⟨x, hxa, hxC⟩).elim

/-- **Source:** Jech, Chapter 2, equation (2.3), p.20.
**Statement:** The least member of a nonempty ordinal class represents its
intersection and belongs to that class.
**Proof:** Leastness makes it a subset of every class member, and it itself
is one of the members being intersected.
**Formalization:** Gives an actual set witness for the class intersection. -/
theorem ordinal_class_intersection (C : V → Prop)
    (hC : ∀ a, C a → IsOrdinal a) (hne : ∃ a, C a) :
    ∃ m, C m ∧ IsOrdinal m ∧ ∀ x, x ∈ˢ m ↔ ∀ a, C a → x ∈ˢ a := by
  obtain ⟨m, hm, hmin⟩ := ordinal_class_least C hC hne
  refine ⟨m, hm, hC m hm, ?_⟩
  intro x
  constructor
  · intro hxm a ha
    rcases hmin a ha with he | hma
    · exact he.symm ▸ hxm
    · exact (hC a ha).1 m x hma hxm
  · exact fun hx => hx m hm

/-!
## Suprema and successors

**Equations (2.4–2.5).** The union of a set of ordinals is an ordinal and
is their least upper bound. This remains true for the empty family: its
supremum is zero. The successor $\alpha^+=\alpha\cup\{\alpha\}$ is
an ordinal and is the least ordinal strictly greater than $\alpha$.

For example, the union of $\{2,5\}$ is $5$, because $2\subseteq5$.
Taking a supremum does not generally produce a new element beyond every
member of the family. Taking a successor does: $\alpha\in\alpha^+$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Every member of a union of ordinals is an ordinal. The union is transitive
because each contributing ordinal is transitive. Membership is a strict
linear order on its elements by ordinal comparison, and any nonempty
subset has a least member by the class-leastness argument. This proves
that the union is an ordinal. A set contains that union exactly when it
contains every member of the family as a subset, which is the defining
least-upper-bound property.

The successor is transitive. Its elements are the old ordinals below
$\alpha$ together with $\alpha$ itself, so the same leastness argument
makes it well-ordered. If $\alpha\in\beta$ and $\beta$ is an ordinal,
both $\alpha$ and all its members lie in $\beta$; hence
$\alpha^+\subseteq\beta$.

</details>
-/

/-- **Source:** Jech, Chapter 2, equations (2.4)–(2.5), p.20, common argument.
**Statement:** A transitive set all of whose members are ordinals is an ordinal.
**Proof:** Ordinal comparison gives the strict linear order, and class
leastness gives a least member of every nonempty subset.
**Formalization:** A derived characterization, not a stronger primitive definition. -/
theorem ordinal_of_transitive_of_members {A : V} (hA : TransitiveSet A)
    (hm : ∀ x, x ∈ˢ A → IsOrdinal x) : IsOrdinal A := by
  refine ⟨hA, ?_⟩
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
  · intro x hx
    exact (hm x hx).not_mem_self
  · intro x y z _ _ hz hxy hyz
    exact (hm z hz).1 y x hyz hxy
  · intro x y hx hy
    exact (hm x hx).trichotomy (hm y hy)
  · intro B hB hne
    exact ordinal_class_least (fun x => x ∈ˢ B) (fun x hx => hm x (hB x hx)) hne

/-- **Source:** Jech, Chapter 2, equation (2.4), p.20.
**Statement:** The union of any set of ordinals is an ordinal.
**Proof:** The union is transitive and its members are ordinals.
**Formalization:** Includes the empty-family case, whose union is empty. -/
theorem ordinal_union {X : V} (hX : ∀ a, a ∈ˢ X → IsOrdinal a) :
    IsOrdinal (sUnion X) := by
  apply ordinal_of_transitive_of_members
  · intro x y hx hy
    obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨a, ha, (hX a ha).1 x y hxa hy⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
    exact (hX a ha).mem hxa

/-- **Source:** Jech, Chapter 2, equation (2.4), p.20, upper-bound property.
**Statement:** Every member of a family is a subset of its union.
**Proof:** Each element has that member as its union witness.
**Formalization:** This set law is stated without unnecessary ordinal hypotheses. -/
theorem subset_union_of_mem {X a : V} (ha : a ∈ˢ X) : a ⊆ˢ sUnion X :=
  fun _ hx => mem_sUnion.mpr ⟨a, ha, hx⟩

/-- **Source:** Jech, Chapter 2, equation (2.4), p.20, least-upper-bound property.
**Statement:** A union is a subset of a set exactly when each contributing
set is a subset of it.
**Proof:** Unpack a union witness in one direction and supply one in the other.
**Formalization:** Together with ordinal_union and ordinal inclusion comparison,
this is the precise supremum property. -/
theorem union_subset_iff {X b : V} :
    sUnion X ⊆ˢ b ↔ ∀ a, a ∈ˢ X → a ⊆ˢ b := by
  constructor
  · intro h a ha x hx
    exact h x (mem_sUnion.mpr ⟨a, ha, hx⟩)
  · intro h x hx
    obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
    exact h a ha x hxa

/-- **Source:** Jech, Chapter 2, equation (2.5), p.20.
**Statement:** The successor of an ordinal is an ordinal.
**Proof:** Successor preserves set transitivity, and its members are the
original ordinal or its ordinal members.
**Formalization:** Reuses the same von Neumann successor as Chapter 1. -/
theorem IsOrdinal.succ {a : V} (ha : IsOrdinal a) : IsOrdinal (vsucc a) := by
  apply ordinal_of_transitive_of_members (transitive_vsucc ha.1)
  intro x hx
  rcases mem_vsucc.mp hx with hx | rfl
  · exact ha.mem hx
  · exact ha

/-- **Source:** Jech, Chapter 2, equation (2.5), p.20.
**Statement:** An ordinal successor is a subset of an ordinal exactly when
its predecessor is a member of that ordinal.
**Proof:** The forward implication uses the newly adjoined predecessor;
the reverse uses transitivity for all old members.
**Formalization:** Expresses that successor is the least strictly larger ordinal. -/
theorem IsOrdinal.succ_subset_iff {a b : V} (hb : IsOrdinal b) :
    vsucc a ⊆ˢ b ↔ a ∈ˢ b := by
  constructor
  · exact fun h => h a (self_mem_vsucc a)
  · intro hab x hx
    rcases mem_vsucc.mp hx with hx | rfl
    · exact hb.1 a x hab hx
    · exact hab

/-!
## There is no set of all ordinals

**Proposition.** The ordinals form a proper class. The ordinal construction
is unbounded: it does not terminate at a largest ordinal.

<details class="proof" markdown="1">
<summary>Proof</summary>

If all ordinals formed a set $O$, then $O$ would be transitive,
because the elements of an ordinal are ordinals. A transitive set of
ordinals is itself an ordinal. Thus $O$ would belong to itself, contrary
to the strictness of its membership order.

</details>

This is a size obstruction to collecting all order types into one set.
It does not prevent quantifying over the class of ordinals or separating
the ordinals lying in a previously given set.
-/

/-- **Source:** Jech, Chapter 2, discussion after equation (2.5), p.20.
**Statement:** The class of all ordinals is a proper class.
**Proof:** A set representing all ordinals would be transitive and hence
an ordinal itself, forcing self-membership.
**Formalization:** Uses the Chapter 1 definition of a proper class.
**Axiom note:** The contradiction uses ordinal strictness rather than global
Regularity or a new universe bound. -/
theorem ordinals_properClass : ProperClass (IsOrdinal : V → Prop) := by
  rintro ⟨O, hO⟩
  have hOrd : IsOrdinal O := by
    apply ordinal_of_transitive_of_members
    · intro x y hx hy
      exact (hO y).mp (((hO x).mpr hx).mem hy)
    · intro x hx
      exact (hO x).mpr hx
  exact hOrd.not_mem_self ((hO O).mp hOrd)

end Jech.Chapter02
