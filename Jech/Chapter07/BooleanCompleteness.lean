import Jech.Chapter07.BooleanDifferences
import Jech.Chapter03.Countability

/-!
# Infinite Boolean sums and products

## Supremum and infimum inside an algebra

Binary Boolean join and meet were proved to be the least upper
bound and greatest lower bound of their operands. Equation (7.22)
extends this order description to an arbitrary internal family
$F\subseteq B$. Its **sum** is its least upper bound, when that
bound belongs to $B$; its **product** is its greatest lower bound.
We keep the existence assertion separate from the notation for a
value. An arbitrary algebra need not contain either bound for an
infinite family.

The empty sum is zero and the empty product is one. These are the
least upper bound and greatest lower bound of the empty family.
A **complete Boolean algebra** contains both bounds for every
subset of its carrier. A **$\kappa$-complete Boolean algebra**
contains them for every family of cardinality less than $\kappa$.
The source uses the latter term for regular uncountable cardinals;
the closure predicate below also makes sense at other bounds, and
results add cardinal restrictions where needed. Countable
completeness includes finite and empty families.

### Complement converts sums into products

Complement reverses order. If $a$ is the sum of the complements of
the members of $F$, then $-a$ is the product of $F$. Double
complementation also gives a bijection between $F$ and its
complement-image family, so this conversion preserves every
cardinality bound. Consequently it suffices to verify existence
of sums, even for the cardinal-bounded version.

<details class="proof" markdown="1">
<summary>Proof of the complement conversion</summary>

For $x\in F$ we have $-x\le a$, hence $-a\le x$.
If $b$ is another lower bound of $F$, each $-x$ lies below $-b$;
leastness gives $a\le-b$, and reversal gives $b\le-a$.
Thus $-a$ is the required greatest lower bound. The size assertion
uses the actual graph of complement restricted to $F$; applying
complement again recovers the original member.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, infinitary sum (7.22), pp.81–82.
**Definition:** A carrier element is the Boolean supremum of F
when F is a carrier subset, it bounds every member, and it lies
below every carrier upper bound.
**Rationale:** Makes existence and the precise carrier explicit.
**Formalization:** Uses the previously derived Boolean order. -/
def IsBooleanSupremum (_hB : IsBooleanAlgebraOn B zero one join meet neg)
    (F a : V) : Prop :=
  F ⊆ˢ B ∧ a ∈ˢ B ∧
    (∀ x, x ∈ˢ F → BooleanLE zero meet neg x a) ∧
    ∀ b, b ∈ˢ B → (∀ x, x ∈ˢ F → BooleanLE zero meet neg x b) →
      BooleanLE zero meet neg a b

/-- **Source:** Jech, Chapter 7, infinitary product (7.22), pp.81–82.
**Definition:** A carrier element is the Boolean infimum of F
when it is its greatest carrier lower bound.
**Rationale:** This is the order meaning of an infinite Boolean product.
**Formalization:** Includes the empty family without a separate exceptional clause. -/
def IsBooleanInfimum (_hB : IsBooleanAlgebraOn B zero one join meet neg)
    (F a : V) : Prop :=
  F ⊆ˢ B ∧ a ∈ˢ B ∧
    (∀ x, x ∈ˢ F → BooleanLE zero meet neg a x) ∧
    ∀ b, b ∈ˢ B → (∀ x, x ∈ˢ F → BooleanLE zero meet neg b x) →
      BooleanLE zero meet neg b a

/-- **Source:** Jech, Chapter 7, completeness after (7.22), p.82.
**Definition:** Every internal subset has both a Boolean supremum and infimum.
**Rationale:** Records existence of all infinite algebra operations.
**Formalization:** Quantifies over actual sets F contained in B. -/
def IsCompleteBooleanAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) : Prop :=
  ∀ F, F ⊆ˢ B → (∃ a, IsBooleanSupremum hB F a) ∧ (∃ a, IsBooleanInfimum hB F a)

/-- **Source:** Jech, Chapter 7, k-completeness after (7.22), p.82.
**Definition:** Families of size less than k have Boolean suprema and infima.
**Rationale:** Measures the size of infinite operations guaranteed to exist.
**Formalization:** CardinalLT is the established internal injection comparison;
regular uncountability is a source context, not needed to form this predicate. -/
def IsKappaCompleteBooleanAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg)
    (k : V) : Prop :=
  ∀ F, F ⊆ˢ B → CardinalLT F k →
    (∃ a, IsBooleanSupremum hB F a) ∧ (∃ a, IsBooleanInfimum hB F a)

/-- **Source:** Jech, Chapter 7, sigma-completeness, p.82.
**Definition:** Every at most countable carrier family has both bounds.
**Rationale:** Includes finite and empty operations in countable completeness.
**Formalization:** Uses actual internal countability from Chapter 3. -/
def IsCountablyCompleteBooleanAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) : Prop :=
  ∀ F, F ⊆ˢ B → AtMostCountable F →
    (∃ a, IsBooleanSupremum hB F a) ∧ (∃ a, IsBooleanInfimum hB F a)

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, uniqueness implicit in (7.22), p.82.
**Statement:** Two suprema of the same family are equal.
**Proof:** Each is below the other by leastness, then apply antisymmetry.
**Formalization:** Makes the infinite sum a uniquely specified value. -/
theorem IsBooleanSupremum.unique {F a b : V}
    (ha : IsBooleanSupremum hB F a) (hb : IsBooleanSupremum hB F b) : a = b :=
  hB.le_antisymm ha.2.1 hb.2.1
    (ha.2.2.2 b hb.2.1 hb.2.2.1) (hb.2.2.2 a ha.2.1 ha.2.2.1)

/-- **Source:** Jech, Chapter 7, uniqueness implicit in (7.22), p.82.
**Statement:** Two infima of the same family are equal.
**Proof:** Each greatest lower bound lies above the other.
**Formalization:** Makes the infinite product uniquely specified. -/
theorem IsBooleanInfimum.unique {F a b : V}
    (ha : IsBooleanInfimum hB F a) (hb : IsBooleanInfimum hB F b) : a = b :=
  hB.le_antisymm ha.2.1 hb.2.1
    (hb.2.2.2 a ha.2.1 ha.2.2.1) (ha.2.2.2 b hb.2.1 hb.2.2.1)

/-- **Source:** Jech, Chapter 7, empty sum after (7.22), p.82.
**Statement:** Zero is the supremum of the empty family.
**Proof:** Every carrier element is an upper bound and zero is least.
**Formalization:** Verifies the source convention using the same universal property. -/
theorem IsBooleanAlgebraOn.empty_supremum (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanSupremum hB empty zero := by
  refine ⟨empty_subset _, hB.zero_mem, ?_, ?_⟩
  · intro x hx
    exact (not_mem_empty x hx).elim
  · intro b hb _
    exact hB.zero_le hb

/-- **Source:** Jech, Chapter 7, empty product after (7.22), p.82.
**Statement:** One is the infimum of the empty family.
**Proof:** Every carrier element is a lower bound and one is greatest.
**Formalization:** Includes the empty family in the genuine order definition. -/
theorem IsBooleanAlgebraOn.empty_infimum (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanInfimum hB empty one := by
  refine ⟨empty_subset _, hB.one_mem, ?_, ?_⟩
  · intro x hx
    exact (not_mem_empty x hx).elim
  · intro b hb _
    exact hB.le_one hb

/-- **Source:** Jech, Chapter 7, connection with suprema in (7.22), p.82.
**Statement:** The Boolean supremum predicate is the established
strict-order supremum predicate, with the family carrier condition.
**Proof:** Rewrite non-strict comparisons as equality or strict comparison.
**Formalization:** Connects the new convenient interface to earlier order theory. -/
theorem booleanSupremum_iff_order {F a : V} :
    IsBooleanSupremum hB F a ↔
      F ⊆ˢ B ∧ IsSupremumOf (BooleanLT zero meet neg) B F a := by
  constructor
  · rintro ⟨hF, ha, hu, hl⟩
    refine ⟨hF, ⟨ha, fun x hx => (hB.le_iff_eq_or_lt (hF x hx) ha).mp (hu x hx)⟩, ?_⟩
    intro b hb
    exact (hB.le_iff_eq_or_lt ha hb.1).mp
      (hl b hb.1 (fun x hx => (hB.le_iff_eq_or_lt (hF x hx) hb.1).mpr (hb.2 x hx)))
  · rintro ⟨hF, ⟨ha, hu⟩, hl⟩
    refine ⟨hF, ha, fun x hx => (hB.le_iff_eq_or_lt (hF x hx) ha).mpr (hu x hx), ?_⟩
    intro b hb hub
    exact (hB.le_iff_eq_or_lt ha hb).mpr
      (hl b ⟨hb, fun x hx => (hB.le_iff_eq_or_lt (hF x hx) hb).mp (hub x hx)⟩)

/-- **Source:** Jech, Chapter 7, cardinal sizes under complement, p.82.
**Statement:** A carrier family and its complement-image family are equinumerous.
**Proof:** The graph of complement is bijective by double complementation.
**Formalization:** No choice of members or well-ordering is needed. -/
theorem booleanComplement_equinumerous (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {F : V} (hF : F ⊆ˢ B) : EquinumerousSets F (image neg F) := by
  refine ⟨graph F neg, graph_isBijectionFrom
    (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) ?_ ?_⟩
  · intro x y hx hy he
    exact hB.neg_injective (hF x hx) (hF y hy) he
  · intro y hy
    obtain ⟨x, hx, he⟩ := mem_image.mp hy
    exact ⟨x, hx, he.symm⟩

/-- **Source:** Jech, Chapter 7, infinitary De Morgan duality, p.82.
**Statement:** Complement of a sum of complements is the corresponding product.
**Proof:** Reverse every comparison in the sum universal property.
**Formalization:** The image family is an actual Replacement image. -/
theorem IsBooleanSupremum.complement_infimum {F a : V}
    (hF : F ⊆ˢ B) (ha : IsBooleanSupremum hB (image neg F) a) :
    IsBooleanInfimum hB F (neg a) := by
  refine ⟨hF, hB.neg_closed ha.2.1, ?_, ?_⟩
  · intro x hx
    have h := hB.neg_antitone (hB.neg_closed (hF x hx)) ha.2.1
      (ha.2.2.1 (neg x) (mem_image.mpr ⟨x, hx, rfl⟩))
    rwa [hB.neg_neg (hF x hx)] at h
  · intro b hb hl
    have hn : BooleanLE zero meet neg a (neg b) := by
      apply ha.2.2.2 (neg b) (hB.neg_closed hb)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact hB.neg_antitone hb (hF x hx) (hl x hx)
    have h := hB.neg_antitone ha.2.1 (hB.neg_closed hb) hn
    rwa [hB.neg_neg hb] at h

/-- **Source:** Jech, Chapter 7, infinitary De Morgan duality, p.82.
**Statement:** Complement of an infimum is the supremum of the complements.
**Proof:** Reverse every comparison in the infimum universal property.
**Formalization:** Applies also to the empty family and its unit product. -/
theorem IsBooleanInfimum.complement_supremum {F a : V}
    (ha : IsBooleanInfimum hB F a) :
    IsBooleanSupremum hB (image neg F) (neg a) := by
  refine ⟨?_, hB.neg_closed ha.2.1, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hB.neg_closed (ha.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hB.neg_antitone ha.2.1 (ha.1 x hx) (ha.2.2.1 x hx)
  · intro b hb hu
    have hn : BooleanLE zero meet neg (neg b) a := by
      apply ha.2.2.2 (neg b) (hB.neg_closed hb)
      intro x hx
      have h := hB.neg_antitone (hB.neg_closed (ha.1 x hx)) hb
        (hu (neg x) (mem_image.mpr ⟨x, hx, rfl⟩))
      rwa [hB.neg_neg (ha.1 x hx)] at h
    have h := hB.neg_antitone (hB.neg_closed hb) ha.2.1 hn
    rwa [hB.neg_neg hb] at h

/-- **Source:** Jech, Chapter 7, sums suffice for bounded completeness, p.82.
**Statement:** Existence of suprema for every family of size less than k
already implies k-completeness.
**Proof:** Complement the equally small complement-image family.
**Formalization:** The cardinal comparison is transported by an explicit bijection. -/
theorem kappaCompleteBooleanAlgebra_of_suprema {k : V}
    (h : ∀ F, F ⊆ˢ B → CardinalLT F k → ∃ a, IsBooleanSupremum hB F a) :
    IsKappaCompleteBooleanAlgebra hB k := by
  intro F hF hs
  refine ⟨h F hF hs, ?_⟩
  have hN : image neg F ⊆ˢ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hB.neg_closed (hF x hx)
  have he := booleanComplement_equinumerous hB hF
  have hsmall : CardinalLT (image neg F) k := by
    apply cardinalLT_iff.mpr
    exact ⟨he.symm.cardinalLE.trans hs.1,
      fun hr => (cardinalLT_iff.mp hs).2 (hr.trans he.symm.cardinalLE)⟩
  obtain ⟨a, ha⟩ := h (image neg F) hN hsmall
  exact ⟨neg a, ha.complement_infimum hF⟩

/-!
## Exercise 7.26 — Sums alone characterize completeness

**Statement.** Prove that a Boolean algebra is complete if all
its sums exist. In particular, express the product of a family as
the sum of all its lower bounds.

This is a useful general order argument as well as an alternative
to the complement proof. The collection of lower bounds is a
set: separate it from $B$. Its sum remains below each member of
the original family, because each such member is an upper bound
of all the lower bounds. That sum therefore is the largest lower
bound.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.26</summary>

Let $L=\{b\in B:(\forall x\in F)\ b\le x\}$, and let
$a=\sum L$. For each $x\in F$, all members of $L$ lie below
$x$, so leastness of $a$ gives $a\le x$. Thus $a$ is itself a
lower bound. Every lower bound belongs to $L$ and hence lies below
$a$. Therefore $a=\prod F$. The argument also covers $F$ empty:
then $L=B$ and its sum is one.

</details>
-/

/-- **Source:** Jech, Chapter 7, Exercise 7.26, p.88.
**Definition:** The set of carrier lower bounds of an internal family.
**Rationale:** Supplies the actual family whose sum is the product.
**Formalization:** Separation from B gives a bounded set. -/
noncomputable def booleanLowerBounds (B zero : V) (meet : V → V → V) (neg : V → V)
    (F : V) : V :=
  sep B (fun b => ∀ x, x ∈ˢ F → BooleanLE zero meet neg b x)

/-- **Source:** Jech, Chapter 7, Exercise 7.26, p.88.
**Statement:** The supremum of the set of lower bounds is the infimum
of the original carrier family.
**Proof:** Every original member bounds all the lower bounds;
the sum itself therefore remains a lower bound and dominates all others.
**Formalization:** Checks the exact construction suggested by the source hint. -/
theorem supremum_lowerBounds_isInfimum {F a : V} (hF : F ⊆ˢ B)
    (ha : IsBooleanSupremum hB (booleanLowerBounds B zero meet neg F) a) :
    IsBooleanInfimum hB F a := by
  refine ⟨hF, ha.2.1, ?_, ?_⟩
  · intro x hx
    apply ha.2.2.2 x (hF x hx)
    intro b hb
    exact (mem_sep.mp hb).2 x hx
  · intro b hb hl
    exact ha.2.2.1 b (mem_sep.mpr ⟨hb, hl⟩)

/-- **Source:** Jech, Chapter 7, Exercise 7.26, p.88.
**Statement:** A Boolean algebra is complete if and only if every
carrier family has a supremum.
**Proof:** Necessity is part of completeness; sufficiency takes the
supremum of the set of lower bounds.
**Formalization:** Proves full existence of products rather than assuming them. -/
theorem exercise_7_26 :
    IsCompleteBooleanAlgebra hB ↔ ∀ F, F ⊆ˢ B → ∃ a, IsBooleanSupremum hB F a := by
  constructor
  · intro h F hF
    exact (h F hF).1
  · intro h F hF
    refine ⟨h F hF, ?_⟩
    obtain ⟨a, ha⟩ := h (booleanLowerBounds B zero meet neg F) sep_subset
    exact ⟨a, supremum_lowerBounds_isInfimum hF ha⟩

end Jech.Chapter07
