import Jech.Chapter07.BooleanCompleteness
import Jech.Chapter03.Projections

/-!
# Computing with existing infinite sums

## The finite distributive law extends to an existing sum

Completeness guarantees that a sum exists, but the following
identity only needs existence for the particular family involved:

$$b\cdot\sum F=\sum\{b\cdot x:x\in F\}.$$

The right-hand sum exists because the left-hand side has its
universal property. This is the finite-meet distributive law used
both in the quotient-completeness argument on page 82 and later
in the source's infinitary distributive calculations. It makes
no claim about distributing an infinite product over an infinite
sum; those stronger laws receive separate treatment.

The key order equivalence is

$$b\cdot x\le z\quad\Longleftrightarrow\quad x\le(-b)+z.$$

If $z$ bounds each $b\cdot x$, then $(-b)+z$ bounds each $x$;
it therefore bounds their sum. Apply the equivalence once more.
In particular, subtracting a fixed element from a sum is the sum
of the corresponding directed differences.

<details class="proof" markdown="1">
<summary>Proof of distribution over a sum</summary>

For the displayed order equivalence, split $x$ into its part inside
$b$ and its part outside $b$. The first part lies below $z$ and
the second below $-b$, proving one direction. Conversely, meet
$x\le(-b)+z$ with $b$ and distribute. The disjoint term vanishes,
leaving a result below $z$.

Now each $b\cdot x$ lies below $b\cdot\sum F$ by monotonicity.
For any common upper bound $z$, the order equivalence makes
$(-b)+z$ an upper bound of $F$. Leastness of the original sum and
the reverse order equivalence yield $b\cdot\sum F\le z$.
This also treats $F$ empty, whose sum is zero.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, distributive order calculation behind
quotient completeness, p.82, and the infinitary law on p.85.
**Statement:** Meeting x with b lies below z exactly when x lies below
the join of the complement of b and z.
**Proof:** Split x by b in one direction; distribute a meet in the other.
**Formalization:** Derives the equivalence from the finite Boolean laws. -/
theorem IsBooleanAlgebraOn.meet_le_iff_le_neg_join
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {b x z : V} (hb : b ∈ˢ B) (hx : x ∈ˢ B) (hz : z ∈ˢ B) :
    BooleanLE zero meet neg (meet b x) z ↔
      BooleanLE zero meet neg x (join (neg b) z) := by
  have hn := hB.neg_closed hb
  have hj := hB.join_closed hn hz
  constructor
  · intro h
    have hinside : BooleanLE zero meet neg (meet x b) (join (neg b) z) := by
      rw [hB.meet_comm hx hb]
      exact hB.le_trans (hB.meet_closed hb hx) hz hj h (hB.le_join_right hn hz)
    have houtside : BooleanLE zero meet neg (booleanDifference meet neg x b)
        (join (neg b) z) :=
      hB.le_trans (hB.difference_closed hx hb) hn hj
        (hB.meet_le_right hx hn) (hB.le_join_left hn hz)
    have hh := hB.join_le (hB.meet_closed hx hb) (hB.difference_closed hx hb) hj
      hinside houtside
    rwa [hB.split_by hx hb] at hh
  · intro h
    have hh := hB.meet_mono hb hx hb hj (hB.le_refl hb) h
    rw [hB.meet_join_distrib hb hn hz, hB.meet_neg hb,
      hB.zero_join (hB.meet_closed hb hz)] at hh
    exact hB.le_trans (hB.meet_closed hb hx) (hB.meet_closed hb hz) hz
      hh (hB.meet_le_right hb hz)

/-- **Source:** Jech, Chapter 7, finite meet distributes over an
existing infinite sum, pp.82,85.
**Statement:** Meeting a fixed carrier element with a supremum gives
the supremum of its meets with all family members.
**Proof:** Monotonicity gives an upper bound; use the proved order
equivalence to translate any competing upper bound back to the original family.
**Formalization:** Proves existence of the image supremum, without assuming full completeness. -/
theorem IsBooleanSupremum.meet_left {F a b : V}
    (ha : IsBooleanSupremum hB F a) (hb : b ∈ˢ B) :
    IsBooleanSupremum hB (image (fun x => meet b x) F) (meet b a) := by
  refine ⟨?_, hB.meet_closed hb ha.2.1, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hB.meet_closed hb (ha.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hB.meet_mono hb (ha.1 x hx) hb ha.2.1
      (hB.le_refl hb) (ha.2.2.1 x hx)
  · intro z hz hu
    apply (hB.meet_le_iff_le_neg_join hb ha.2.1 hz).mpr
    apply ha.2.2.2 (join (neg b) z) (hB.join_closed (hB.neg_closed hb) hz)
    intro x hx
    exact (hB.meet_le_iff_le_neg_join hb (ha.1 x hx) hz).mp
      (hu (meet b x) (mem_image.mpr ⟨x, hx, rfl⟩))

/-- **Source:** Jech, Chapter 7, the difference sum used for quotient
completeness, p.82.
**Statement:** The difference of a supremum and b is the supremum of
the differences of its members and b.
**Proof:** Commute meet and apply distribution with the fixed complement of b.
**Formalization:** Identifies the exact internal image family needed for ideal closure. -/
theorem IsBooleanSupremum.difference_right {F a b : V}
    (ha : IsBooleanSupremum hB F a) (hb : b ∈ˢ B) :
    IsBooleanSupremum hB (image (fun x => booleanDifference meet neg x b) F)
      (booleanDifference meet neg a b) := by
  have h := ha.meet_left (hB.neg_closed hb)
  have he : image (fun x => meet (neg b) x) F =
      image (fun x => booleanDifference meet neg x b) F := by
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, he⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨x, hx, ?_⟩
      rw [he, booleanDifference, hB.meet_comm (hB.neg_closed hb) (ha.1 x hx)]
    · intro hy
      obtain ⟨x, hx, he⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨x, hx, ?_⟩
      rw [he, booleanDifference, hB.meet_comm (ha.1 x hx) (hB.neg_closed hb)]
  rw [he, hB.meet_comm (hB.neg_closed hb) ha.2.1] at h
  exact h

/-!
## Small image families without a fresh choice principle

If a family has size less than an ordinal, it is already
well-orderable: an injection into that ordinal pulls back an order.
An image of this family has no larger cardinality, because the
least preimage in the inherited well-order gives an injection
back. We will use this fact for families of Boolean differences.
It does not choose arbitrary representatives of quotient classes;
that distinct task is stated separately in the quotient theorem.
-/

/-- **Source:** Jech, Chapter 7, size control in quotient completeness,
p.82; Chapter 3, Exercise 3.7.
**Statement:** An image of a family smaller than an ordinal remains smaller.
**Proof:** Pull back an ordinal order, then use least preimages to
inject the image into the original family and compose comparisons.
**Formalization:** The argument uses no AxiomOfChoice hypothesis. -/
theorem image_cardinalLT_of_ordinal_bound {F k : V} (hk : IsOrdinal k)
    (hF : CardinalLT F k) (H : V → V) : CardinalLT (image H F) k := by
  obtain ⟨f, hf⟩ := hF.1
  obtain ⟨a, ha, he⟩ := HasOrdinalCardinality.of_injection
    (HasOrdinalCardinality.of_ordinal hk) hf
  have hp : ProjectsOnto F (image H F) := by
    refine ⟨graph F H, graph_isFunctionOnto
      (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) ?_⟩
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_image.mp hy
    exact ⟨x, hx, hyx.symm⟩
  have hle : CardinalLE (image H F) F :=
    ((he.symm.projectsOnto.trans hp).cardinalLE_of_ordinal ha).trans he.symm.cardinalLE
  apply cardinalLT_iff.mpr
  exact ⟨hle.trans hF.1, fun h => (cardinalLT_iff.mp hF).2 (h.trans hle)⟩

end Jech.Chapter07
