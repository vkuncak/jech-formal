import Jech.Chapter07.RegularSubalgebras

/-!
# The infinitary laws that every complete Boolean algebra satisfies

## Exercise 7.27 — Distributive and De Morgan identities

**Statement.** In a complete Boolean algebra, verify for every
element $a$ and every family $X$ the distributive identities

$$a\cdot\sum X=\sum\{a\cdot x:x\in X\},\qquad
  a+\prod X=\prod\{a+x:x\in X\},$$

and the De Morgan identities

$$-\sum X=\prod\{-x:x\in X\},\qquad
  -\prod X=\sum\{-x:x\in X\}.$$

Each identity concerns an actual internal family and its image
under a Boolean operation. The empty-family conventions are
included: its sum is zero and its product is one. In fact, each
identity only needs the indicated original bound to exist; it
then proves existence of the bound on the other side.

<details class="proof" markdown="1">
<summary>Solution to Exercise 7.27</summary>

Finite meet distributes over an existing sum by the order
equivalence $a\cdot x\le z$ exactly when $x\le(-a)+z$,
proved earlier. Complement reverses order and is its own inverse,
so the complement of a supremum is the infimum of the complement
family, and the complement of an infimum is its supremum.

To obtain the finite-join law, complement the infimum, distribute
the fixed meet with $-a$ over its complement sum, and complement
again. The finite De Morgan identity turns each resulting member
into $a+x$. Uniqueness of bounds converts these universal-property
statements into the four displayed value equations.

</details>

## Meeting two arbitrary sums

The opening distributive law on page 85 follows by applying the
finite-meet law twice:

$$\left(\sum X\right)\cdot\left(\sum Y\right)
   =\sum\{x\cdot y:(x,y)\in X\times Y\}.$$

An upper bound for all pairwise meets bounds $x\cdot\sum Y$
for every $x\in X$, and therefore bounds the meet of the two
sums. The opposite bound follows from monotonicity. The family
of pairs is the actual Cartesian product and the meet family
is its actual image, so the argument applies equally to empty,
finite, and infinite families.

This identity should be distinguished from the later
$\kappa$-distributive law, which moves an entire infinite
product through a family of sums. The present laws hold in
every complete Boolean algebra; that stronger law requires
a separate hypothesis.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, double complementation of a family, Exercise 7.27, p.88.
**Statement:** Complementing the image family twice returns the original carrier family.
**Proof:** Unpack the two images and apply double complementation pointwise.
**Formalization:** An exact equality of actual internal families. -/
theorem booleanComplement_image_involution
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {F : V} (hF : F ⊆ˢ B) :
    image neg (image neg F) = F := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    simpa only [hB.neg_neg (hF z hz)] using hz
  · intro hx
    exact mem_image.mpr ⟨neg x, mem_image.mpr ⟨x, hx, rfl⟩, (hB.neg_neg (hF x hx)).symm⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.27(ii), first De Morgan law, p.88.
**Statement:** The complement of a supremum is the infimum of the complement image family.
**Proof:** Apply the previously proved complement conversion after identifying the double image with the original family.
**Formalization:** Proves the target infimum exists whenever the original supremum exists. -/
theorem IsBooleanSupremum.complement_image_infimum {F a : V}
    (ha : IsBooleanSupremum hB F a) :
    IsBooleanInfimum hB (image neg F) (neg a) := by
  have hN : image neg F ⊆ˢ B := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact hB.neg_closed (ha.1 y hy)
  have hs : IsBooleanSupremum hB (image neg (image neg F)) a := by
    rw [booleanComplement_image_involution (hB := hB) ha.1]
    exact ha
  exact hs.complement_infimum hN

/-- **Source:** Jech, Chapter 7, Exercise 7.27(i), finite join over an infimum, p.88.
**Statement:** Joining a fixed element with an infimum gives the infimum of the join image family.
**Proof:** Complement the infimum, distribute a finite meet over the resulting sum,
and complement back using both finite and infinitary De Morgan laws.
**Formalization:** No whole-algebra completeness premise is needed beyond the specified bound. -/
theorem IsBooleanInfimum.join_left {F a b : V}
    (ha : IsBooleanInfimum hB F a) (hb : b ∈ˢ B) :
    IsBooleanInfimum hB (image (fun x => join b x) F) (join b a) := by
  have hs := (ha.complement_supremum.meet_left (hB.neg_closed hb)).complement_image_infimum
  have hi : image neg (image (fun x => meet (neg b) x) (image neg F)) =
      image (fun x => join b x) F := by
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      refine mem_image.mpr ⟨x, hx, ?_⟩
      rw [hB.neg_meet (hB.neg_closed hb) (hB.neg_closed (ha.1 x hx)),
        hB.neg_neg hb, hB.neg_neg (ha.1 x hx)]
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨meet (neg b) (neg x), mem_image.mpr
        ⟨neg x, mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [hB.neg_meet (hB.neg_closed hb) (hB.neg_closed (ha.1 x hx)),
        hB.neg_neg hb, hB.neg_neg (ha.1 x hx)]
  rw [hi, hB.neg_meet (hB.neg_closed hb) (hB.neg_closed ha.2.1),
    hB.neg_neg hb, hB.neg_neg ha.2.1] at hs
  exact hs

/-- **Source:** Jech, Chapter 7, Exercise 7.27(i–ii), p.88.
**Statement:** A complete Boolean algebra satisfies both finite/infinite distributive identities
and both infinite De Morgan identities, with the actual sum and product values.
**Proof:** Apply the four established bound-preservation theorems and uniqueness of each target bound.
**Formalization:** Includes the empty-family cases and requires no additional Choice. -/
theorem exercise_7_27 (hcomplete : IsCompleteBooleanAlgebra hB) {a F : V}
    (ha : a ∈ˢ B) (hF : F ⊆ˢ B) :
    (meet a (booleanSum hB F) = booleanSum hB (image (fun x => meet a x) F) ∧
      join a (booleanProduct hB F) = booleanProduct hB (image (fun x => join a x) F)) ∧
    (neg (booleanSum hB F) = booleanProduct hB (image neg F) ∧
      neg (booleanProduct hB F) = booleanSum hB (image neg F)) := by
  have hs := booleanSum_spec (hcomplete F hF).1
  have hi := booleanProduct_spec (hcomplete F hF).2
  exact ⟨⟨(hs.meet_left ha).sum_eq.symm, (hi.join_left ha).product_eq.symm⟩,
    ⟨hs.complement_image_infimum.product_eq.symm, hi.complement_supremum.sum_eq.symm⟩⟩

/-- **Source:** Jech, Chapter 7, pairwise meet family in the law preceding (7.28), p.85.
**Definition:** The image of the actual Cartesian product under Boolean meet.
**Rationale:** Represents all terms occurring after distributing the meet of two sums.
**Formalization:** Ordered-pair coordinates are the established internal pair projections. -/
noncomputable def booleanPairwiseMeets
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (F G : V) : V :=
  image (fun p => meet (pairFirst p) (pairSecond p)) (prod F G)

/-- **Source:** Jech, Chapter 7, the terms in the pairwise distributive law, p.85.
**Statement:** Membership in the pairwise meet family is exactly a meet of one member from each family.
**Proof:** Unpack the image and Cartesian product, and evaluate both pair projections.
**Formalization:** Gives an exact actual-family membership test. -/
theorem mem_booleanPairwiseMeets {F G z : V} :
    z ∈ˢ booleanPairwiseMeets hB F G ↔
      ∃ x, x ∈ˢ F ∧ ∃ y, y ∈ˢ G ∧ z = meet x y := by
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact ⟨x, hx, y, hy, by rw [pairFirst_kpair, pairSecond_kpair]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact mem_image.mpr ⟨kpair x y, mem_prod.mpr ⟨x, hx, y, hy, rfl⟩,
      by rw [pairFirst_kpair, pairSecond_kpair]⟩

/-- **Source:** Jech, Chapter 7, meet of two arbitrary sums, p.85.
**Statement:** The meet of two existing suprema is the supremum of their pairwise meet family.
**Proof:** Monotonicity gives the upper bound; apply the finite-meet law first to the second family and then to the first to prove leastness.
**Formalization:** Both families and their product are actual internal sets; empty families are included. -/
theorem IsBooleanSupremum.meet_supremum {F G a b : V}
    (ha : IsBooleanSupremum hB F a) (hb : IsBooleanSupremum hB G b) :
    IsBooleanSupremum hB (booleanPairwiseMeets hB F G) (meet a b) := by
  refine ⟨?_, hB.meet_closed ha.2.1 hb.2.1, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_booleanPairwiseMeets.mp hz
    exact hB.meet_closed (ha.1 x hx) (hb.1 y hy)
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_booleanPairwiseMeets.mp hz
    exact hB.meet_mono (ha.1 x hx) (hb.1 y hy) ha.2.1 hb.2.1
      (ha.2.2.1 x hx) (hb.2.2.1 y hy)
  · intro z hz hub
    have hh : BooleanLE zero meet neg (meet b a) z := by
      apply (ha.meet_left hb.2.1).2.2.2 z hz
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      rw [hB.meet_comm hb.2.1 (ha.1 x hx)]
      apply (hb.meet_left (ha.1 x hx)).2.2.2 z hz
      intro t ht
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      exact hub _ (mem_booleanPairwiseMeets.mpr ⟨x, hx, y, hy, rfl⟩)
    simpa only [hB.meet_comm hb.2.1 ha.2.1] using hh

/-- **Source:** Jech, Chapter 7, the general pairwise distributive equation, p.85.
**Statement:** The meet of two actual sums is the actual sum of all pairwise meets.
**Proof:** Use completeness for the original sums and the proved universal property of their meet.
**Formalization:** Supplies the displayed source identity without any distributivity assumption beyond the Boolean laws. -/
theorem booleanSum_meet_booleanSum (hc : IsCompleteBooleanAlgebra hB)
    {F G : V} (hF : F ⊆ˢ B) (hG : G ⊆ˢ B) :
    meet (booleanSum hB F) (booleanSum hB G) = booleanSum hB (booleanPairwiseMeets hB F G) :=
  ((booleanSum_spec (hc F hF).1).meet_supremum (booleanSum_spec (hc G hG).1)).sum_eq.symm

end Jech.Chapter07
