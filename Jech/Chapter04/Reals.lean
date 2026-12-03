import Jech.Chapter04.DedekindCompletion
import Init.Grind.Ordered.Rat
import Lean.Elab.Tactic.Grind

/-!
# Arithmetic on the rational cuts

## From the completed order to a number system

The preceding construction defines the real carrier as the set of
Dedekind cuts in the rationals. A real $x$ is represented by its lower
part: the rational numbers strictly below it. This representation already
gives a complete linear order. We now define the arithmetic operations
on these very same sets and verify the laws needed to call the result
an ordered field.

The first step is addition. If $a<x$ and $b<y$ are rational, then
$a+b<x+y$. Conversely, every rational below a real sum can be written
as such a sum of two rational lower bounds. We therefore define the
lower cut of $x+y$ to contain exactly these rational sums.

Negation reverses the two sides of a cut. Simply negating all excluded
rationals could leave a greatest point, so we take all rationals strictly
below a negative upper bound:

$$q\in -x\quad\Longleftrightarrow\quad
  \text{there is a rational }b\notin x\text{ with }q<-b.$$

These descriptions construct subsets of the existing rational carrier
by bounded Separation. Auxiliary core rational values only describe
their membership through the already proved code/value correspondence;
there is no second real universe or assumed real-field structure.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rational Dedekind construction and its
ordered-field prerequisite, pp. 37–39.
**Definition:** Form the subset of the internal rational carrier described
by a predicate on its uniquely decoded rational values.
**Rationale:** This gives a bounded construction for arithmetic lower sets.
**Formalization:** A representation bridge using Separation, not an image
of an external unbounded real type. -/
noncomputable def rationalCutSet (P : Rat → Prop) : V :=
  sep rationalSet (fun q => P (rationalValue q))

/-- **Source:** Jech, Chapter 4, rational-cut representation bridge,
pp. 37–39. **Statement:** Membership of a rational name in a constructed
lower subset is exactly its defining predicate.
**Proof:** Decode the rational name in the Separation law.
**Formalization:** Connects external arithmetic formulas to internal membership. -/
theorem rationalCode_mem_cutSet {P : Rat → Prop} {q : Rat} :
    rationalCode q ∈ˢ (rationalCutSet P : V) ↔ P q := by
  change rationalCode q ∈ˢ sep rationalSet (fun x => P (rationalValue x)) ↔ P q
  rw [mem_sep, rationalValue_code]
  exact ⟨And.right, fun h => ⟨rationalCode_mem q, h⟩⟩

/-- **Source:** Jech, Chapter 4, rational-cut representation bridge,
pp. 37–39. **Statement:** Equivalent rational predicates define the same
internal lower subset. **Proof:** Every member of the bounding carrier
has a unique rational name. **Formalization:** Equality is actual set extensionality. -/
theorem rationalCutSet_ext {P Q : Rat → Prop} (he : ∀ q, P q ↔ Q q) :
    (rationalCutSet P : V) = rationalCutSet Q := by
  apply ext
  intro x
  change x ∈ˢ sep rationalSet (fun q => P (rationalValue q)) ↔
    x ∈ˢ sep rationalSet (fun q => Q (rationalValue q))
  rw [mem_sep, mem_sep]
  exact ⟨fun h => ⟨h.1, (he _).mp h.2⟩, fun h => ⟨h.1, (he _).mpr h.2⟩⟩

/-- **Source:** Jech, Chapter 4, rational-cut construction, p. 39.
**Statement:** A rational predicate defines a real cut if it is inhabited,
excludes a rational, is downward closed, and has no greatest satisfying point.
**Proof:** Transfer each condition to the exact internal lower-cut predicate.
**Formalization:** Every output is a member of the already constructed real carrier. -/
theorem rationalCutSet_mem_realSet {P : Rat → Prop}
    (hi : ∃ q, P q) (he : ∃ q, ¬ P q)
    (hd : ∀ {a b}, a < b → P b → P a)
    (hr : ∀ a, P a → ∃ b, P b ∧ a < b) :
    (rationalCutSet P : V) ∈ˢ realSet := by
  apply mem_realSet.mpr
  refine {
    subset := fun _ hx => (mem_sep.mp hx).1
    inhabited := ?_
    excluded := ?_
    downward := ?_
    rounded := ?_ }
  · obtain ⟨q, hq⟩ := hi
    exact ⟨rationalCode q, rationalCode_mem_cutSet.mpr hq⟩
  · obtain ⟨q, hq⟩ := he
    exact ⟨rationalCode q, rationalCode_mem q,
      fun h => hq (rationalCode_mem_cutSet.mp h)⟩
  · intro x hx y hy hxy
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp hx
    obtain ⟨b, rfl⟩ := mem_rationalSet.mp (mem_sep.mp hy).1
    exact rationalCode_mem_cutSet.mpr
      (hd ((rationalCode_lt_iff a b).mp hxy) (rationalCode_mem_cutSet.mp hy))
  · intro x hx
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp (mem_sep.mp hx).1
    obtain ⟨b, hb, hab⟩ := hr a (rationalCode_mem_cutSet.mp hx)
    exact ⟨rationalCode b, rationalCode_mem_cutSet.mpr hb,
      (rationalCode_lt_iff a b).mpr hab⟩

/-- **Source:** Jech, Chapter 4, properties of real lower cuts, p. 39.
**Statement:** Every real cut contains a rational name.
**Proof:** Its nonempty lower part is contained in the rational carrier.
**Formalization:** Exposes the exact arithmetic representation of a member. -/
theorem real_rat_inhabited {x : V} (hx : x ∈ˢ (realSet : V)) :
    ∃ q : Rat, rationalCode q ∈ˢ x := by
  obtain ⟨a, ha⟩ := (mem_realSet.mp hx).inhabited
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp ((mem_realSet.mp hx).subset a ha)
  exact ⟨q, ha⟩

/-- **Source:** Jech, Chapter 4, properties of real lower cuts, p. 39.
**Statement:** Every real cut excludes a rational name.
**Proof:** Name one member of its nonempty rational upper part.
**Formalization:** Supplies the boundedness witness used in arithmetic closure. -/
theorem real_rat_excluded {x : V} (hx : x ∈ˢ (realSet : V)) :
    ∃ q : Rat, ¬ rationalCode q ∈ˢ x := by
  obtain ⟨a, ha, hax⟩ := (mem_realSet.mp hx).excluded
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp ha
  exact ⟨q, hax⟩

/-- **Source:** Jech, Chapter 4, properties of real lower cuts, p. 39.
**Statement:** A rational below a member of a real cut also belongs to it.
**Proof:** Apply downward closure through order preservation of rational names.
**Formalization:** The output is membership in the original internal cut. -/
theorem real_rat_downward {x : V} (hx : x ∈ˢ (realSet : V)) {p q : Rat}
    (hpq : p < q) (hq : rationalCode q ∈ˢ x) : rationalCode p ∈ˢ x :=
  (mem_realSet.mp hx).downward _ (rationalCode_mem p) _ hq
    ((rationalCode_lt_iff p q).mpr hpq)

/-- **Source:** Jech, Chapter 4, properties of real lower cuts, p. 39.
**Statement:** Above each rational member of a real cut is another rational
member. **Proof:** Name a larger lower-part point supplied by roundedness.
**Formalization:** This is the arithmetic form of no greatest lower member. -/
theorem real_rat_rounded {x : V} (hx : x ∈ˢ (realSet : V)) {p : Rat}
    (hp : rationalCode p ∈ˢ x) : ∃ q : Rat, rationalCode q ∈ˢ x ∧ p < q := by
  obtain ⟨b, hb, hpb⟩ := (mem_realSet.mp hx).rounded _ hp
  obtain ⟨q, rfl⟩ := mem_rationalSet.mp ((mem_realSet.mp hx).subset b hb)
  exact ⟨q, hb, (rationalCode_lt_iff p q).mp hpb⟩

/-- **Source:** Jech, Chapter 4, separation of a cut's two parts, p. 39.
**Statement:** A rational member of a real cut is strictly below every
excluded rational. **Proof:** Use the generic cut separation theorem.
**Formalization:** A reusable bound in ordinary rational arithmetic. -/
theorem real_rat_lt_excluded {x : V} (hx : x ∈ˢ (realSet : V)) {p q : Rat}
    (hp : rationalCode p ∈ˢ x) (hq : ¬ rationalCode q ∈ˢ x) : p < q :=
  (rationalCode_lt_iff p q).mp
    ((mem_realSet.mp hx).lt_excluded rational_linearOrder hp (rationalCode_mem q) hq)

/-- **Source:** Jech, Chapter 4, real arithmetic by lower cuts, pp. 37–39.
**Statement:** Agreement on all rational names determines a real cut.
**Proof:** Every rational carrier member has such a name, so apply real
extensionality. **Formalization:** The conclusion is equality of the actual sets. -/
theorem real_ext_rat {x y : V} (hx : x ∈ˢ (realSet : V)) (hy : y ∈ˢ (realSet : V))
    (he : ∀ q : Rat, rationalCode q ∈ˢ x ↔ rationalCode q ∈ˢ y) : x = y := by
  apply real_ext hx hy
  intro q hq
  obtain ⟨p, rfl⟩ := mem_rationalSet.mp hq
  exact he p

/-- **Source:** Jech, Chapter 4, rational inclusion in the completion, p. 39.
**Definition:** The real represented by a rational is its principal rational
cut. **Rationale:** This names the composition of the two proved embeddings.
**Formalization:** A convenience bridge into the same internal real carrier. -/
noncomputable def realOfRat (q : Rat) : V := rationalReal (rationalCode q)

/-- **Source:** Jech, Chapter 4, rational inclusion in the completion, p. 39.
**Statement:** Every rational's principal real belongs to the real carrier.
**Proof:** Its rational name has a principal cut.
**Formalization:** No alternate real type is introduced by the bridge. -/
theorem realOfRat_mem (q : Rat) : realOfRat q ∈ˢ (realSet : V) :=
  rationalReal_mem (rationalCode_mem q)

/-- **Source:** Jech, Chapter 4, principal rational cuts, p. 39.
**Statement:** A rational name belongs to a principal real exactly when
its value is strictly below the represented rational.
**Proof:** Combine the two exact order/membership bridge laws.
**Formalization:** The central membership formula for arithmetic preservation. -/
theorem mem_realOfRat {p q : Rat} : rationalCode p ∈ˢ (realOfRat q : V) ↔ p < q := by
  change rationalCode p ∈ˢ rationalReal (rationalCode q : V) ↔ p < q
  rw [mem_rationalReal, rationalCode_lt_iff]
  exact ⟨And.right, fun h => ⟨rationalCode_mem p, h⟩⟩

/-- **Source:** Jech, Chapter 4, real additive identity, pp. 37–39.
**Definition:** Real zero is the cut of negative rationals.
**Rationale:** It is the principal real representing rational zero.
**Formalization:** An actual member of the cut carrier. -/
noncomputable def realZero : V := realOfRat 0

/-- **Source:** Jech, Chapter 4, real multiplicative identity, pp. 37–39.
**Definition:** Real one is the cut of rationals below one.
**Rationale:** It is the principal real representing rational one.
**Formalization:** Uses the same carrier and principal-cut representation. -/
noncomputable def realOne : V := realOfRat 1

/-- **Source:** Jech, Chapter 4, real arithmetic construction, pp. 37–39.
**Definition:** The sum cut contains exactly sums of rational members of
the two input cuts. **Rationale:** These are precisely the rational lower
bounds of the intended sum.
**Formalization:** Bounded Separation constructs the subset of internal Q. -/
noncomputable def realAdd (x y : V) : V :=
  rationalCutSet (fun q => ∃ a b : Rat,
    rationalCode a ∈ˢ x ∧ rationalCode b ∈ˢ y ∧ q = a + b)

/-- **Source:** Jech, Chapter 4, real arithmetic construction, pp. 37–39.
**Definition:** The negative cut contains rationals strictly below the
negative of some excluded rational of the original cut.
**Rationale:** Strictness ensures the lower part has no greatest member.
**Formalization:** This is a bounded internal subset, even before cut closure is proved. -/
noncomputable def realNeg (x : V) : V :=
  rationalCutSet (fun q => ∃ b : Rat, ¬ rationalCode b ∈ˢ x ∧ q < -b)

/-- **Source:** Jech, Chapter 4, sum-cut membership, pp. 37–39.
**Statement:** A rational belongs to the sum cut exactly when it is a sum
of one rational member from each input cut.
**Proof:** Unpack the bounded rational-subset definition.
**Formalization:** Exact membership specification for the constructed operation. -/
theorem mem_realAdd {x y : V} {q : Rat} :
    rationalCode q ∈ˢ realAdd x y ↔
      ∃ a b : Rat, rationalCode a ∈ˢ x ∧ rationalCode b ∈ˢ y ∧ q = a + b :=
  rationalCode_mem_cutSet

/-- **Source:** Jech, Chapter 4, negative-cut membership, pp. 37–39.
**Statement:** A rational belongs to the negative cut exactly when it lies
strictly below a negative excluded rational.
**Proof:** Unpack the bounded rational-subset definition.
**Formalization:** The strict boundary convention is preserved exactly. -/
theorem mem_realNeg {x : V} {q : Rat} :
    rationalCode q ∈ˢ realNeg x ↔ ∃ b : Rat, ¬ rationalCode b ∈ˢ x ∧ q < -b :=
  rationalCode_mem_cutSet

/-!
<details class="proof" markdown="1">
<summary>Why addition and negation give real cuts</summary>

Choose one lower rational from each summand to obtain a member of the
sum. Choose one excluded rational from each; their sum is above every
sum member and is excluded. Moving a proposed sum downward can be
absorbed by moving its first summand downward. Moving that summand
upward inside its cut gives a larger sum member.

For the negative, an excluded rational $b$ supplies every rational
below $-b$ as a member. A member $a$ of the original cut makes $-a$
an excluded value of the negative cut: an alleged witness would place
an excluded original rational below $a$. Downward closure follows from
transitivity, and a rational midpoint gives a larger member below the
same negative upper bound.

</details>
-/

/-- **Source:** Jech, Chapter 4, real field construction, pp. 37–39.
**Statement:** The sum of two real cuts is a real cut.
**Proof:** Sum lower witnesses for nonemptiness and excluded witnesses for
boundedness; translate downward movement into one summand and use its
roundedness for a larger sum member.
**Formalization:** Verifies every Dedekind-cut condition of the concrete set. -/
theorem realAdd_mem_realSet {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) : realAdd x y ∈ˢ (realSet : V) := by
  apply rationalCutSet_mem_realSet
  · obtain ⟨a, ha⟩ := real_rat_inhabited hx
    obtain ⟨b, hb⟩ := real_rat_inhabited hy
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  · obtain ⟨a, ha⟩ := real_rat_excluded hx
    obtain ⟨b, hb⟩ := real_rat_excluded hy
    refine ⟨a + b, ?_⟩
    rintro ⟨c, d, hc, hd, he⟩
    have hca := real_rat_lt_excluded hx hc ha
    have hdb := real_rat_lt_excluded hy hd hb
    grind
  · intro p q hpq hq
    obtain ⟨a, b, ha, hb, he⟩ := hq
    refine ⟨p - b, b, real_rat_downward hx (by grind) ha, hb, ?_⟩
    grind
  · intro q hq
    obtain ⟨a, b, ha, hb, rfl⟩ := hq
    obtain ⟨c, hc, hac⟩ := real_rat_rounded hx ha
    exact ⟨c + b, ⟨c, b, hc, hb, rfl⟩, by grind⟩

/-- **Source:** Jech, Chapter 4, real field construction, pp. 37–39.
**Statement:** The negative of a real cut is a real cut.
**Proof:** Exchange lower and upper witnesses with sign reversal, then
use strict lower closure and rational midpoints.
**Formalization:** The nonempty/proper/rounded conditions are all proved. -/
theorem realNeg_mem_realSet {x : V} (hx : x ∈ˢ (realSet : V)) :
    realNeg x ∈ˢ (realSet : V) := by
  apply rationalCutSet_mem_realSet
  · obtain ⟨b, hb⟩ := real_rat_excluded hx
    exact ⟨-b - 1, b, hb, by grind⟩
  · obtain ⟨a, ha⟩ := real_rat_inhabited hx
    refine ⟨-a, ?_⟩
    rintro ⟨b, hb, hlt⟩
    exact hb (real_rat_downward hx (by grind) ha)
  · intro p q hpq hq
    obtain ⟨b, hb, hqb⟩ := hq
    exact ⟨b, hb, by grind⟩
  · intro q hq
    obtain ⟨b, hb, hqb⟩ := hq
    exact ⟨(q + -b) / 2, ⟨b, hb, by grind⟩, by grind⟩

/-!
## Addition agrees with rational arithmetic

**Proposition.** Addition of real cuts is commutative and associative,
and real zero is an additive identity. Adding principal rational cuts
gives the principal cut of the rational sum; negating a principal cut
gives the principal cut of the negative rational. Applying negation
twice recovers the original real cut.

<details class="proof" markdown="1">
<summary>Proof of these identities</summary>

Commutativity exchanges the two rational summands, and associativity
regroups three summands. A sum with a negative rational lies below its
other summand; conversely, roundedness lets any member of a cut be
written as a slightly larger member plus a negative rational. This
proves the zero identity.

For rational principal cuts, a sum of strict lower bounds is below the
sum of the endpoints. Given a rational strictly below that endpoint
sum, divide its positive shortfall between the two summands. This
produces strict lower bounds adding to the given rational. Negation of
a principal cut follows directly by using its endpoint as an excluded
rational. To recover a cut after two negations, use roundedness in one
direction and the exclusion witness in the other.

</details>
-/

/-- **Source:** Jech, Chapter 4, real arithmetic prerequisite, pp. 37–39.
**Statement:** Real zero and real one are members of the constructed carrier.
**Proof:** They are principal rational cuts.
**Formalization:** Both constants use the same Dedekind representation. -/
theorem real_zero_one_mem : (realZero : V) ∈ˢ realSet ∧ (realOne : V) ∈ˢ realSet :=
  ⟨realOfRat_mem 0, realOfRat_mem 1⟩

/-- **Source:** Jech, Chapter 4, real additive law, pp. 37–39.
**Statement:** Addition of cuts is commutative.
**Proof:** Exchange the two rational witnesses and commute their sum.
**Formalization:** The bounded definitions satisfy this identity even before
restricting the inputs to genuine cuts. -/
theorem realAdd_comm (x y : V) : realAdd x y = realAdd y x := by
  apply rationalCutSet_ext
  intro q
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    exact ⟨b, a, hb, ha, by grind⟩
  · rintro ⟨a, b, ha, hb, he⟩
    exact ⟨b, a, hb, ha, by grind⟩

/-- **Source:** Jech, Chapter 4, real additive law, pp. 37–39.
**Statement:** Addition of cuts is associative.
**Proof:** Unpack the inner sum witness and regroup the three rational summands.
**Formalization:** Proves equality of the actual bounded sum sets. -/
theorem realAdd_assoc (x y z : V) :
    realAdd (realAdd x y) z = realAdd x (realAdd y z) := by
  apply rationalCutSet_ext
  intro q
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨c, d, hc, hd, rfl⟩ := mem_realAdd.mp ha
    exact ⟨c, d + b, hc, mem_realAdd.mpr ⟨d, b, hd, hb, rfl⟩, Rat.add_assoc c d b⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨c, d, hc, hd, rfl⟩ := mem_realAdd.mp hb
    exact ⟨a + c, d, mem_realAdd.mpr ⟨a, c, ha, hc, rfl⟩, hd, (Rat.add_assoc a c d).symm⟩

/-- **Source:** Jech, Chapter 4, real additive identity, pp. 37–39.
**Statement:** Adding real zero leaves a real cut unchanged.
**Proof:** A negative second summand moves a member downward; conversely
roundedness supplies a larger first summand and a negative difference.
**Formalization:** Uses the principal zero cut's exact membership law. -/
theorem realAdd_zero {x : V} (hx : x ∈ˢ (realSet : V)) : realAdd x realZero = x := by
  apply real_ext_rat (realAdd_mem_realSet hx real_zero_one_mem.1) hx
  intro q
  constructor
  · intro hq
    obtain ⟨a, b, ha, hb, he⟩ := mem_realAdd.mp hq
    have hbneg : b < 0 := mem_realOfRat.mp hb
    exact real_rat_downward hx (by grind) ha
  · intro hq
    obtain ⟨a, ha, hqa⟩ := real_rat_rounded hx hq
    exact mem_realAdd.mpr ⟨a, q - a, ha, mem_realOfRat.mpr (by grind), by grind⟩

/-- **Source:** Jech, Chapter 4, preservation of rational addition,
pp. 37–39. **Statement:** Adding two principal rational reals gives the
principal real of their rational sum.
**Proof:** Lower summands give one inclusion; split a positive shortfall
equally between the two endpoints for the other.
**Formalization:** Establishes compatibility of the constructed real operation. -/
theorem realAdd_realOfRat (p q : Rat) :
    realAdd (realOfRat p : V) (realOfRat q) = realOfRat (p + q) := by
  apply real_ext_rat (realAdd_mem_realSet (realOfRat_mem p) (realOfRat_mem q)) (realOfRat_mem _)
  intro r
  rw [mem_realAdd, mem_realOfRat]
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    have hap := mem_realOfRat.mp ha
    have hbq := mem_realOfRat.mp hb
    grind
  · intro hr
    refine ⟨p - (p + q - r) / 2, q - (p + q - r) / 2, ?_, ?_, ?_⟩
    · exact mem_realOfRat.mpr (by grind)
    · exact mem_realOfRat.mpr (by grind)
    · grind

/-- **Source:** Jech, Chapter 4, preservation of rational negation,
pp. 37–39. **Statement:** Negating a principal rational real gives the
principal real of its negative rational.
**Proof:** Excluded rationals are at least the endpoint; the endpoint itself
is a valid witness for every rational below its negative.
**Formalization:** Preserves the open lower-bound convention exactly. -/
theorem realNeg_realOfRat (p : Rat) :
    realNeg (realOfRat p : V) = realOfRat (-p) := by
  apply real_ext_rat (realNeg_mem_realSet (realOfRat_mem p)) (realOfRat_mem _)
  intro q
  rw [mem_realNeg, mem_realOfRat]
  constructor
  · rintro ⟨b, hb, hqb⟩
    have hbp : ¬ b < p := fun h => hb (mem_realOfRat.mpr h)
    grind
  · intro hq
    exact ⟨p, fun hp => Rat.lt_irrefl (mem_realOfRat.mp hp), hq⟩

/-- **Source:** Jech, Chapter 4, real additive inverse convention,
pp. 37–39. **Statement:** The negative of real zero is real zero.
**Proof:** Rational negation preserves zero and principal cuts preserve negation.
**Formalization:** Verifies the boundary case used in later sign definitions. -/
theorem realNeg_zero : realNeg (realZero : V) = realZero := by
  change realNeg (realOfRat 0 : V) = realOfRat 0
  rw [realNeg_realOfRat, Rat.neg_zero]

/-- **Source:** Jech, Chapter 4, real negation law, pp. 37–39.
**Statement:** Negating a real cut twice recovers the original cut.
**Proof:** A forbidden original member would provide the excluded witness
with a contradictory negative membership; roundedness proves the converse.
**Formalization:** Proves exact equality of the two cut sets. -/
theorem realNeg_neg {x : V} (hx : x ∈ˢ (realSet : V)) : realNeg (realNeg x) = x := by
  apply real_ext_rat (realNeg_mem_realSet (realNeg_mem_realSet hx)) hx
  intro q
  constructor
  · intro hq
    obtain ⟨b, hb, hqb⟩ := mem_realNeg.mp hq
    apply Classical.byContradiction
    intro hqn
    exact hb (mem_realNeg.mpr ⟨q, hqn, by grind⟩)
  · intro hq
    obtain ⟨a, ha, hqa⟩ := real_rat_rounded hx hq
    refine mem_realNeg.mpr ⟨-a, ?_, by grind⟩
    intro hn
    obtain ⟨b, hb, hab⟩ := mem_realNeg.mp hn
    exact hb (real_rat_downward hx (by grind) ha)

/-!
## Approximating both sides of a cut

The additive-inverse identity requires a little more than the formal
definition of a lower set. We need to approximate its boundary from
both sides with an arbitrarily small rational gap.

**Approximation lemma.** For every real cut $x$ and every positive
rational $\varepsilon$, there is a rational $a\in x$ for which
$a+\varepsilon\notin x$.

<details class="proof" markdown="1">
<summary>Proof of the approximation lemma and the additive-inverse identity</summary>

Choose a rational $a_0\in x$ and an excluded rational $b$.
The Archimedean property of the rationals gives a natural $N$ with
$a_0+N\varepsilon>b$, so that point is excluded. In the finite list
$a_0,a_0+\varepsilon,\ldots,a_0+N\varepsilon$, some consecutive
pair crosses from membership to nonmembership. Its first point is the
required $a$. This uses a finite search, not a choice of approximations
for an arbitrary family of cuts.

Every rational sum from $x+(-x)$ is negative: if $a\in x$ and
$q<-b$ with $b\notin x$, then $a<b$ and hence $a+q<0$.
Conversely take a negative rational $r$ and use the approximation lemma
with $\varepsilon=-r/2$. The resulting $a$ belongs to $x$, while
$a+\varepsilon$ is excluded. The rational $r-a$ lies below
$-(a+\varepsilon)$, so it belongs to $-x$, and
$r=a+(r-a)$ belongs to the sum. Thus the sum is exactly real zero.

</details>
-/

/-- **Source:** Jech, Chapter 4, arithmetic of rational cuts underlying the
ordered-field characterization, pp. 37–39.
**Statement:** Every positive rational step crosses a real cut at some
consecutive pair of rational points.
**Proof:** A long enough finite arithmetic progression passes an excluded
upper bound; finite induction finds an adjacent membership transition.
**Formalization:** The progression is auxiliary finite arithmetic, and its
output witnesses membership/nonmembership of actual rational names. -/
theorem real_cut_step {x : V} (hx : x ∈ˢ (realSet : V)) {e : Rat} (he : 0 < e) :
    ∃ a : Rat, rationalCode a ∈ˢ x ∧ ¬ rationalCode (a + e) ∈ˢ x := by
  classical
  obtain ⟨a, ha⟩ := real_rat_inhabited hx
  obtain ⟨b, hb⟩ := real_rat_excluded hx
  obtain ⟨n, hn, hbound⟩ := rational_archimedean (rationalCode_mem ((b - a) / e) (V := V))
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  rw [rationalNat_vnat, rationalCode_lt_iff] at hbound
  have hmul := Rat.mul_lt_mul_of_pos_right hbound he
  rw [Rat.div_mul_cancel (Rat.ne_of_gt he)] at hmul
  have hlast : b < a + (N : Rat) * e := by grind
  have hstop : ¬ rationalCode (a + (N : Rat) * e) ∈ˢ x :=
    fun h => hb (real_rat_downward hx hlast h)
  have hsearch : ∀ k : Nat, ¬ rationalCode (a + (k : Rat) * e) ∈ˢ x →
      ∃ c : Rat, rationalCode c ∈ˢ x ∧ ¬ rationalCode (c + e) ∈ˢ x := by
    intro k
    induction k with
    | zero =>
      intro h
      apply False.elim
      apply h
      change rationalCode (a + (0 : Rat) * e) ∈ˢ x
      simpa only [Rat.zero_mul, Rat.add_zero] using ha
    | succ k ih =>
      intro hnext
      by_cases hk : rationalCode (a + (k : Rat) * e) ∈ˢ x
      · refine ⟨a + (k : Rat) * e, hk, ?_⟩
        intro hmem
        apply hnext
        have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := Rat.natCast_add k 1
        have hval : a + ((k + 1 : Nat) : Rat) * e = (a + (k : Rat) * e) + e := by
          rw [hcast]
          grind
        change rationalCode (a + ((k + 1 : Nat) : Rat) * e) ∈ˢ x
        rw [hval]
        exact hmem
      · exact ih hk
  exact hsearch N hstop

/-- **Source:** Jech, Chapter 4, real additive-inverse law, pp. 37–39.
**Statement:** A real cut plus its negative is real zero.
**Proof:** Lower/excluded separation makes every sum member negative;
the small-gap approximation expresses every negative rational as a sum
of the required two members.
**Formalization:** The inverse law is proved from the concrete cut definitions. -/
theorem realAdd_neg_cancel {x : V} (hx : x ∈ˢ (realSet : V)) :
    realAdd x (realNeg x) = realZero := by
  apply real_ext_rat (realAdd_mem_realSet hx (realNeg_mem_realSet hx)) real_zero_one_mem.1
  intro q
  rw [mem_realAdd]
  change _ ↔ rationalCode q ∈ˢ (realOfRat 0 : V)
  rw [mem_realOfRat]
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    obtain ⟨c, hc, hbc⟩ := mem_realNeg.mp hb
    have hac := real_rat_lt_excluded hx ha hc
    grind
  · intro hq
    have he : (0 : Rat) < -q / 2 := by grind
    obtain ⟨a, ha, hupper⟩ := real_cut_step hx he
    refine ⟨a, q - a, ha, mem_realNeg.mpr ⟨a + (-q / 2), hupper, ?_⟩, ?_⟩ <;> grind

/-- **Source:** Jech, Chapter 4, real additive cancellation, pp. 37–39.
**Statement:** A common real summand can be cancelled from an equality.
**Proof:** Add its negative to both sides and use associativity, the inverse
law, and zero identity.
**Formalization:** Requires membership only for the three original inputs. -/
theorem realAdd_right_cancel {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V))
    (he : realAdd x z = realAdd y z) : x = y := by
  have h := congrArg (fun a => realAdd a (realNeg z)) he
  rw [realAdd_assoc, realAdd_assoc, realAdd_neg_cancel hz, realAdd_zero hx, realAdd_zero hy] at h
  exact h

/-- **Source:** Jech, Chapter 4, compatibility of real addition with order,
pp. 37–39. **Statement:** Inclusion of lower cuts is preserved by adding
a common cut on the right.
**Proof:** Reuse the two rational witnesses, enlarging the first membership.
**Formalization:** Proves non-strict order preservation directly from the construction. -/
theorem realAdd_mono_right {x y z : V} (hxy : x ⊆ˢ y) : realAdd x z ⊆ˢ realAdd y z := by
  intro q hq
  obtain ⟨r, rfl⟩ := mem_rationalSet.mp (mem_sep.mp hq).1
  obtain ⟨a, b, ha, hb, he⟩ := mem_realAdd.mp hq
  exact mem_realAdd.mpr ⟨a, b, hxy _ ha, hb, he⟩

/-- **Source:** Jech, Chapter 4, ordered-additive law for reals, pp. 37–39.
**Statement:** Adding a common real preserves a strict inequality.
**Proof:** Inclusion is preserved directly; equality of the resulting
cuts would contradict cancellation.
**Formalization:** Strict real order remains proper lower-cut inclusion. -/
theorem realAdd_lt_add_right {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) (hxy : RealLT x y) :
    RealLT (realAdd x z) (realAdd y z) :=
  ⟨realAdd_mono_right hxy.1, fun he => hxy.2 (realAdd_right_cancel hx hy hz he)⟩

/-- **Source:** Jech, Chapter 4, ordered-additive law for reals, pp. 37–39.
**Statement:** Adding a common real on the left preserves strict order.
**Proof:** Commute the sums and use right-addition preservation.
**Formalization:** Matches the translation law of the ordered-field package. -/
theorem realAdd_lt_add_left {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) (hxy : RealLT x y) :
    RealLT (realAdd z x) (realAdd z y) := by
  rw [realAdd_comm z x, realAdd_comm z y]
  exact realAdd_lt_add_right hx hy hz hxy


/-!
## Translation, signs, and the rational embedding

The formulas above give more than closure of the arithmetic operations.
They make the real cuts an ordered abelian group: translation preserves
and reflects comparison, and negation reverses it. These facts let us
reason about a difference without repeatedly returning to the defining
rational witnesses.

The rational embedding respects the group operations exactly. Thus a
rational expression has the same value whether we evaluate it among the
rationals first and then embed it, or embed its entries and calculate
with cuts. Internal function graphs record that addition and negation
are operations on the set of reals, not only formulas in the ambient
metatheory.

<details class="proof" markdown="1">
<summary>Cancellation, reversal, and preservation of rational arithmetic</summary>

Add the negative of a common summand to cancel it. The same translation
applied to an inclusion reflects non-strict comparison. If one cut is
contained in another, every rational excluded from the larger cut is
also excluded from the smaller one; the definition of negation then
reverses the inclusion. Double negation makes strict reversal follow.

The principal-cut formulas already prove preservation of rational sums
and negatives. Decode each internal rational into its unique rational
value to obtain the corresponding statements for the internal rational
carrier and its embedding graph.

</details>
-/

/-- **Source:** Jech, Chapter 4, ordered real arithmetic, pp. 37–39.
**Statement:** Principal rational reals compare exactly as their rational values.
**Proof:** Compose order preservation for rational codes and principal cuts.
**Formalization:** Supplies an exact order bridge into the constructed real carrier. -/
theorem realOfRat_lt_iff (p q : Rat) :
    RealLT (realOfRat p : V) (realOfRat q) ↔ p < q := by
  exact (rationalReal_lt_iff (rationalCode_mem p) (rationalCode_mem q)).trans
    (rationalCode_lt_iff p q)

/-- **Source:** Jech, Chapter 4, zero and one in the real field, pp. 37–39.
**Statement:** Real zero is strictly below real one.
**Proof:** Transfer the rational inequality through the principal embedding.
**Formalization:** In particular the constructed arithmetic is nontrivial. -/
theorem realZero_lt_one : RealLT (realZero : V) realOne :=
  (realOfRat_lt_iff 0 1).mpr (by decide)

/-- **Source:** Jech, Chapter 4, positive real cuts, pp. 37–39.
**Statement:** A real is positive exactly when rational zero belongs to its lower cut.
**Proof:** Specialize the principal-cut predecessor characterization.
**Formalization:** Converts the sign test into concrete rational membership. -/
theorem real_pos_iff {x : V} (hx : x ∈ˢ (realSet : V)) :
    RealLT realZero x ↔ rationalCode 0 ∈ˢ x :=
  rationalReal_lt_real_iff (rationalCode_mem 0) hx

/-- **Source:** Jech, Chapter 4, additive identity, pp. 37–39.
**Statement:** Zero is also a left identity for real addition.
**Proof:** Commute and use the right identity.
**Formalization:** A typed real-group law. -/
theorem realZero_add {x : V} (hx : x ∈ˢ (realSet : V)) : realAdd realZero x = x := by
  rw [realAdd_comm, realAdd_zero hx]

/-- **Source:** Jech, Chapter 4, additive inverses, pp. 37–39.
**Statement:** A negative real plus the original real is zero.
**Proof:** Commute the proved inverse equality.
**Formalization:** The left inverse law for the concrete cut negation. -/
theorem realNeg_add_cancel {x : V} (hx : x ∈ˢ (realSet : V)) :
    realAdd (realNeg x) x = realZero := by
  rw [realAdd_comm, realAdd_neg_cancel hx]

/-- **Source:** Jech, Chapter 4, real additive algebra, pp. 37–39.
**Statement:** In a sum of two sums the middle terms can be interchanged.
**Proof:** Reassociate and commute the two middle terms.
**Formalization:** An identity of the constructed binary operation on all inputs. -/
theorem realAdd_add_add (a b c d : V) :
    realAdd (realAdd a b) (realAdd c d) = realAdd (realAdd a c) (realAdd b d) := by
  rw [realAdd_assoc]
  rw [← realAdd_assoc b c d, realAdd_comm b c, realAdd_assoc c b d]
  rw [← realAdd_assoc]

/-- **Source:** Jech, Chapter 4, negation of a real sum, pp. 37–39.
**Statement:** Negation distributes across addition.
**Proof:** Both proposed negatives cancel the same sum, so cancellation makes them equal.
**Formalization:** The law is derived from the proved cut group laws. -/
theorem realNeg_add {x y : V} (hx : x ∈ˢ (realSet : V)) (hy : y ∈ˢ (realSet : V)) :
    realNeg (realAdd x y) = realAdd (realNeg x) (realNeg y) := by
  apply realAdd_right_cancel (realNeg_mem_realSet (realAdd_mem_realSet hx hy))
    (realAdd_mem_realSet (realNeg_mem_realSet hx) (realNeg_mem_realSet hy))
    (realAdd_mem_realSet hx hy)
  rw [realNeg_add_cancel (realAdd_mem_realSet hx hy), realAdd_add_add,
    realNeg_add_cancel hx, realNeg_add_cancel hy, realAdd_zero real_zero_one_mem.1]

/-- **Source:** Jech, Chapter 4, non-strict real translation, pp. 37–39.
**Statement:** Translation reflects as well as preserves inclusion of real cuts.
**Proof:** Add the negative common summand to the asserted inclusion and simplify.
**Formalization:** Inclusion is the non-strict order of the actual real sets. -/
theorem realAdd_subset_iff {x y z : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hz : z ∈ˢ (realSet : V)) :
    realAdd x z ⊆ˢ realAdd y z ↔ x ⊆ˢ y := by
  constructor
  · intro h
    have ht := realAdd_mono_right (z := realNeg z) h
    rw [realAdd_assoc, realAdd_assoc, realAdd_neg_cancel hz,
      realAdd_zero hx, realAdd_zero hy] at ht
    exact ht
  · exact realAdd_mono_right

/-- **Source:** Jech, Chapter 4, order reversal by negation, pp. 37–39.
**Statement:** Negation reverses inclusion of real lower cuts.
**Proof:** An excluded rational of the larger cut is excluded from the smaller cut.
**Formalization:** The membership proof works directly with the cut definitions. -/
theorem realNeg_mono {x y : V} (hxy : x ⊆ˢ y) : realNeg y ⊆ˢ realNeg x := by
  intro q hq
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp (mem_sep.mp hq).1
  obtain ⟨b, hb, hab⟩ := mem_realNeg.mp hq
  exact mem_realNeg.mpr ⟨b, fun h => hb (hxy _ h), hab⟩

/-- **Source:** Jech, Chapter 4, strict order reversal by negation, pp. 37–39.
**Statement:** Negation reverses a strict inequality between reals.
**Proof:** Inclusion reverses; equality would contradict double negation.
**Formalization:** No external real order is used. -/
theorem realNeg_lt {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ (realSet : V)) (hxy : RealLT x y) : RealLT (realNeg y) (realNeg x) := by
  refine ⟨realNeg_mono hxy.1, ?_⟩
  intro he
  have he' := congrArg (realNeg (V := V)) he
  rw [realNeg_neg hx, realNeg_neg hy] at he'
  exact hxy.2 he'.symm

/-- **Source:** Jech, Chapter 4, difference of real numbers, pp. 37–39.
**Definition:** Subtraction is addition of the negative.
**Rationale:** The proved group laws give its expected cancellation behavior.
**Formalization:** A derived operation on the same real-cut carrier. -/
noncomputable def realSub (x y : V) : V := realAdd x (realNeg y)

/-- **Source:** Jech, Chapter 4, internal real arithmetic, pp. 37–39.
**Statement:** The graph of real addition is a function from the real square to the reals.
**Proof:** Decode a pair in the product and apply closure of addition.
**Formalization:** Replacement constructs the actual internal operation graph. -/
theorem realAdd_graph :
    IsFunctionFrom
      (graph (prod (realSet : V) realSet) (fun p => realAdd (pairFirst p) (pairSecond p)))
      (prod realSet realSet) realSet := by
  apply graph_isFunctionFrom
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact realAdd_mem_realSet hx hy

/-- **Source:** Jech, Chapter 4, internal real arithmetic, pp. 37–39.
**Statement:** Real negation has an internal function graph on the real carrier.
**Proof:** Use closure of the constructed negation.
**Formalization:** The graph is a set formed over the real domain. -/
theorem realNeg_graph :
    IsFunctionFrom (graph (realSet : V) realNeg) realSet realSet :=
  graph_isFunctionFrom (fun _ hx => realNeg_mem_realSet hx)

/-- **Source:** Jech, Chapter 4, arithmetic-preserving rational embedding, pp. 37–39.
**Statement:** The internal rational-real embedding preserves addition and negation.
**Proof:** Decode the rational inputs and use the principal-cut arithmetic formulas.
**Formalization:** Expresses preservation for the exact internal source operations. -/
theorem rationalReal_add_neg {p q : V} (hp : p ∈ˢ (rationalSet : V))
    (hq : q ∈ˢ (rationalSet : V)) :
    realAdd (rationalReal p) (rationalReal q) = rationalReal (rationalAdd p q) ∧
      realNeg (rationalReal p) = rationalReal (rationalNeg p) := by
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp hp
  obtain ⟨b, rfl⟩ := mem_rationalSet.mp hq
  rw [rationalAdd_code, rationalNeg_code]
  exact ⟨realAdd_realOfRat a b, realNeg_realOfRat a⟩

/-!
## Archimedean bounds

A cut excludes some rational. All its members lie below that rational,
so an even larger rational gives a strict real upper bound. The rational
Archimedean theorem then gives a natural-number upper bound as well.
This explains why the completed ordered group has no infinitely large
positive element. Applying the same fact to a negative gives lower
bounds of the form $-n$.

<details class="proof" markdown="1">
<summary>Why a natural number exceeds each real</summary>

Choose an excluded rational $b$. Every rational member of the cut lies
strictly below $b$. Choose a natural number $n$ with $b<n$. The given cut
is contained in the principal cut of $n$, and that containment is proper:
$b$ belongs to the principal cut of $n$ but not to the original cut.

</details>
-/

/-- **Source:** Jech, Chapter 4, Archimedean property of the constructed real line,
pp. 37–39. **Definition:** Embed an internal natural as a real through the rational embedding.
**Rationale:** This is the exact natural copy used in Archimedean statements.
**Formalization:** Defined on V with its intended domain explicitly supplied in theorems. -/
noncomputable def realNat (n : V) : V := rationalReal (rationalNat n)

/-- **Source:** Jech, Chapter 4, natural numbers as reals, pp. 37–39.
**Statement:** A standard finite ordinal has the expected principal rational real.
**Proof:** Use the proved rational-natural code formula.
**Formalization:** An exact code bridge, not a replacement natural carrier. -/
theorem realNat_vnat (n : Nat) : realNat (vnat n : V) = realOfRat (n : Rat) := by
  unfold realNat realOfRat
  rw [rationalNat_vnat]

/-- **Source:** Jech, Chapter 4, Archimedean property of the real line, pp. 37–39.
**Statement:** Every constructed real is strictly below some embedded natural number.
**Proof:** Exclude a rational from the cut and choose a larger rational natural.
**Formalization:** The bound is a member of the canonical internal omega. -/
theorem real_archimedean {x : V} (hx : x ∈ˢ (realSet : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ RealLT x (realNat n) := by
  obtain ⟨b, hb⟩ := real_rat_excluded hx
  obtain ⟨n, hn, hbn⟩ := rational_archimedean (rationalCode_mem b (V := V))
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  rw [rationalNat_vnat, rationalCode_lt_iff] at hbn
  refine ⟨vnat N, vnat_mem_omega N, ?_⟩
  rw [realNat_vnat]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨a, rfl⟩ := mem_rationalSet.mp ((mem_realSet.mp hx).subset p hp)
    have hab := real_rat_lt_excluded hx hp hb
    exact mem_realOfRat.mpr (by grind)
  · intro he
    exact hb (he ▸ mem_realOfRat.mpr hbn)

end Jech.Chapter04
