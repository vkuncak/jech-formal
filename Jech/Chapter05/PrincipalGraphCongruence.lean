import Jech.Chapter05.PolynomialGraphQuotient
import Jech.Chapter07.BooleanRing

/-!
# Congruence modulo a principal ideal

For a fixed element $p$ of a commutative ring, relate $a$ to $b$ when
$a=b+pr$ for some ring element $r$. This is an equivalence relation and
a congruence for the ring operations. The relation itself is a subset
of the square of the given internal carrier.
-/

namespace Jech.Chapter05.PrincipalGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter07
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Definition:** The principal relation identifies two inputs if their difference is a multiple of the modulus.
**Rationale:** Congruence classes support arithmetic modulo the given element.
**Formalization:** The relation is separated from the square of the internal carrier. -/
noncomputable def relation (A plus times p : V) : V :=
  sep (prod A A) fun q => ∃ r, r ∈ˢ A ∧
    pairFirst q = value plus (kpair (pairSecond q) (value times (kpair p r)))

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Principal relation membership gives a multiplier witness in the carrier.
**Proof:** Read the coordinate conditions in the separated product.
**Formalization:** The sum and product are values of the given operation graphs. -/
theorem mem_relation {A plus times p a b : V} :
    kpair a b ∈ˢ relation A plus times p ↔
      (a ∈ˢ A ∧ b ∈ˢ A) ∧
        ∃ r, r ∈ˢ A ∧ a = value plus (kpair b (value times (kpair p r))) := by
  simp only [relation, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]

private noncomputable abbrev add (plus a b : V) : V := value plus (kpair a b)
private noncomputable abbrev mul (times a b : V) : V := value times (kpair a b)

section Law

variable {A z e plus times minus p : V}
variable (h : IsCommutativeRingOn A z e (add plus) (mul times) (value minus))
include h

private theorem add_interchange {a b c d : V}
    (ha : a ∈ˢ A) (hb : b ∈ˢ A) (hc : c ∈ˢ A) (hd : d ∈ˢ A) :
    add plus (add plus a b) (add plus c d) = add plus (add plus a c) (add plus b d) := by
  rw [h.add_assoc ha hb (h.add_closed hc hd), h.add_assoc ha hc (h.add_closed hb hd),
    ← h.add_assoc hb hc hd, ← h.add_assoc hc hb hd, h.add_comm hb hc]

private theorem neg_eq_of_add_eq_zero {a b : V} (ha : a ∈ˢ A) (hb : b ∈ˢ A)
    (he : add plus a b = z) : value minus a = b := by
  have hna := h.neg_closed ha
  have hneg := h.add_neg ha
  have he' := congrArg (add plus (value minus a)) he
  rw [← h.add_assoc hna ha hb, h.add_comm hna ha, hneg,
    h.zero_add hb, h.add_zero hna] at he'
  exact he'.symm

private theorem mul_neg {a b : V} (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    mul times a (value minus b) = value minus (mul times a b) := by
  symm
  apply neg_eq_of_add_eq_zero h (h.mul_closed ha hb) (h.mul_closed ha (h.neg_closed hb))
  rw [← h.mul_add ha hb (h.neg_closed hb), h.add_neg hb, h.mul_zero ha]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Congruence modulo a fixed ring element is an equivalence relation.
**Proof:** The multipliers for reflexivity, symmetry, and transitivity are zero, the negative, and the sum.
**Formalization:** Equivalence is over exactly the given internal ring carrier. -/
theorem isEquivalenceOn (hp : p ∈ˢ A) : IsEquivalenceOn (relation A plus times p) A := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro a ha
    exact mem_relation.mpr ⟨⟨ha, ha⟩, z, h.zero_mem,
      by
        change a = add plus a (mul times p z)
        rw [h.mul_zero hp, h.add_zero ha]⟩
  · intro a b ha hb hab
    obtain ⟨_, r, hr, he⟩ := mem_relation.mp hab
    refine mem_relation.mpr ⟨⟨hb, ha⟩, value minus r, h.neg_closed hr, ?_⟩
    change b = add plus a (mul times p (value minus r))
    rw [mul_neg h hp hr, he, h.add_assoc hb (h.mul_closed hp hr) (h.neg_closed (h.mul_closed hp hr)),
      h.add_neg (h.mul_closed hp hr), h.add_zero hb]
  · intro a b c ha _ hc hab hbc
    obtain ⟨_, r, hr, hr'⟩ := mem_relation.mp hab
    obtain ⟨_, s, hs, hs'⟩ := mem_relation.mp hbc
    refine mem_relation.mpr ⟨⟨ha, hc⟩, add plus s r, h.add_closed hs hr, ?_⟩
    change a = add plus c (mul times p (add plus s r))
    change a = add plus b (mul times p r) at hr'
    change b = add plus c (mul times p s) at hs'
    rw [hr', hs', h.add_assoc hc (h.mul_closed hp hs) (h.mul_closed hp hr),
      h.mul_add hp hs hr]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Adding congruent pairs gives congruent sums.
**Proof:** The sum differs by the modulus times the sum of the two multipliers.
**Formalization:** The output pair belongs to the internal principal relation. -/
theorem add_compatible (hp : p ∈ˢ A) :
    ∀ a b c d, a ∈ˢ A → b ∈ˢ A → c ∈ˢ A → d ∈ˢ A →
      kpair a c ∈ˢ relation A plus times p → kpair b d ∈ˢ relation A plus times p →
      kpair (add plus a b) (add plus c d) ∈ˢ relation A plus times p := by
  intro a b c d ha hb hc hd hac hbd
  obtain ⟨_, r, hr, he⟩ := mem_relation.mp hac
  obtain ⟨_, s, hs, hf⟩ := mem_relation.mp hbd
  refine mem_relation.mpr ⟨⟨h.add_closed ha hb, h.add_closed hc hd⟩, add plus r s,
    h.add_closed hr hs, ?_⟩
  change add plus a b = add plus (add plus c d) (mul times p (add plus r s))
  rw [he, hf, add_interchange h hc (h.mul_closed hp hr) hd (h.mul_closed hp hs),
    h.mul_add hp hr hs]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Multiplying congruent pairs gives congruent products.
**Proof:** If $a=c+pr$ and $b=d+ps$, their products differ by $p(rb+cs)$.
**Formalization:** Every input, product and multiplier is in the internal ring carrier. -/
theorem mul_compatible (hp : p ∈ˢ A) :
    ∀ a b c d, a ∈ˢ A → b ∈ˢ A → c ∈ˢ A → d ∈ˢ A →
      kpair a c ∈ˢ relation A plus times p → kpair b d ∈ˢ relation A plus times p →
      kpair (mul times a b) (mul times c d) ∈ˢ relation A plus times p := by
  intro a b c d ha hb hc hd hac hbd
  obtain ⟨_, r, hr, he⟩ := mem_relation.mp hac
  obtain ⟨_, s, hs, hf⟩ := mem_relation.mp hbd
  refine mem_relation.mpr ⟨⟨h.mul_closed ha hb, h.mul_closed hc hd⟩,
    add plus (mul times c s) (mul times r b),
    h.add_closed (h.mul_closed hc hs) (h.mul_closed hr hb), ?_⟩
  change mul times a b =
    add plus (mul times c d) (mul times p (add plus (mul times c s) (mul times r b)))
  have hcd : mul times c b = add plus (mul times c d) (mul times c (mul times p s)) := by
    change b = add plus d (mul times p s) at hf
    rw [hf, h.mul_add hc hd (h.mul_closed hp hs)]
  change a = add plus c (mul times p r) at he
  rw [he, h.add_mul hc (h.mul_closed hp hr) hb, hcd]
  rw [← h.mul_assoc hc hp hs, h.mul_comm hc hp, h.mul_assoc hp hc hs,
    h.mul_assoc hp hr hb,
    h.add_assoc (h.mul_closed hc hd) (h.mul_closed hp (h.mul_closed hc hs))
      (h.mul_closed hp (h.mul_closed hr hb)),
    h.mul_add hp (h.mul_closed hc hs) (h.mul_closed hr hb)]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Negating congruent points gives congruent points.
**Proof:** Negating both representatives negates the multiplier.
**Formalization:** The witness uses the original internal negation graph. -/
theorem neg_compatible (hp : p ∈ˢ A) :
    ∀ a b, a ∈ˢ A → b ∈ˢ A → kpair a b ∈ˢ relation A plus times p →
      kpair (value minus a) (value minus b) ∈ˢ relation A plus times p := by
  intro a b ha hb hab
  obtain ⟨_, r, hr, he⟩ := mem_relation.mp hab
  refine mem_relation.mpr ⟨⟨h.neg_closed ha, h.neg_closed hb⟩,
    value minus r, h.neg_closed hr, ?_⟩
  apply neg_eq_of_add_eq_zero h ha (h.add_closed (h.neg_closed hb) (h.mul_closed hp (h.neg_closed hr)))
  rw [he, mul_neg h hp hr,
    add_interchange h hb (h.mul_closed hp hr) (h.neg_closed hb) (h.neg_closed (h.mul_closed hp hr)),
    h.add_neg hb, h.add_neg (h.mul_closed hp hr), h.add_zero h.zero_mem]

end Law

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** An operation-preserving graph that sends the modulus to zero is constant on the principal classes.
**Proof:** In the target, adding a multiple of zero leaves the other summand unchanged.
**Formalization:** The function and its equation are stated on the original internal graph. -/
theorem lift_compatible {A plus times p B z e plusB timesB minusB f : V}
    (hB : IsCommutativeRingOn B z e (add plusB) (mul timesB) (value minusB))
    (hf : IsFunctionFrom f A B)
    (hp : p ∈ˢ A) (hzero : value f p = z)
    (hadd : ∀ a b, a ∈ˢ A → b ∈ˢ A →
      value f (add plus a b) = add plusB (value f a) (value f b))
    (hmul : ∀ a b, a ∈ˢ A → b ∈ˢ A →
      value f (mul times a b) = mul timesB (value f a) (value f b))
    (htimes : IsFunctionFrom times (prod A A) A) :
    ∀ a b, a ∈ˢ A → b ∈ˢ A → kpair a b ∈ˢ relation A plus times p →
      value f a = value f b := by
  intro a b _ hb hab
  obtain ⟨_, r, hr, he⟩ := mem_relation.mp hab
  rw [he, hadd b _ hb (function_value_mem htimes (kpair_mem_prod.mpr ⟨hp, hr⟩)),
    hmul p r hp hr, hzero, hB.zero_mul (function_value_mem hf hr),
    hB.add_zero (function_value_mem hf hb)]

end Jech.Chapter05.PrincipalGraph
