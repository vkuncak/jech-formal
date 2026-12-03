import Jech.Chapter07.BooleanInfinitaryLaws
import Jech.Chapter07.BooleanPrincipalFilters

/-!
# A Boolean algebra below one positive element

For $a>0$ in a Boolean algebra $B$, the **relative algebra**
$B\mathbin{\upharpoonright}a$ consists of the elements below
$a$. Its zero is still zero, and its unit is now $a$. Join and
meet are inherited. The complement of $x\le a$ is the part
of $a$ outside $x$, namely $a-x=a\cdot(-x)$.

This construction retains exactly the inherited order. It lets
us study a part of an algebra as a whole algebra in its own
right. Positivity of $a$ is necessary because our Boolean
algebras have distinct zero and unit.

<details class="proof" markdown="1">
<summary>Proof of the relative algebra and its order</summary>

Zero and $a$ lie below $a$. The join of two elements below
$a$ is below $a$, their meet is below either of them, and the
relative complement is below $a$. The finite lattice identities
are inherited unchanged. For $x\le a$, distributivity gives
$x+(a\cdot(-x))=(x+a)\cdot(x+(-x))=a$, while their meet
is zero. Thus all Boolean axioms hold.

In either algebra the comparison $x\le y$ is equivalent to
$x\cdot y=x$. Since meet is unchanged, the two orders agree
on the relative carrier.

</details>

## Bounds and projection to a relative algebra

If $B$ is complete, so is the relative algebra. A family's
ambient sum lies below $a$, because $a$ bounds the family.
Its relative product is $a$ met with the ambient product.
This last restriction is needed for the empty family: its
ambient product is one but its relative product is $a$.
The same reasoning preserves countable and cardinal-bounded
completeness.

The graph $x\mapsto a\cdot x$ is an onto Boolean
homomorphism from $B$ to its relative algebra. It fixes each
relative member. Its kernel consists exactly of the elements
below $-a$. This identifies the quotient that appears in
Exercise 7.23; the graph-level quotient identification is
proved separately.

<details class="proof" markdown="1">
<summary>Proof of completeness and the projection laws</summary>

For a relative family, ambient leastness puts its sum below
$a$; its universal property therefore restricts to the relative
carrier. If $p$ is its ambient product, $a\cdot p$ is a
relative lower bound. Any relative lower bound lies below both
$a$ and $p$, hence below their meet.

Finite distributivity proves preservation of joins under the
projection, and associativity, commutativity and idempotence
prove preservation of meets. Relative complementation follows
from $a\cdot-(a\cdot x)=a\cdot(-x)$. The two endpoints
are preserved, and $a\cdot x=x$ when $x\le a$ proves onto.
Finally, $a\cdot x=0$ is equivalent to $x\le-a$.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p.79.
**Definition:** The actual carrier of elements below a in B.
**Rationale:** Makes the part below a into an algebra with unit a.
**Formalization:** Separation bounds the relative carrier by B. -/
noncomputable def relativeBooleanAlgebra
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) : V :=
  sep B (fun x => BooleanLE zero meet neg x a)

/-- **Source:** Jech, Chapter 7, the relative carrier, p.79.
**Statement:** Relative membership is ambient membership together with the upper comparison.
**Proof:** Unpack Separation.
**Formalization:** Exposes the exact inherited carrier condition. -/
theorem mem_relativeBooleanAlgebra {a x : V} :
    x ∈ˢ relativeBooleanAlgebra hB a ↔ x ∈ˢ B ∧ BooleanLE zero meet neg x a := mem_sep

/-- **Source:** Jech, Chapter 7, relative algebra operation laws, p.79.
**Statement:** For a positive a, the relative carrier with inherited join and meet
and complement a minus x is a Boolean algebra.
**Proof:** Inherit the lattice identities, check carrier closure, and calculate the two relative complement equations.
**Formalization:** Every Boolean axiom of the actual constructed algebra is proved. -/
theorem relativeBooleanAlgebra_isBoolean {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsBooleanAlgebraOn (relativeBooleanAlgebra hB a) zero a join meet (fun x => meet a (neg x)) := by
  have hc : ∀ x, x ∈ˢ relativeBooleanAlgebra hB a → x ∈ˢ B :=
    fun _ hx => (mem_relativeBooleanAlgebra.mp hx).1
  refine ⟨mem_relativeBooleanAlgebra.mpr ⟨hB.zero_mem, hB.zero_le ha⟩,
    mem_relativeBooleanAlgebra.mpr ⟨ha, hB.le_refl ha⟩, Ne.symm hne,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact mem_relativeBooleanAlgebra.mpr ⟨hB.join_closed (hc x hx) (hc y hy),
      hB.join_le (hc x hx) (hc y hy) ha
        (mem_relativeBooleanAlgebra.mp hx).2 (mem_relativeBooleanAlgebra.mp hy).2⟩
  · intro x y hx hy
    exact mem_relativeBooleanAlgebra.mpr ⟨hB.meet_closed (hc x hx) (hc y hy),
      hB.le_trans (hB.meet_closed (hc x hx) (hc y hy)) (hc x hx) ha
        (hB.meet_le_left (hc x hx) (hc y hy)) (mem_relativeBooleanAlgebra.mp hx).2⟩
  · intro x hx
    exact mem_relativeBooleanAlgebra.mpr ⟨hB.meet_closed ha (hB.neg_closed (hc x hx)),
      hB.meet_le_left ha (hB.neg_closed (hc x hx))⟩
  · intro x y hx hy
    exact hB.join_comm (hc x hx) (hc y hy)
  · intro x y hx hy
    exact hB.meet_comm (hc x hx) (hc y hy)
  · intro x y z hx hy hz
    exact hB.join_assoc (hc x hx) (hc y hy) (hc z hz)
  · intro x y z hx hy hz
    exact hB.meet_assoc (hc x hx) (hc y hy) (hc z hz)
  · intro x y z hx hy hz
    exact hB.meet_join_distrib (hc x hx) (hc y hy) (hc z hz)
  · intro x y z hx hy hz
    exact hB.join_meet_distrib (hc x hx) (hc y hy) (hc z hz)
  · intro x y hx hy
    exact hB.meet_join_absorb (hc x hx) (hc y hy)
  · intro x y hx hy
    exact hB.join_meet_absorb (hc x hx) (hc y hy)
  · intro x hx
    rw [hB.join_meet_distrib (hc x hx) ha (hB.neg_closed (hc x hx)),
      (hB.le_iff_join_eq (hc x hx) ha).mp (mem_relativeBooleanAlgebra.mp hx).2,
      hB.join_neg (hc x hx), hB.meet_one ha]
  · intro x hx
    rw [← hB.meet_assoc (hc x hx) ha (hB.neg_closed (hc x hx)),
      (hB.le_iff_meet_eq (hc x hx) ha).mp (mem_relativeBooleanAlgebra.mp hx).2,
      hB.meet_neg (hc x hx)]

/-- **Source:** Jech, Chapter 7, relative algebra inherits the order, p.79.
**Statement:** Relative and ambient Boolean comparisons agree on the relative carrier.
**Proof:** In both algebras comparison means that the meet equals the first operand.
**Formalization:** Proves agreement despite the change of complement and unit. -/
theorem relativeBooleanAlgebra_le_iff {a x y : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hx : x ∈ˢ relativeBooleanAlgebra hB a) (hy : y ∈ˢ relativeBooleanAlgebra hB a) :
    BooleanLE zero meet (fun z => meet a (neg z)) x y ↔ BooleanLE zero meet neg x y := by
  rw [(relativeBooleanAlgebra_isBoolean (hB := hB) ha hne).le_iff_meet_eq hx hy,
    hB.le_iff_meet_eq (mem_relativeBooleanAlgebra.mp hx).1 (mem_relativeBooleanAlgebra.mp hy).1]

/-- **Source:** Jech, Chapter 7, sums in a relative algebra, pp.79,84–86.
**Statement:** The ambient supremum of a relative family is its relative supremum.
**Proof:** The element a bounds the family, so ambient leastness puts the supremum in the relative carrier; restrict its universal property.
**Formalization:** Includes the empty sum and does not assume unused completeness. -/
theorem relativeBooleanAlgebra_supremum {a F s : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hF : F ⊆ˢ relativeBooleanAlgebra hB a) (hs : IsBooleanSupremum hB F s) :
    IsBooleanSupremum (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) F s := by
  have hsA : s ∈ˢ relativeBooleanAlgebra hB a := mem_relativeBooleanAlgebra.mpr
    ⟨hs.2.1, hs.2.2.2 a ha (fun x hx => (mem_relativeBooleanAlgebra.mp (hF x hx)).2)⟩
  refine ⟨hF, hsA, ?_, ?_⟩
  · intro x hx
    exact (relativeBooleanAlgebra_le_iff ha hne (hF x hx) hsA).mpr (hs.2.2.1 x hx)
  · intro b hb hu
    apply (relativeBooleanAlgebra_le_iff ha hne hsA hb).mpr
    exact hs.2.2.2 b (mem_relativeBooleanAlgebra.mp hb).1
      (fun x hx => (relativeBooleanAlgebra_le_iff ha hne (hF x hx) hb).mp (hu x hx))

/-- **Source:** Jech, Chapter 7, products in a relative algebra, pp.79,84–86.
**Statement:** Meet a with the ambient infimum to obtain the relative infimum.
**Proof:** A relative lower bound lies below both a and the ambient greatest lower bound.
**Formalization:** Correctly gives relative unit a for an empty-family product. -/
theorem relativeBooleanAlgebra_infimum {a F p : V} (ha : a ∈ˢ B) (hne : a ≠ zero)
    (hF : F ⊆ˢ relativeBooleanAlgebra hB a) (hp : IsBooleanInfimum hB F p) :
    IsBooleanInfimum (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) F (meet a p) := by
  have hap : meet a p ∈ˢ relativeBooleanAlgebra hB a :=
    mem_relativeBooleanAlgebra.mpr ⟨hB.meet_closed ha hp.2.1, hB.meet_le_left ha hp.2.1⟩
  refine ⟨hF, hap, ?_, ?_⟩
  · intro x hx
    apply (relativeBooleanAlgebra_le_iff ha hne hap (hF x hx)).mpr
    exact hB.le_trans (hB.meet_closed ha hp.2.1) hp.2.1 (hp.1 x hx)
      (hB.meet_le_right ha hp.2.1) (hp.2.2.1 x hx)
  · intro b hb hl
    apply (relativeBooleanAlgebra_le_iff ha hne hb hap).mpr
    have hbB := (mem_relativeBooleanAlgebra.mp hb).1
    exact hB.le_meet hbB ha hp.2.1 (mem_relativeBooleanAlgebra.mp hb).2
      (hp.2.2.2 b hbB (fun x hx =>
        (relativeBooleanAlgebra_le_iff ha hne hb (hF x hx)).mp (hl x hx)))

/-- **Source:** Jech, Chapter 7, complete relative algebras used in saturation and distributivity, pp.84–86.
**Statement:** Every positive relative algebra of a complete Boolean algebra is complete.
**Proof:** Transfer ambient suprema and restrict ambient infima by meet with the new unit.
**Formalization:** The bounds are proved on the actual relative carrier. -/
theorem relativeBooleanAlgebra_complete (hc : IsCompleteBooleanAlgebra hB)
    {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsCompleteBooleanAlgebra (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) := by
  intro F hF
  have hFB : F ⊆ˢ B := fun x hx => (mem_relativeBooleanAlgebra.mp (hF x hx)).1
  obtain ⟨⟨s, hs⟩, ⟨p, hp⟩⟩ := hc F hFB
  exact ⟨⟨s, relativeBooleanAlgebra_supremum ha hne hF hs⟩,
    ⟨meet a p, relativeBooleanAlgebra_infimum ha hne hF hp⟩⟩

/-- **Source:** Jech, Chapter 7, countable relative completeness in Exercise 7.28, p.88.
**Statement:** A positive relative algebra inherits countable completeness.
**Proof:** Apply the same bound-transfer formulas to each at most countable family.
**Formalization:** Countability is the actual internal cardinal condition from Chapter 3. -/
theorem relativeBooleanAlgebra_countablyComplete (hc : IsCountablyCompleteBooleanAlgebra hB)
    {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsCountablyCompleteBooleanAlgebra (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) := by
  intro F hF hcount
  have hFB : F ⊆ˢ B := fun x hx => (mem_relativeBooleanAlgebra.mp (hF x hx)).1
  obtain ⟨⟨s, hs⟩, ⟨p, hp⟩⟩ := hc F hFB hcount
  exact ⟨⟨s, relativeBooleanAlgebra_supremum ha hne hF hs⟩,
    ⟨meet a p, relativeBooleanAlgebra_infimum ha hne hF hp⟩⟩

/-- **Source:** Jech, Chapter 7, cardinal-bounded relative completeness, pp.82,84.
**Statement:** A positive relative algebra inherits kappa-completeness.
**Proof:** The same internal family retains its cardinal bound when viewed in the ambient carrier.
**Formalization:** Adds no new Choice or regularity assumption. -/
theorem relativeBooleanAlgebra_kappaComplete {k : V} (hc : IsKappaCompleteBooleanAlgebra hB k)
    {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsKappaCompleteBooleanAlgebra (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) k := by
  intro F hF hsmall
  have hFB : F ⊆ˢ B := fun x hx => (mem_relativeBooleanAlgebra.mp (hF x hx)).1
  obtain ⟨⟨s, hs⟩, ⟨p, hp⟩⟩ := hc F hFB hsmall
  exact ⟨⟨s, relativeBooleanAlgebra_supremum ha hne hF hs⟩,
    ⟨meet a p, relativeBooleanAlgebra_infimum ha hne hF hp⟩⟩

/-- **Source:** Jech, Chapter 7, projection to a relative algebra, Exercise 7.23, p.87.
**Definition:** The actual graph of meeting every ambient member with a.
**Rationale:** Keeps exactly the part of each element inside the new unit.
**Formalization:** Its domain is the original internal carrier B. -/
noncomputable def relativeBooleanProjection
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) : V := graph B (meet a)

/-- **Source:** Jech, Chapter 7, values of relative projection, Exercise 7.23, p.87.
**Statement:** Projection evaluates to the meet with a on the original carrier.
**Proof:** Evaluate the actual graph at a domain member.
**Formalization:** Retains the required domain membership premise. -/
theorem relativeBooleanProjection_value {a x : V} (hx : x ∈ˢ B) :
    value (relativeBooleanProjection hB a) x = meet a x := value_graph_on _ _ hx

/-- **Source:** Jech, Chapter 7, the relative projection preserves meets, p.79 and Exercise 7.23, p.87.
**Statement:** Meeting with a commutes with a binary meet.
**Proof:** Rearrange by associativity and commutativity, then remove the repeated factor a.
**Formalization:** Derived solely from the original finite Boolean laws. -/
theorem IsBooleanAlgebraOn.meet_projection
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {a x y : V} (ha : a ∈ˢ B) (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    meet a (meet x y) = meet (meet a x) (meet a y) := by
  calc
    meet a (meet x y) = meet (meet a a) (meet x y) := by rw [hB.meet_self ha]
    _ = meet a (meet a (meet x y)) := hB.meet_assoc ha ha (hB.meet_closed hx hy)
    _ = meet a (meet (meet a x) y) := by rw [hB.meet_assoc ha hx hy]
    _ = meet a (meet (meet x a) y) := by rw [hB.meet_comm ha hx]
    _ = meet a (meet x (meet a y)) := by rw [hB.meet_assoc hx ha hy]
    _ = meet (meet a x) (meet a y) := (hB.meet_assoc ha hx (hB.meet_closed ha hy)).symm

/-- **Source:** Jech, Chapter 7, relative projection as an onto homomorphism, Exercise 7.23, p.87.
**Statement:** The projection graph is a Boolean homomorphism onto the relative carrier.
**Proof:** Distribute finite meets, verify relative complement preservation, and use that each relative member is fixed.
**Formalization:** Proves both the operation laws and actual internal graph surjectivity. -/
theorem relativeBooleanProjection_homomorphism {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsBooleanHomomorphism hB (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) (relativeBooleanProjection hB a) ∧
      IsFunctionOnto (relativeBooleanProjection hB a) B (relativeBooleanAlgebra hB a) := by
  have hf : IsFunctionOnto (relativeBooleanProjection hB a) B (relativeBooleanAlgebra hB a) := by
    apply graph_isFunctionOnto
    · intro x hx
      exact mem_relativeBooleanAlgebra.mpr ⟨hB.meet_closed ha hx, hB.meet_le_left ha hx⟩
    · intro x hx
      have hh := mem_relativeBooleanAlgebra.mp hx
      refine ⟨x, hh.1, ?_⟩
      rw [hB.meet_comm ha hh.1]
      exact (hB.le_iff_meet_eq hh.1 ha).mp hh.2
  refine ⟨⟨hf.1, ?_, ?_, ?_, ?_, ?_⟩, hf⟩
  · rw [relativeBooleanProjection_value hB.zero_mem, hB.meet_zero ha]
  · rw [relativeBooleanProjection_value hB.one_mem, hB.meet_one ha]
  · intro x y hx hy
    rw [relativeBooleanProjection_value (hB.join_closed hx hy),
      relativeBooleanProjection_value hx, relativeBooleanProjection_value hy,
      hB.meet_join_distrib ha hx hy]
  · intro x y hx hy
    rw [relativeBooleanProjection_value (hB.meet_closed hx hy),
      relativeBooleanProjection_value hx, relativeBooleanProjection_value hy,
      hB.meet_projection ha hx hy]
  · intro x hx
    rw [relativeBooleanProjection_value (hB.neg_closed hx), relativeBooleanProjection_value hx,
      hB.neg_meet ha hx, hB.meet_join_distrib ha (hB.neg_closed ha) (hB.neg_closed hx),
      hB.meet_neg ha, hB.zero_join (hB.meet_closed ha (hB.neg_closed hx))]

/-- **Source:** Jech, Chapter 7, the kernel in Exercise 7.23, p.87.
**Statement:** The relative projection kernel is the principal ideal below the complement of a.
**Proof:** A projected value is zero exactly when its original member is disjoint from a,
equivalently below its complement.
**Formalization:** Gives equality of actual internal ideal carriers without any representative choices. -/
theorem relativeBooleanProjection_kernel {a : V} (ha : a ∈ˢ B) :
    booleanKernel B zero (relativeBooleanProjection hB a) =
      booleanPrincipalIdeal B zero meet neg (neg a) := by
  apply ext
  intro x
  constructor
  · intro hx
    have hh := mem_sep.mp hx
    apply mem_sep.mpr
    refine ⟨hh.1, ?_⟩
    apply (hB.disjoint_iff_le_neg hh.1 ha).mp
    rw [hB.meet_comm hh.1 ha]
    simpa only [relativeBooleanProjection_value hh.1] using hh.2
  · intro hx
    have hh := mem_sep.mp hx
    apply mem_sep.mpr
    refine ⟨hh.1, ?_⟩
    rw [relativeBooleanProjection_value hh.1, hB.meet_comm ha hh.1]
    exact (hB.disjoint_iff_le_neg hh.1 ha).mpr hh.2

end Jech.Chapter07
