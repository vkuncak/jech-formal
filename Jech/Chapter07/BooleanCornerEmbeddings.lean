import Jech.Chapter07.RelativeBooleanAlgebras

/-!
# Isomorphisms onto relative parts

Exercise 7.28 compares two algebras each isomorphic to a
relative part of the other. A map into a relative algebra
preserves its new unit, so its value at the old unit can be
smaller than the unit of the ambient target.

For the Cantor–Bernstein construction it is convenient to
view such a map in the ambient order. We will call it a
**corner embedding**: it preserves and reflects the Boolean
order, and its image is exactly the part below the image of
the source unit. This is a proved reformulation of an
isomorphism onto a relative algebra. It retains the full
onto condition; a bare order embedding would not suffice.

A corner embedding preserves zero, joins and meets. Its
complement formula records the change of unit:

$$f(-x)=f(1)\cdot(-f(x)).$$

It also preserves every existing supremum as an ambient
supremum. A target upper bound outside the relative part can
be met with the relative unit; this does not lose any of the
family being bounded. The relative least-bound property
therefore remains a least-bound property in the whole target.

<details class="proof" markdown="1">
<summary>Proof of the relative-part reformulation and bound preservation</summary>

Order reflection gives injectivity. The image of one is
positive: otherwise every image would lie below zero,
forcing the images, and then the source elements zero and
one, to coincide. Each source image lies below the image
of one, and the onto-below clause supplies every member of
that relative carrier. Thus the actual graph is a bijection
onto a nontrivial relative algebra. The established
bijective-order criterion proves all its Boolean laws.

For a relative supremum $s$ and an ambient upper bound
$t$, meet $t$ with the relative unit $b$. Every member of
the family lies below this meet. Relative leastness gives
$s\le b\cdot t\le t$. Transporting a source supremum
through the relative isomorphism and then using this fact
proves ambient supremum preservation.

The composite of two corner embeddings is again a corner
embedding. If $z\le g(f(1))$, first pull $z$ back through
$g$, which is possible because $g(f(1))\le g(1)$.
Order reflection puts that preimage below $f(1)$, so it
can then be pulled back through $f$. Both preimages are
individual witnesses from the supplied graphs, requiring
no Choice.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 D d0 d1 : V}
variable {bj bm cj cm dj dm : V → V → V} {bn cn dn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}
variable {hD : IsBooleanAlgebraOn D d0 d1 dj dm dn}

/-- **Source:** Jech, Chapter 7, relative isomorphisms in Exercise 7.28, p.88.
**Definition:** An internal order embedding whose image is exactly the part below the image of the source unit.
**Rationale:** Expresses an isomorphism onto a relative algebra while retaining the ambient target order.
**Formalization:** The function graph, order reflection and actual onto-below witnesses are all explicit. -/
structure IsBooleanCornerEmbedding
    (_hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (_hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop where
  function : IsFunctionFrom f B C
  order_iff : ∀ {x y}, x ∈ˢ B → y ∈ˢ B →
    (BooleanLE b0 bm bn x y ↔ BooleanLE c0 cm cn (value f x) (value f y))
  onto_below : ∀ y, y ∈ˢ C → BooleanLE c0 cm cn y (value f b1) →
    ∃ x, x ∈ˢ B ∧ value f x = y

/-- **Source:** Jech, Chapter 7, graph injectivity in Exercise 7.28, p.88.
**Statement:** A corner embedding is injective as an internal graph.
**Proof:** Equal image values give both comparisons by order reflection, hence source equality.
**Formalization:** Extracts each pair's source membership from the exact graph domain. -/
theorem IsBooleanCornerEmbedding.injective {f : V} (hf : IsBooleanCornerEmbedding hB hC f) :
    IsInjective f := by
  intro x y z hx hy
  have hxB : x ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨z, hx⟩
  have hyB : y ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨z, hy⟩
  have he := (value_eq_of_pair hf.function.1 hx).trans (value_eq_of_pair hf.function.1 hy).symm
  apply hB.le_antisymm hxB hyB
  · apply (hf.order_iff hxB hyB).mpr
    rw [he]
    exact hC.le_refl (function_value_mem hf.function hyB)
  · apply (hf.order_iff hyB hxB).mpr
    rw [he]
    exact hC.le_refl (function_value_mem hf.function hyB)

/-- **Source:** Jech, Chapter 7, the nontrivial relative unit in Exercise 7.28, p.88.
**Statement:** The image of one under a corner embedding is nonzero.
**Proof:** If that image were zero, target leastness and source order reflection would put one below zero.
**Formalization:** Derives positivity instead of presupposing a relative-algebra structure. -/
theorem IsBooleanCornerEmbedding.top_ne_zero {f : V} (hf : IsBooleanCornerEmbedding hB hC f) :
    value f b1 ≠ c0 := by
  intro he
  have hz := hC.zero_le (function_value_mem hf.function hB.zero_mem)
  have ho : BooleanLE b0 bm bn b1 b0 := (hf.order_iff hB.one_mem hB.zero_mem).mpr (he.symm ▸ hz)
  exact hB.zero_ne_one ((hB.one_le_iff hB.zero_mem).mp ho)

/-- **Source:** Jech, Chapter 7, range bound in Exercise 7.28, p.88.
**Statement:** Every corner-map value belongs to the relative carrier below its unit image.
**Proof:** Preserve the source comparison with one.
**Formalization:** Returns membership in the actual separated relative carrier. -/
theorem IsBooleanCornerEmbedding.value_mem_relative {f x : V}
    (hf : IsBooleanCornerEmbedding hB hC f) (hx : x ∈ˢ B) :
    value f x ∈ˢ relativeBooleanAlgebra hC (value f b1) :=
  mem_relativeBooleanAlgebra.mpr ⟨function_value_mem hf.function hx,
    (hf.order_iff hx hB.one_mem).mp (hB.le_one hx)⟩

/-- **Source:** Jech, Chapter 7, exact range in Exercise 7.28, p.88.
**Statement:** A corner embedding is an actual bijection onto the relative carrier below its unit image.
**Proof:** Use its carrier bounds, graph injectivity and the onto-below witnesses.
**Formalization:** Proves exact range equality of the supplied internal graph. -/
theorem IsBooleanCornerEmbedding.bijective {f : V} (hf : IsBooleanCornerEmbedding hB hC f) :
    IsBijectionFrom f B (relativeBooleanAlgebra hC (value f b1)) := by
  have hsub : ran f ⊆ˢ relativeBooleanAlgebra hC (value f b1) := by
    intro y hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    have hx : x ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨y, hxy⟩
    exact value_eq_of_pair hf.function.1 hxy ▸ hf.value_mem_relative hx
  refine ⟨⟨hf.function.1, hf.function.2.1, hsub⟩, hf.injective, Subset.antisymm hsub ?_⟩
  intro y hy
  have hh := mem_relativeBooleanAlgebra.mp hy
  obtain ⟨x, hx, he⟩ := hf.onto_below y hh.1 hh.2
  exact he ▸ value_mem_ran hf.function.1 (hf.function.2.1.symm ▸ hx)

/-- **Source:** Jech, Chapter 7, exact relative-isomorphism interpretation, Exercise 7.28, p.88.
**Statement:** Every corner embedding is a Boolean isomorphism onto its actual relative range algebra.
**Proof:** Its graph is a bijection and ambient comparison agrees with relative comparison, so the proved order-bijection criterion applies.
**Formalization:** All relative Boolean operations are the established operations on the separated carrier. -/
theorem IsBooleanCornerEmbedding.relative_isomorphism {f : V}
    (hf : IsBooleanCornerEmbedding hB hC f) :
    IsBooleanIsomorphism hB
      (relativeBooleanAlgebra_isBoolean (hB := hC)
        (function_value_mem hf.function hB.one_mem) hf.top_ne_zero) f := by
  apply boolean_order_bijection_isomorphism hf.bijective
  intro x hx y hy
  exact (hf.order_iff hx hy).trans
    (relativeBooleanAlgebra_le_iff (function_value_mem hf.function hB.one_mem) hf.top_ne_zero
      (hf.value_mem_relative hx) (hf.value_mem_relative hy)).symm

/-- **Source:** Jech, Chapter 7, zero under relative maps, Exercise 7.28, p.88.
**Statement:** A corner embedding preserves zero.
**Proof:** Apply zero preservation of its proved relative isomorphism.
**Formalization:** Relative and ambient zero are the same actual element. -/
theorem IsBooleanCornerEmbedding.map_zero {f : V} (hf : IsBooleanCornerEmbedding hB hC f) :
    value f b0 = c0 := hf.relative_isomorphism.1.map_zero

/-- **Source:** Jech, Chapter 7, joins under relative maps, Exercise 7.28, p.88.
**Statement:** A corner embedding preserves binary joins in the ambient target.
**Proof:** Relative joins are inherited, so apply the proved isomorphism law.
**Formalization:** Includes explicit source-carrier membership. -/
theorem IsBooleanCornerEmbedding.map_join {f x y : V} (hf : IsBooleanCornerEmbedding hB hC f)
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    value f (bj x y) = cj (value f x) (value f y) := hf.relative_isomorphism.1.map_join hx hy

/-- **Source:** Jech, Chapter 7, meets under relative maps, Exercise 7.28, p.88.
**Statement:** A corner embedding preserves binary meets in the ambient target.
**Proof:** Relative meets are inherited, so apply the proved isomorphism law.
**Formalization:** Uses evaluations of the same actual graph. -/
theorem IsBooleanCornerEmbedding.map_meet {f x y : V} (hf : IsBooleanCornerEmbedding hB hC f)
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    value f (bm x y) = cm (value f x) (value f y) := hf.relative_isomorphism.1.map_meet hx hy

/-- **Source:** Jech, Chapter 7, relative complements in Exercise 7.28, p.88.
**Statement:** The image of a complement is the target complement restricted to the image of one.
**Proof:** Apply complement preservation in the exact relative isomorphism.
**Formalization:** Displays the changed unit explicitly and does not claim preservation of ambient complementation. -/
theorem IsBooleanCornerEmbedding.map_neg {f x : V} (hf : IsBooleanCornerEmbedding hB hC f)
    (hx : x ∈ˢ B) :
    value f (bn x) = cm (value f b1) (cn (value f x)) := hf.relative_isomorphism.1.map_neg hx

/-- **Source:** Jech, Chapter 7, ambient sums in a relative algebra, Exercise 7.28, p.88.
**Statement:** A relative supremum is also the ambient supremum of the same family.
**Proof:** Meet an arbitrary ambient upper bound with the relative unit and apply relative leastness.
**Formalization:** Includes the empty family and requires only the supplied supremum. -/
theorem relativeBooleanAlgebra_supremum_ambient {a F s : V} (ha : a ∈ˢ B) (hne : a ≠ b0)
    (hs : IsBooleanSupremum (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) F s) :
    IsBooleanSupremum hB F s := by
  have hsB := (mem_relativeBooleanAlgebra.mp hs.2.1).1
  have hFB : F ⊆ˢ B := fun x hx => (mem_relativeBooleanAlgebra.mp (hs.1 x hx)).1
  refine ⟨hFB, hsB, ?_, ?_⟩
  · intro x hx
    exact (relativeBooleanAlgebra_le_iff ha hne (hs.1 x hx) hs.2.1).mp (hs.2.2.1 x hx)
  · intro t ht hu
    have hmt : bm a t ∈ˢ relativeBooleanAlgebra hB a := mem_relativeBooleanAlgebra.mpr
      ⟨hB.meet_closed ha ht, hB.meet_le_left ha ht⟩
    have hh := hs.2.2.2 _ hmt (by
      intro x hx
      apply (relativeBooleanAlgebra_le_iff ha hne (hs.1 x hx) hmt).mpr
      exact hB.le_meet (hFB x hx) ha ht (mem_relativeBooleanAlgebra.mp (hs.1 x hx)).2 (hu x hx))
    exact hB.le_trans hsB (hB.meet_closed ha ht) ht
      ((relativeBooleanAlgebra_le_iff ha hne hs.2.1 hmt).mp hh) (hB.meet_le_right ha ht)

/-- **Source:** Jech, Chapter 7, countable-iteration sums in Exercise 7.28, p.88.
**Statement:** A corner embedding preserves every existing supremum as an ambient supremum.
**Proof:** Transport through the exact relative isomorphism, then apply the ambient least-bound theorem.
**Formalization:** No completeness assumption beyond existence of the particular source supremum is needed. -/
theorem IsBooleanCornerEmbedding.map_supremum {f F a : V}
    (hf : IsBooleanCornerEmbedding hB hC f) (ha : IsBooleanSupremum hB F a) :
    IsBooleanSupremum hC (image (value f) F) (value f a) :=
  relativeBooleanAlgebra_supremum_ambient (function_value_mem hf.function hB.one_mem) hf.top_ne_zero
    (hf.relative_isomorphism.map_supremum ha)

/-- **Source:** Jech, Chapter 7, composition of relative embeddings in Exercise 7.28, p.88.
**Statement:** Corner embeddings compose as actual internal graphs.
**Proof:** Compose their order tests; pull back a point below the composite unit in two successive onto-below steps.
**Formalization:** Proves the full onto-relative-part clause, not only injectivity or monotonicity. -/
theorem IsBooleanCornerEmbedding.compose {f g : V}
    (hg : IsBooleanCornerEmbedding hC hD g) (hf : IsBooleanCornerEmbedding hB hC f) :
    IsBooleanCornerEmbedding hB hD (Jech.Chapter01.compose g f) := by
  refine ⟨compose_isFunctionFrom hg.function hf.function, ?_, ?_⟩
  · intro x y hx hy
    rw [value_compose_from hg.function hf.function hx, value_compose_from hg.function hf.function hy]
    exact (hf.order_iff hx hy).trans
      (hg.order_iff (function_value_mem hf.function hx) (function_value_mem hf.function hy))
  · intro z hz hztop
    have htop := function_value_mem hf.function hB.one_mem
    rw [value_compose_from hg.function hf.function hB.one_mem] at hztop
    have hto := (hg.order_iff htop hC.one_mem).mp (hC.le_one htop)
    obtain ⟨y, hy, hgy⟩ := hg.onto_below z hz
      (hD.le_trans hz (function_value_mem hg.function htop)
        (function_value_mem hg.function hC.one_mem) hztop hto)
    have hyf : BooleanLE c0 cm cn y (value f b1) :=
      (hg.order_iff hy htop).mpr (hgy.symm ▸ hztop)
    obtain ⟨x, hx, hfx⟩ := hf.onto_below y hy hyf
    refine ⟨x, hx, ?_⟩
    rw [value_compose_from hg.function hf.function hx, hfx, hgy]

/-- **Source:** Jech, Chapter 7, the stated relative isomorphisms in Exercise 7.28, p.88.
**Statement:** A Boolean isomorphism onto a positive relative algebra determines a corner embedding into the ambient algebra.
**Proof:** Widen the codomain bound, translate relative order to ambient order, and use the actual bijection's range for onto-below witnesses.
**Formalization:** Establishes the exact bridge from the book's hypotheses to the iteration interface. -/
theorem booleanCornerEmbedding_of_relative_isomorphism {b f : V}
    (hb : b ∈ˢ C) (hbne : b ≠ c0)
    (hf : IsBooleanIsomorphism hB (relativeBooleanAlgebra_isBoolean (hB := hC) hb hbne) f) :
    IsBooleanCornerEmbedding hB hC f := by
  have hfun : IsFunctionFrom f B C := ⟨hf.1.function.1, hf.1.function.2.1,
    fun y hy => (mem_relativeBooleanAlgebra.mp (hf.1.function.2.2 y hy)).1⟩
  refine ⟨hfun, ?_, ?_⟩
  · intro x y hx hy
    exact (IsBooleanEmbedding.order_iff (show IsBooleanEmbedding hB _ f from ⟨hf.1, hf.2.2.1⟩) hx hy).trans
      (relativeBooleanAlgebra_le_iff hb hbne (function_value_mem hf.1.function hx) (function_value_mem hf.1.function hy))
  · intro y hy hytop
    rw [hf.1.map_one] at hytop
    have hyr : y ∈ˢ relativeBooleanAlgebra hC b := mem_relativeBooleanAlgebra.mpr ⟨hy, hytop⟩
    obtain ⟨x, hxy⟩ := mem_ran.mp (hf.2.2.2.symm ▸ hyr)
    exact ⟨x, hf.1.function.2.1 ▸ mem_dom.mpr ⟨y, hxy⟩, value_eq_of_pair hf.1.function.1 hxy⟩

/-- **Source:** Jech, Chapter 7, inverse maps on the relative pieces in Exercise 7.28, p.88.
**Statement:** A target element below the image of a source element has an actual inverse-graph value in the source, below that source element, mapping back to the original target element.
**Proof:** Its upper bound puts it in the exact relative range; apply the verified inverse bijection and reflect order.
**Formalization:** Retains carrier membership, the comparison and the inverse evaluation equation together, including zero pieces. -/
theorem IsBooleanCornerEmbedding.inverse_below {f a y : V}
    (hf : IsBooleanCornerEmbedding hB hC f) (ha : a ∈ˢ B) (hy : y ∈ˢ C)
    (hya : BooleanLE c0 cm cn y (value f a)) :
    value (Jech.Chapter01.inverse f) y ∈ˢ B ∧
      BooleanLE b0 bm bn (value (Jech.Chapter01.inverse f) y) a ∧
      value f (value (Jech.Chapter01.inverse f) y) = y := by
  have hyr : y ∈ˢ relativeBooleanAlgebra hC (value f b1) := mem_relativeBooleanAlgebra.mpr
    ⟨hy, hC.le_trans hy (function_value_mem hf.function ha) (function_value_mem hf.function hB.one_mem)
      hya ((hf.order_iff ha hB.one_mem).mp (hB.le_one ha))⟩
  have hi := function_value_mem (inverse_isBijectionFrom hf.bijective).1 hyr
  have he := bijection_value_inverse hf.bijective hyr
  exact ⟨hi, (hf.order_iff hi ha).mpr (he.symm ▸ hya), he⟩

end Jech.Chapter07

