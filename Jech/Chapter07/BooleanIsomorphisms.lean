import Jech.Chapter07.BooleanSums

/-!
# The order determines all Boolean operations

## The precise order-isomorphism criterion

Zero and one are the least and greatest elements. Binary join and
meet are the supremum and infimum of a pair. Complement is the
unique element whose join with the original is one and whose
meet is zero. Therefore a bijection preserving and reflecting
the Boolean order preserves all the Boolean operations.

The bijection hypothesis is essential. The source's final sentence
on page 79 mentions a one-to-one order-reflecting map but omits
the needed surjectivity when calling it an isomorphism onto the
stated target. An embedding in a larger ordered algebra need not
preserve its endpoints or joins. The theorem here states the
correct criterion for a bijection between the two carriers.

More generally, an order isomorphism preserves every existing
supremum and infimum. A competing target bound has a preimage,
and reflecting comparisons turns that preimage into a source
bound. This explains both the finite operation result and the
source's assertion on page 83 that every Boolean isomorphism is
complete. The internal inverse and composite graphs are again
Boolean isomorphisms.

<details class="proof" markdown="1">
<summary>Proof of order determination and preservation of bounds</summary>

The image of zero lies below every target member, because that
member has a preimage above zero; hence it is target zero.
Similarly the image of one is target one. The image of a binary
join is an upper bound of the two images. Pull any competing
target upper bound back to the source, apply join leastness,
and map forward. The meet argument reverses the inequalities.
Complement preservation follows from the already preserved
constants, join, meet, and uniqueness of complement.

The same argument works for an arbitrary source family with a
specified supremum or infimum. Its image family is an actual
Replacement image. The verified inverse graph supplies preimages
of target bounds, so no arbitrary selection function is needed.
Composition and inversion preserve the order-isomorphism
conditions already proved in Chapter 2; the new criterion then
recovers every Boolean operation law.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, order determines the operations, p.79.
**Statement:** A bijection preserving and reflecting Boolean comparison
is a Boolean isomorphism between its stated carriers.
**Proof:** Identify least and greatest elements, transfer the universal
properties of binary bounds through the inverse, then use complement uniqueness.
**Formalization:** Corrects the source's missing onto qualification;
injectivity alone is not substituted for an order isomorphism. -/
theorem boolean_order_bijection_isomorphism {f : V} (hf : IsBijectionFrom f B C)
    (horder : ∀ x, x ∈ˢ B → ∀ y, y ∈ˢ B →
      (BooleanLE b0 bm bn x y ↔ BooleanLE c0 cm cn (value f x) (value f y))) :
    IsBooleanIsomorphism hB hC f := by
  have hi := inverse_isBijectionFrom hf
  have hvalue : ∀ x, x ∈ˢ B → value f x ∈ˢ C := fun x hx => function_value_mem hf.1 hx
  have hzero : value f b0 = c0 := by
    apply (hC.le_zero_iff (hvalue b0 hB.zero_mem)).mp
    have hz := function_value_mem hi.1 hC.zero_mem
    have hh := (horder b0 hB.zero_mem _ hz).mp (hB.zero_le hz)
    simpa only [bijection_value_inverse hf hC.zero_mem] using hh
  have hone : value f b1 = c1 := by
    apply (hC.one_le_iff (hvalue b1 hB.one_mem)).mp
    have hz := function_value_mem hi.1 hC.one_mem
    have hh := (horder _ hz b1 hB.one_mem).mp (hB.le_one hz)
    simpa only [bijection_value_inverse hf hC.one_mem] using hh
  have hjoin : ∀ {x y : V}, x ∈ˢ B → y ∈ˢ B →
      value f (bj x y) = cj (value f x) (value f y) := by
    intro x y hx hy
    have hxC := hvalue x hx
    have hyC := hvalue y hy
    have hjB := hB.join_closed hx hy
    have hjC := hC.join_closed hxC hyC
    apply hC.le_antisymm (hvalue _ hjB) hjC
    · let z := value (Jech.Chapter01.inverse f) (cj (value f x) (value f y))
      have hz : z ∈ˢ B := function_value_mem hi.1 hjC
      have he : value f z = cj (value f x) (value f y) := bijection_value_inverse hf hjC
      have hxz : BooleanLE b0 bm bn x z := by
        apply (horder x hx z hz).mpr
        rw [he]
        exact hC.le_join_left hxC hyC
      have hyz : BooleanLE b0 bm bn y z := by
        apply (horder y hy z hz).mpr
        rw [he]
        exact hC.le_join_right hxC hyC
      have hh := (horder _ hjB z hz).mp (hB.join_le hx hy hz hxz hyz)
      simpa only [he] using hh
    · exact hC.join_le hxC hyC (hvalue _ hjB)
        ((horder x hx _ hjB).mp (hB.le_join_left hx hy))
        ((horder y hy _ hjB).mp (hB.le_join_right hx hy))
  have hmeet : ∀ {x y : V}, x ∈ˢ B → y ∈ˢ B →
      value f (bm x y) = cm (value f x) (value f y) := by
    intro x y hx hy
    have hxC := hvalue x hx
    have hyC := hvalue y hy
    have hmB := hB.meet_closed hx hy
    have hmC := hC.meet_closed hxC hyC
    apply hC.le_antisymm (hvalue _ hmB) hmC
    · exact hC.le_meet (hvalue _ hmB) hxC hyC
        ((horder _ hmB x hx).mp (hB.meet_le_left hx hy))
        ((horder _ hmB y hy).mp (hB.meet_le_right hx hy))
    · let z := value (Jech.Chapter01.inverse f) (cm (value f x) (value f y))
      have hz : z ∈ˢ B := function_value_mem hi.1 hmC
      have he : value f z = cm (value f x) (value f y) := bijection_value_inverse hf hmC
      have hzx : BooleanLE b0 bm bn z x := by
        apply (horder z hz x hx).mpr
        rw [he]
        exact hC.meet_le_left hxC hyC
      have hzy : BooleanLE b0 bm bn z y := by
        apply (horder z hz y hy).mpr
        rw [he]
        exact hC.meet_le_right hxC hyC
      have hh := (horder z hz _ hmB).mp (hB.le_meet hz hx hy hzx hzy)
      simpa only [he] using hh
  refine ⟨⟨hf.1, hzero, hone, hjoin, hmeet, ?_⟩, hf⟩
  intro x hx
  apply hC.complement_unique (hvalue x hx) (hvalue _ (hB.neg_closed hx))
  · rw [← hjoin hx (hB.neg_closed hx), hB.join_neg hx, hone]
  · rw [← hmeet hx (hB.neg_closed hx), hB.meet_neg hx, hzero]

/-- **Source:** Jech, Chapter 7, corrected order-isomorphism criterion, p.79.
**Statement:** An isomorphism of the derived strict Boolean orders is a Boolean isomorphism.
**Proof:** Convert equality-or-strict comparison to non-strict comparison,
then apply the proved bijective criterion.
**Formalization:** Reuses the actual internal order-isomorphism interface of Chapter 2. -/
theorem boolean_isomorphism_of_orderIsomorphism {f : V}
    (hf : IsOrderIsomorphism (BooleanLT b0 bm bn) (BooleanLT c0 cm cn) B C f) :
    IsBooleanIsomorphism hB hC f := by
  apply boolean_order_bijection_isomorphism hf.1
  intro x hx y hy
  have hxC := function_value_mem hf.1.1 hx
  have hyC := function_value_mem hf.1.1 hy
  rw [hB.le_iff_eq_or_lt hx hy, hC.le_iff_eq_or_lt hxC hyC]
  constructor
  · intro h
    exact h.elim (fun he => Or.inl (congrArg (value f) he))
      (fun hlt => Or.inr ((hf.2 x hx y hy).mp hlt))
  · intro h
    exact h.elim (fun he => Or.inl (bijection_value_injective hf.1 hx hy he))
      (fun hlt => Or.inr ((hf.2 x hx y hy).mpr hlt))

/-- **Source:** Jech, Chapter 7, isomorphisms and automorphisms, p.79.
**Statement:** The identity graph is a Boolean isomorphism of an algebra with itself.
**Proof:** The identity is an order isomorphism, so the corrected criterion applies.
**Formalization:** Reuses the actual identity graph of Chapter 2. -/
theorem boolean_identity_isomorphism (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) :
    IsBooleanIsomorphism hB hB (identityOrderMap B) :=
  boolean_isomorphism_of_orderIsomorphism (identityOrderMap_isomorphism (BooleanLT b0 bm bn) B)

/-- **Source:** Jech, Chapter 7, inverse isomorphisms, p.79.
**Statement:** The internal inverse graph of a Boolean isomorphism is an isomorphism.
**Proof:** Invert its derived order isomorphism and apply the order criterion.
**Formalization:** Preserves the actual source and target carriers. -/
theorem IsBooleanIsomorphism.inverse {f : V} (hf : IsBooleanIsomorphism hB hC f) :
    IsBooleanIsomorphism hC hB (Jech.Chapter01.inverse f) :=
  boolean_isomorphism_of_orderIsomorphism hf.orderIsomorphism.inverse

/-- **Source:** Jech, Chapter 7, composition of Boolean isomorphisms, p.79.
**Statement:** The composite of two Boolean isomorphisms is an isomorphism.
**Proof:** Compose their order isomorphisms and recover all operations.
**Formalization:** compose g f applies f first and uses the existing internal graph composition. -/
theorem IsBooleanIsomorphism.compose {D d0 d1 f g : V}
    {dj dm : V → V → V} {dn : V → V}
    {hD : IsBooleanAlgebraOn D d0 d1 dj dm dn}
    (hg : IsBooleanIsomorphism hC hD g) (hf : IsBooleanIsomorphism hB hC f) :
    IsBooleanIsomorphism hB hD (compose g f) :=
  boolean_isomorphism_of_orderIsomorphism (hg.orderIsomorphism.compose hf.orderIsomorphism)

/-- **Source:** Jech, Chapter 7, every isomorphism is complete, p.83.
**Statement:** A Boolean isomorphism maps any existing supremum to the
supremum of the actual image family.
**Proof:** Pull a target upper bound back by the inverse graph and use source leastness.
**Formalization:** Does not assume either algebra complete beyond the supplied supremum. -/
theorem IsBooleanIsomorphism.map_supremum {f F a : V}
    (hf : IsBooleanIsomorphism hB hC f) (ha : IsBooleanSupremum hB F a) :
    IsBooleanSupremum hC (image (value f) F) (value f a) := by
  have he : IsBooleanEmbedding hB hC f := ⟨hf.1, hf.2.2.1⟩
  have hi := inverse_isBijectionFrom hf.2
  refine ⟨?_, function_value_mem hf.1.function ha.2.1, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.1.function (ha.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (he.order_iff (ha.1 x hx) ha.2.1).mp (ha.2.2.1 x hx)
  · intro z hz hu
    let b := value (Jech.Chapter01.inverse f) z
    have hb : b ∈ˢ B := function_value_mem hi.1 hz
    have hv : value f b = z := bijection_value_inverse hf.2 hz
    have hab : BooleanLE b0 bm bn a b := by
      apply ha.2.2.2 b hb
      intro x hx
      apply (he.order_iff (ha.1 x hx) hb).mpr
      rw [hv]
      exact hu (value f x) (mem_image.mpr ⟨x, hx, rfl⟩)
    have h := (he.order_iff ha.2.1 hb).mp hab
    simpa only [hv] using h

/-- **Source:** Jech, Chapter 7, every isomorphism is complete, p.83.
**Statement:** A Boolean isomorphism maps an existing infimum to the
infimum of the image family.
**Proof:** Pull back each competing target lower bound and use source greatestness.
**Formalization:** The image and inverse used are actual internal constructions. -/
theorem IsBooleanIsomorphism.map_infimum {f F a : V}
    (hf : IsBooleanIsomorphism hB hC f) (ha : IsBooleanInfimum hB F a) :
    IsBooleanInfimum hC (image (value f) F) (value f a) := by
  have he : IsBooleanEmbedding hB hC f := ⟨hf.1, hf.2.2.1⟩
  have hi := inverse_isBijectionFrom hf.2
  refine ⟨?_, function_value_mem hf.1.function ha.2.1, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.1.function (ha.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (he.order_iff ha.2.1 (ha.1 x hx)).mp (ha.2.2.1 x hx)
  · intro z hz hl
    let b := value (Jech.Chapter01.inverse f) z
    have hb : b ∈ˢ B := function_value_mem hi.1 hz
    have hv : value f b = z := bijection_value_inverse hf.2 hz
    have hba : BooleanLE b0 bm bn b a := by
      apply ha.2.2.2 b hb
      intro x hx
      apply (he.order_iff hb (ha.1 x hx)).mpr
      rw [hv]
      exact hl (value f x) (mem_image.mpr ⟨x, hx, rfl⟩)
    have h := (he.order_iff hb ha.2.1).mp hba
    simpa only [hv] using h

/-- **Source:** Jech, Chapter 7, complete homomorphisms (7.26), p.83.
**Definition:** A Boolean homomorphism preserving every existing
supremum and infimum of carrier families.
**Rationale:** In complete algebras these are precisely all source sums and products.
**Formalization:** Universal properties make the image-bound requirement explicit. -/
structure IsCompleteBooleanHomomorphism
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop
    extends IsBooleanHomomorphism hB hC f where
  map_supremum : ∀ {F a : V}, IsBooleanSupremum hB F a →
    IsBooleanSupremum hC (image (value f) F) (value f a)
  map_infimum : ∀ {F a : V}, IsBooleanInfimum hB F a →
    IsBooleanInfimum hC (image (value f) F) (value f a)

/-- **Source:** Jech, Chapter 7, every isomorphism is complete, p.83.
**Statement:** Every Boolean isomorphism is a complete Boolean homomorphism.
**Proof:** Combine the two proved bounds-transport theorems.
**Formalization:** No completeness hypothesis is needed to preserve an already existing bound. -/
theorem IsBooleanIsomorphism.complete {f : V} (hf : IsBooleanIsomorphism hB hC f) :
    IsCompleteBooleanHomomorphism hB hC f :=
  ⟨hf.1, hf.map_supremum, hf.map_infimum⟩

/-- **Source:** Jech, Chapter 7, sum and product equalities (7.26), p.83.
**Statement:** A complete homomorphism maps any existing source sum
or product to the corresponding target image sum or product.
**Proof:** Apply preservation of the universal property and uniqueness of the target value.
**Formalization:** These are equations of actual set-valued assignments. -/
theorem IsCompleteBooleanHomomorphism.value_equations {f F : V}
    (hf : IsCompleteBooleanHomomorphism hB hC f)
    (hs : ∃ a, IsBooleanSupremum hB F a) (hi : ∃ a, IsBooleanInfimum hB F a) :
    value f (booleanSum hB F) = booleanSum hC (image (value f) F) ∧
      value f (booleanProduct hB F) = booleanProduct hC (image (value f) F) :=
  ⟨(hf.map_supremum (booleanSum_spec hs)).sum_eq.symm,
    (hf.map_infimum (booleanProduct_spec hi)).product_eq.symm⟩

end Jech.Chapter07
