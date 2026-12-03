import Jech.Chapter04.DenseOrders
import Jech.Chapter03.Countability
import Jech.Chapter03.OrdinalSelections

/-!
# The countable dense order

## Theorem 4.3(i): extending finite correspondences

**Theorem.** Any two countable dense linear orders without endpoints
are order-isomorphic.

Countability lets us arrange all the obligations in a sequence. Write the
first order as $\{a_0,a_1,\ldots\}$ and the second as
$\{b_0,b_1,\ldots\}$. A finite partial order isomorphism records the
matches made so far. At the next stage we ensure that $a_n$ has an
image, and then that $b_n$ has a preimage. Previously established
matches remain fixed. Alternating these two requirements is the
**back-and-forth** construction.

The reason an extension is possible is local. Only finitely many
points have already been matched. The images of points below a new
point give finitely many lower constraints, and the images of points
above it give finitely many upper constraints. A dense order without
endpoints always has a point strictly between those two finite lists
of constraints. The point can be specified by its least possible
index in the fixed enumeration; no family of arbitrary choices is
needed.

<details class="proof" markdown="1">
<summary>Proof of the finite interpolation step</summary>

A nonempty finite subset of a linear order has a greatest and a least
member. This follows by adjoining one point at a time and retaining the
larger, or the smaller, of it and the previous extremum. If both lists
of constraints are nonempty, take a point between the greatest lower
constraint and the least upper constraint. If just one is nonempty,
move beyond its extremum using the absence of endpoints. If both are
empty, any point of the nonempty carrier suffices.

All earlier domain points lie on exactly one side of the new point.
The new target point therefore lies on the corresponding strict side
of every earlier image. It is different from every earlier image,
and adding the new pair preserves both injectivity and all order
comparisons.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, finite extension argument in Theorem 4.3(i), p.38.
**Statement:** A nonempty finite subset of a linear order has a greatest member.
**Proof:** Adjoin one point and compare it with the previous greatest point.
**Formalization:** Induction is over the internal finite set. -/
theorem finite_subset_greatest {r : V → V → Prop} {P A : V}
    (hP : IsLinearOrderOn r P) (hA : FiniteSet A) (hAP : A ⊆ˢ P)
    (hne : ∃ a, a ∈ˢ A) : ∃ a, IsGreatestIn r A a := by
  classical
  apply finiteSet_induction
    (fun A => A ⊆ˢ P → (∃ a, a ∈ˢ A) → ∃ a, IsGreatestIn r A a)
    ?_ ?_ hA hAP hne
  · intro _ h
    obtain ⟨a, ha⟩ := h
    exact False.elim (not_mem_empty a ha)
  · intro B b _ ih hBP _
    have hb : b ∈ˢ binUnion B (sing b) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have hsub : B ⊆ˢ binUnion B (sing b) := fun _ hx => mem_binUnion.mpr (Or.inl hx)
    by_cases hB : ∃ a, a ∈ˢ B
    · obtain ⟨a, ha, hmax⟩ := ih (fun x hx => hBP x (hsub x hx)) hB
      rcases hP.trichotomy (hBP a (hsub a ha)) (hBP b hb) with hab | he | hba
      · refine ⟨b, hb, ?_⟩
        intro x hx
        rcases mem_binUnion.mp hx with hx | hx
        · rcases hmax x hx with he | hxa
          · exact Or.inr (he ▸ hab)
          · exact Or.inr (hP.trans (hBP x (hsub x hx)) (hBP a (hsub a ha)) (hBP b hb) hxa hab)
        · exact Or.inl (mem_sing.mp hx)
      · subst b
        refine ⟨a, hb, ?_⟩
        intro x hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact hmax x hx
        · exact Or.inl (mem_sing.mp hx)
      · refine ⟨a, hsub a ha, ?_⟩
        intro x hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact hmax x hx
        · exact Or.inr (mem_sing.mp hx ▸ hba)
    · refine ⟨b, hb, ?_⟩
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact False.elim (hB ⟨x, hx⟩)
      · exact Or.inl (mem_sing.mp hx)

/-- **Source:** Jech, Chapter 4, finite extension argument in Theorem 4.3(i), p.38.
**Statement:** A nonempty finite subset of a linear order has a least member.
**Proof:** Apply the greatest-member theorem to the reverse relation.
**Formalization:** Reversal retains the exact internal carrier. -/
theorem finite_subset_least {r : V → V → Prop} {P A : V}
    (hP : IsLinearOrderOn r P) (hA : FiniteSet A) (hAP : A ⊆ˢ P)
    (hne : ∃ a, a ∈ˢ A) : ∃ a, IsLeastIn r A a := by
  have hr : IsLinearOrderOn (fun x y => r y x) P := by
    refine ⟨⟨hP.irrefl, ?_⟩, ?_⟩
    · intro x y z hx hy hz hyx hzy
      exact hP.trans hz hy hx hzy hyx
    · intro x y hx hy
      rcases hP.trichotomy hy hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
  exact finite_subset_greatest hr hA hAP hne

/-- **Source:** Jech, Chapter 4, Theorem 4.3(i), p.38.
**Statement:** A nonempty dense order without endpoints interpolates between
finite lower and upper sets whose members are all strictly separated.
**Proof:** Use their extrema when present, density between two extrema,
and the appropriate no-endpoint witness in the one-sided cases.
**Formalization:** The conclusion supplies a point strictly beyond every
constraint, even when either finite set is empty. -/
theorem finite_order_interpolation {r : V → V → Prop} {P L U : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hne : ∃ p, p ∈ˢ P) (hL : FiniteSet L) (hU : FiniteSet U)
    (hLP : L ⊆ˢ P) (hUP : U ⊆ˢ P)
    (hsep : ∀ l, l ∈ˢ L → ∀ u, u ∈ˢ U → r l u) :
    ∃ b, b ∈ˢ P ∧ (∀ l, l ∈ˢ L → r l b) ∧ (∀ u, u ∈ˢ U → r b u) := by
  classical
  by_cases hl : ∃ l, l ∈ˢ L
  · obtain ⟨l, hlL, hmax⟩ := finite_subset_greatest hP.toIsLinearOrderOn hL hLP hl
    by_cases hu : ∃ u, u ∈ˢ U
    · obtain ⟨u, huU, hmin⟩ := finite_subset_least hP.toIsLinearOrderOn hU hUP hu
      obtain ⟨b, hb, hlb, hbu⟩ := hP.between (hLP l hlL) (hUP u huU) (hsep l hlL u huU)
      refine ⟨b, hb, ?_, ?_⟩
      · intro x hx
        rcases hmax x hx with he | hxl
        · exact he ▸ hlb
        · exact hP.trans (hLP x hx) (hLP l hlL) hb hxl hlb
      · intro x hx
        rcases hmin x hx with he | hux
        · exact he ▸ hbu
        · exact hP.trans hb (hUP u huU) (hUP x hx) hbu hux
    · obtain ⟨b, hb, hlb⟩ := hno.above l (hLP l hlL)
      refine ⟨b, hb, ?_, fun x hx => False.elim (hu ⟨x, hx⟩)⟩
      intro x hx
      rcases hmax x hx with he | hxl
      · exact he ▸ hlb
      · exact hP.trans (hLP x hx) (hLP l hlL) hb hxl hlb
  · by_cases hu : ∃ u, u ∈ˢ U
    · obtain ⟨u, huU, hmin⟩ := finite_subset_least hP.toIsLinearOrderOn hU hUP hu
      obtain ⟨b, hb, hbu⟩ := hno.below u (hUP u huU)
      refine ⟨b, hb, fun x hx => False.elim (hl ⟨x, hx⟩), ?_⟩
      intro x hx
      rcases hmin x hx with he | hux
      · exact he ▸ hbu
      · exact hP.trans hb (hUP u huU) (hUP x hx) hbu hux
    · obtain ⟨b, hb⟩ := hne
      exact ⟨b, hb, fun x hx => False.elim (hl ⟨x, hx⟩),
        fun x hx => False.elim (hu ⟨x, hx⟩)⟩

/-- **Source:** Jech, Chapter 4, back-and-forth construction in Theorem 4.3(i), p.38.
**Definition:** A finite partial order isomorphism has finite domain contained
in the first carrier, and embeds that domain into the second carrier.
**Rationale:** Its actual range is the finite suborder already matched.
**Formalization:** The function graph and its finite domain are internal sets. -/
structure IsFinitePartialOrderIso (r s : V → V → Prop) (P Q f : V) : Prop where
  /-- The currently matched source points lie in the source carrier. -/
  domain_subset : dom f ⊆ˢ P
  /-- Only finitely many source points have been matched. -/
  finite_domain : FiniteSet (dom f)
  /-- The matching preserves and reflects order and is injective. -/
  embedding : IsOrderEmbeddingFrom r s (dom f) Q f

/-- **Source:** Jech, Chapter 4, reverse steps in Theorem 4.3(i), p.38.
**Statement:** The range of a finite partial order isomorphism is finite.
**Proof:** Evaluation maps its finite domain onto its range.
**Formalization:** No enumerations are selected from an infinite family. -/
theorem IsFinitePartialOrderIso.finite_range {r s : V → V → Prop} {P Q f : V}
    (hf : IsFinitePartialOrderIso r s P Q f) : FiniteSet (ran f) := by
  apply finiteSet_of_cover hf.finite_domain (value f)
  intro y hy
  obtain ⟨x, hp⟩ := mem_ran.mp hy
  exact ⟨x, mem_dom.mpr ⟨y, hp⟩, value_eq_of_pair hf.embedding.1.1.1 hp⟩

/-- **Source:** Jech, Chapter 4, reverse steps in Theorem 4.3(i), p.38.
**Statement:** Inverting a finite partial order isomorphism gives one with
the source and target orders interchanged.
**Proof:** Invert its bijection onto its actual range and its comparison law.
**Formalization:** The inverse graph has precisely that finite range as domain. -/
theorem IsFinitePartialOrderIso.inverse {r s : V → V → Prop} {P Q f : V}
    (hf : IsFinitePartialOrderIso r s P Q f) :
    IsFinitePartialOrderIso s r Q P (Jech.Chapter01.inverse f) := by
  have hi := hf.embedding.toRange.inverse
  refine ⟨?_, ?_, ?_⟩
  · rw [dom_inverse]
    exact hf.embedding.1.1.2.2
  · rw [dom_inverse]
    exact hf.finite_range
  · rw [dom_inverse]
    exact ⟨⟨⟨hi.1.1.1, hi.1.1.2.1,
      fun x hx => hf.domain_subset x (hi.1.1.2.2 x hx)⟩, hi.1.2.1⟩, hi.2⟩

/-- **Source:** Jech, Chapter 4, insertion step in Theorem 4.3(i), p.38.
**Definition:** An insertion value is a fresh target point whose strict
comparisons with all previous images exactly match those of the new source.
**Rationale:** These are the comparisons a one-point extension must preserve.
**Formalization:** Both directions of comparison and range freshness are explicit. -/
def IsOrderInsertion (r s : V → V → Prop) (Q f a b : V) : Prop :=
  b ∈ˢ Q ∧ ¬ b ∈ˢ ran f ∧ ∀ x, x ∈ˢ dom f →
    (r x a ↔ s (value f x) b) ∧ (r a x ↔ s b (value f x))

/-- **Source:** Jech, Chapter 4, existence of a finite extension in Theorem 4.3(i), p.38.
**Statement:** A new source point admits an insertion value in a nonempty
dense target order without endpoints.
**Proof:** Separate the finitely many previous lower and upper images,
interpolate between them, and use trichotomy to recover both equivalences.
**Formalization:** The two constraint sets are actual images of finite sets. -/
theorem order_insertion_exists {r s : V → V → Prop} {P Q f a : V}
    (hP : IsLinearOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hno : HasNoEndpoints s Q) (hne : ∃ b, b ∈ˢ Q)
    (hf : IsFinitePartialOrderIso r s P Q f) (ha : a ∈ˢ P) (han : ¬ a ∈ˢ dom f) :
    ∃ b, IsOrderInsertion r s Q f a b := by
  let L := image (value f) (sep (dom f) (fun x => r x a))
  let U := image (value f) (sep (dom f) (fun x => r a x))
  have hL : FiniteSet L := finiteSet_image (finiteSet_subset hf.finite_domain sep_subset) _
  have hU : FiniteSet U := finiteSet_image (finiteSet_subset hf.finite_domain sep_subset) _
  have hLP : L ⊆ˢ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.embedding.1.1 (mem_sep.mp hx).1
  have hUP : U ⊆ˢ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.embedding.1.1 (mem_sep.mp hx).1
  have hsep : ∀ l, l ∈ˢ L → ∀ u, u ∈ˢ U → s l u := by
    intro l hl u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨hx, hxa⟩ := mem_sep.mp hx
    obtain ⟨hy, hay⟩ := mem_sep.mp hy
    exact (hf.embedding.2 x hx y hy).mp
      (hP.trans (hf.domain_subset x hx) ha (hf.domain_subset y hy) hxa hay)
  obtain ⟨b, hb, hlb, hbu⟩ := finite_order_interpolation hQ hno hne hL hU hLP hUP hsep
  have hc : ∀ x, x ∈ˢ dom f →
      (r x a ↔ s (value f x) b) ∧ (r a x ↔ s b (value f x)) := by
    intro x hx
    have hfx := function_value_mem hf.embedding.1.1 hx
    have hxa : x ≠ a := fun he => han (he ▸ hx)
    rcases hP.trichotomy (hf.domain_subset x hx) ha with h | he | h
    · have hv : s (value f x) b := hlb _ (mem_image.mpr ⟨x, mem_sep.mpr ⟨hx, h⟩, rfl⟩)
      refine ⟨⟨fun _ => hv, fun _ => h⟩, ?_⟩
      constructor
      · intro hax
        exact False.elim (hP.toIsStrictOrderOn.asymm (hf.domain_subset x hx) ha h hax)
      · intro hbfx
        exact False.elim (hQ.toIsStrictOrderOn.asymm hfx hb hv hbfx)
    · exact False.elim (hxa he)
    · have hv : s b (value f x) := hbu _ (mem_image.mpr ⟨x, mem_sep.mpr ⟨hx, h⟩, rfl⟩)
      refine ⟨?_, ⟨fun _ => hv, fun _ => h⟩⟩
      constructor
      · intro hxa'
        exact False.elim (hP.toIsStrictOrderOn.asymm ha (hf.domain_subset x hx) h hxa')
      · intro hfxb
        exact False.elim (hQ.toIsStrictOrderOn.asymm hb hfx hv hfxb)
  refine ⟨b, hb, ?_, hc⟩
  intro hbr
  obtain ⟨x, hp⟩ := mem_ran.mp hbr
  have hx := mem_dom.mpr ⟨b, hp⟩
  have hval := value_eq_of_pair hf.embedding.1.1.1 hp
  rcases hP.trichotomy (hf.domain_subset x hx) ha with h | he | h
  · exact hQ.irrefl hb (hval ▸ ((hc x hx).1.mp h))
  · exact han (he ▸ hx)
  · exact hQ.irrefl hb (hval ▸ ((hc x hx).2.mp h))

/-- **Source:** Jech, Chapter 4, finite extension in Theorem 4.3(i), p.38.
**Definition:** Add the prescribed value at one new input and keep every old value.
**Rationale:** A graph on the enlarged domain makes functionality immediate.
**Formalization:** This is a bounded internal graph obtained by Replacement. -/
noncomputable def insertOrderPair (f a b : V) : V := by
  classical
  exact graph (binUnion (dom f) (sing a)) (fun x => if x = a then b else value f x)

/-- **Source:** Jech, Chapter 4, finite extension in Theorem 4.3(i), p.38.
**Statement:** A fresh insertion value extends the finite partial isomorphism,
and the new source point belongs to its enlarged domain.
**Proof:** The only new comparisons involve the new point. The insertion
hypotheses give exactly those comparisons, and range freshness gives injectivity.
**Formalization:** Inclusion of the old graph is proved, so no old assignment changes. -/
theorem insertOrderPair_spec {r s : V → V → Prop} {P Q f a b : V}
    (hP : IsLinearOrderOn r P) (hQ : IsLinearOrderOn s Q)
    (hf : IsFinitePartialOrderIso r s P Q f) (ha : a ∈ˢ P)
    (han : ¬ a ∈ˢ dom f) (hb : IsOrderInsertion r s Q f a b) :
    IsFinitePartialOrderIso r s P Q (insertOrderPair f a b) ∧
      f ⊆ˢ insertOrderPair f a b ∧ a ∈ˢ dom (insertOrderPair f a b) := by
  classical
  let A := binUnion (dom f) (sing a)
  let F := fun x => if x = a then b else value f x
  have hAa : a ∈ˢ A := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  have hold : ∀ x, x ∈ˢ A → x ≠ a → x ∈ˢ dom f := by
    intro x hx hxa
    rcases mem_binUnion.mp hx with hx | hx
    · exact hx
    · exact False.elim (hxa (mem_sing.mp hx))
  have hFa : F a = b := by simp only [F, ite_eq_left rfl]
  have hFold : ∀ x, x ∈ˢ dom f → F x = value f x := by
    intro x hx
    exact ite_eq_right (show x ≠ a from fun he => han (he ▸ hx))
  have hmap : ∀ x, x ∈ˢ A → F x ∈ˢ Q := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      exact hFa.symm ▸ hb.1
    · rw [show F x = value f x from ite_eq_right hxa]
      exact function_value_mem hf.embedding.1.1 (hold x hx hxa)
  have hinj : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → F x = F y → x = y := by
    intro x hx y hy he
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · exact hya.symm
      · have hyf := hold y hy hya
        rw [hFa, hFold y hyf] at he
        exact False.elim (hb.2.1 (he.symm ▸ value_mem_ran hf.embedding.1.1.1 hyf))
    · have hxf := hold x hx hxa
      by_cases hya : y = a
      · subst y
        rw [hFold x hxf, hFa] at he
        exact False.elim (hb.2.1 (he ▸ value_mem_ran hf.embedding.1.1.1 hxf))
      · have hyf := hold y hy hya
        rw [hFold x hxf, hFold y hyf] at he
        exact hf.embedding.1.value_injective hxf hyf he
  have horder : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → (r x y ↔ s (F x) (F y)) := by
    intro x hx y hy
    by_cases hxa : x = a
    · subst x
      by_cases hya : y = a
      · subst y
        rw [hFa]
        exact ⟨fun h => False.elim (hP.irrefl ha h), fun h => False.elim (hQ.irrefl hb.1 h)⟩
      · have hyf := hold y hy hya
        rw [hFa, hFold y hyf]
        exact (hb.2.2 y hyf).2
    · have hxf := hold x hx hxa
      by_cases hya : y = a
      · subst y
        rw [hFold x hxf, hFa]
        exact (hb.2.2 x hxf).1
      · have hyf := hold y hy hya
        rw [hFold x hxf, hFold y hyf]
        exact hf.embedding.2 x hxf y hyf
  change IsFinitePartialOrderIso r s P Q (graph A F) ∧
    f ⊆ˢ graph A F ∧ a ∈ˢ dom (graph A F)
  refine ⟨?_, ?_, (dom_graph A F).symm ▸ hAa⟩
  · constructor
    · rw [dom_graph]
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact hf.domain_subset x hx
      · exact mem_sing.mp hx ▸ ha
    · rw [dom_graph]
      exact finiteSet_adjoin hf.finite_domain a
    · rw [dom_graph]
      refine ⟨⟨graph_isFunctionFrom hmap, graph_isInjective (fun x y hx hy he => hinj x hx y hy he)⟩, ?_⟩
      intro x hx y hy
      rw [value_graph_on A F hx, value_graph_on A F hy]
      exact horder x hx y hy
  · intro p hp
    obtain ⟨x, y, rfl⟩ := hf.embedding.1.1.1.1 p hp
    have hx : x ∈ˢ dom f := mem_dom.mpr ⟨y, hp⟩
    apply kpair_mem_graph.mpr
    exact ⟨mem_binUnion.mpr (Or.inl hx), (hFold x hx).trans
      (value_eq_of_pair hf.embedding.1.1.1 hp) |>.symm⟩

/-!
## A uniquely specified next step

Existence of a permissible image is enough for one extension. To iterate
extensions without an extra selection assumption, we use the enumeration
already supplied by countability. Among all indices naming a permissible
image, take the least natural index. If the source point already has an
image, keep the graph as it stands. The same operation on the inverse graph
performs the next backward step.

<details class="proof" markdown="1">
<summary>Proof that the least-index rule performs every requested extension</summary>

The finite interpolation lemma supplies a permissible target point. Since
the target enumeration is onto, some natural index names that point. The
nonempty set of successful indices has a least member. Its enumerated value
satisfies precisely the insertion predicate. The preceding graph-extension
lemma therefore applies. In the already-defined case, the unchanged graph
satisfies all three requirements: it is a finite partial isomorphism, extends
the previous graph, and contains the requested source point in its domain.

</details>
-/

/-- **Source:** Jech, Chapter 4, least-index choice in Theorem 4.3(i), p.38.
**Definition:** The chosen target is the enumerated value at the least
natural index satisfying the insertion predicate.
**Rationale:** The fixed enumeration uniquely specifies each successful step.
**Formalization:** Totalized leastness is used only after existence is proved. -/
noncomputable def orderInsertionValue (r s : V → V → Prop) (Q f a e : V) : V :=
  value e (ordinalLeast omega (fun n => IsOrderInsertion r s Q f a (value e n)))

/-- **Source:** Jech, Chapter 4, least-index choice in Theorem 4.3(i), p.38.
**Statement:** The selected enumeration value is a permissible insertion.
**Proof:** A permissible point exists, the enumeration reaches it, and the
least-index specification retains the insertion property.
**Formalization:** Uses a given internal surjection, never a selector on arbitrary fibres. -/
theorem orderInsertionValue_spec {r s : V → V → Prop} {P Q f a e : V}
    (hP : IsLinearOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hno : HasNoEndpoints s Q) (hf : IsFinitePartialOrderIso r s P Q f)
    (ha : a ∈ˢ P) (han : ¬ a ∈ˢ dom f) (he : IsFunctionOnto e omega Q) :
    IsOrderInsertion r s Q f a (orderInsertionValue r s Q f a e) := by
  have hne : ∃ b, b ∈ˢ Q := ⟨value e empty, function_value_mem he.1 empty_mem_omega⟩
  obtain ⟨b, hb⟩ := order_insertion_exists hP hQ hno hne hf ha han
  obtain ⟨n, hn, hnb⟩ := surjection_value_surjective he hb.1
  exact (ordinalLeast_spec ordinal_omega
    (fun n => IsOrderInsertion r s Q f a (value e n))
    ⟨n, hn, hnb.symm ▸ hb⟩).2.1

/-- **Source:** Jech, Chapter 4, forward step of Theorem 4.3(i), p.38.
**Definition:** Keep an already defined value, or extend at the requested
source point using the least permissible target-enumeration index.
**Rationale:** The rule is deterministic relative to the supplied enumeration.
**Formalization:** The result is an internal finite graph in the successful cases. -/
noncomputable def extendPartialOrderIso (r s : V → V → Prop) (Q e f a : V) : V := by
  classical
  exact if a ∈ˢ dom f then f
    else insertOrderPair f a (orderInsertionValue r s Q f a e)

/-- **Source:** Jech, Chapter 4, forward step of Theorem 4.3(i), p.38.
**Statement:** The extension rule produces a finite partial isomorphism,
contains the old graph, and defines an image of the requested source point.
**Proof:** Split according to whether that point already has an image.
**Formalization:** This specification is the invariant used by the recursion. -/
theorem extendPartialOrderIso_spec {r s : V → V → Prop} {P Q e f a : V}
    (hP : IsLinearOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hno : HasNoEndpoints s Q) (hf : IsFinitePartialOrderIso r s P Q f)
    (ha : a ∈ˢ P) (he : IsFunctionOnto e omega Q) :
    IsFinitePartialOrderIso r s P Q (extendPartialOrderIso r s Q e f a) ∧
      f ⊆ˢ extendPartialOrderIso r s Q e f a ∧
        a ∈ˢ dom (extendPartialOrderIso r s Q e f a) := by
  classical
  unfold extendPartialOrderIso
  split
  · rename_i h
    exact ⟨hf, Subset.refl _, h⟩
  · rename_i h
    exact insertOrderPair_spec hP hQ.toIsLinearOrderOn hf ha h
      (orderInsertionValue_spec hP hQ hno hf ha h he)


/-- **Source:** Jech, Chapter 4, alternating construction in Theorem 4.3(i), p.38.
**Definition:** One round first defines the nth source image, then the nth
target preimage by extending the inverse graph and reversing back.
**Rationale:** Each round addresses one obligation in each enumeration.
**Formalization:** Two applications of the internal finite extension rule. -/
noncomputable def backAndForthRound (r s : V → V → Prop) (P Q eP eQ f n : V) : V :=
  Jech.Chapter01.inverse (extendPartialOrderIso s r P eP
    (Jech.Chapter01.inverse (extendPartialOrderIso r s Q eQ f (value eP n))) (value eQ n))

/-- **Source:** Jech, Chapter 4, alternating construction in Theorem 4.3(i), p.38.
**Statement:** One round extends a finite partial isomorphism and includes
both requested enumeration points in its domain and range.
**Proof:** Apply the forward extension, extend its inverse, and reverse the
second inclusion. Old pairs survive both extensions.
**Formalization:** No cancellation identity for an ill-formed inverse is needed. -/
theorem backAndForthRound_spec {r s : V → V → Prop} {P Q eP eQ f n : V}
    (hP : IsDenseOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hnoP : HasNoEndpoints r P) (hnoQ : HasNoEndpoints s Q)
    (heP : IsFunctionOnto eP omega P) (heQ : IsFunctionOnto eQ omega Q)
    (hf : IsFinitePartialOrderIso r s P Q f) (hn : n ∈ˢ (omega : V)) :
    IsFinitePartialOrderIso r s P Q (backAndForthRound r s P Q eP eQ f n) ∧
      f ⊆ˢ backAndForthRound r s P Q eP eQ f n ∧
      value eP n ∈ˢ dom (backAndForthRound r s P Q eP eQ f n) ∧
      value eQ n ∈ˢ ran (backAndForthRound r s P Q eP eQ f n) := by
  let g := extendPartialOrderIso r s Q eQ f (value eP n)
  let h := extendPartialOrderIso s r P eP (Jech.Chapter01.inverse g) (value eQ n)
  have hg := extendPartialOrderIso_spec hP.toIsLinearOrderOn hQ hnoQ hf
    (function_value_mem heP.1 hn) heQ
  have hh := extendPartialOrderIso_spec hQ.toIsLinearOrderOn hP hnoP hg.1.inverse
    (function_value_mem heQ.1 hn) heP
  have hgi : g ⊆ˢ Jech.Chapter01.inverse h := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := hg.1.embedding.1.1.1.1 p hp
    exact kpair_mem_inverse.mpr (hh.2.1 _ (kpair_mem_inverse.mpr hp))
  change IsFinitePartialOrderIso r s P Q (Jech.Chapter01.inverse h) ∧
    f ⊆ˢ Jech.Chapter01.inverse h ∧ value eP n ∈ˢ dom (Jech.Chapter01.inverse h) ∧
    value eQ n ∈ˢ ran (Jech.Chapter01.inverse h)
  exact ⟨hh.1.inverse, fun p hp => hgi p (hg.2.1 p hp),
    dom_mono hgi _ hg.2.2, (ran_inverse h).symm ▸ hh.2.2⟩

/-!
## Collecting the successive finite graphs

A stage consists of a natural counter and the finite graph constructed so
far. The recursion theorem from Chapter 2 forms the entire sequence of
stages as a set-coded function on omega. The counter advances by one at
each round. The graphs increase, and by the end of round $n$ they have
addressed both $a_n$ and $b_n$.

<details class="proof" markdown="1">
<summary>Proof of the recursion invariant</summary>

Initially the graph is empty, so its finite-domain and order-preservation
conditions hold vacuously. The round specification preserves these conditions
and supplies graph inclusion and the two new membership obligations.
Induction on the natural stage proves the invariant. Iterating the successive
inclusions gives inclusion between any earlier and later graph.

The final graph is the union of the internal set of stage graphs. Two of its
pairs occur together at a later common stage, so functionality, injectivity,
and preservation and reflection of order follow from that finite stage.
Every source point occurs in the enumeration and is eventually assigned an
image; every target point is eventually assigned a preimage. Thus the union
is the required internal order isomorphism.

</details>
-/

/-- **Source:** Jech, Chapter 4, recursion in Theorem 4.3(i), p.38.
**Definition:** The state transition increments a natural counter and performs
one complete forward-and-backward round on the current graph.
**Rationale:** A paired state makes the step an ordinary iterated assignment.
**Formalization:** Both state components are internal sets. -/
noncomputable def backAndForthStep (r s : V → V → Prop) (P Q eP eQ z : V) : V :=
  kpair (vsucc (pairFirst z)) (backAndForthRound r s P Q eP eQ (pairSecond z) (pairFirst z))

/-- **Source:** Jech, Chapter 4, recursion in Theorem 4.3(i), p.38.
**Definition:** Iterate the paired transition from counter zero and the empty graph.
**Rationale:** Chapter 2 recursion collects all finite stages inside the universe.
**Formalization:** This is an actual function with domain omega, not an external sequence. -/
noncomputable def backAndForthStates (r s : V → V → Prop) (P Q eP eQ : V) : V :=
  omegaIteration (backAndForthStep r s P Q eP eQ) (kpair empty (graph empty (fun x => x)))

/-- **Source:** Jech, Chapter 4, recursion in Theorem 4.3(i), p.38.
**Statement:** The first component of the nth state is n.
**Proof:** Natural induction uses the initial and successor equations of omega iteration.
**Formalization:** The statement is restricted to actual internal natural indices. -/
theorem backAndForthStates_counter (r s : V → V → Prop) (P Q eP eQ : V)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (value (backAndForthStates r s P Q eP eQ) n) = n := by
  apply natural_induction (fun n => pairFirst (value (backAndForthStates r s P Q eP eQ) n) = n) _ _ hn
  · rw [backAndForthStates, omegaIteration_zero, pairFirst_kpair]
  · intro n hn ih
    change pairFirst (value (omegaIteration _ _) (vsucc n)) = vsucc n
    rw [omegaIteration_succ _ _ hn]
    change pairFirst (kpair (vsucc (pairFirst (value (backAndForthStates r s P Q eP eQ) n))) _) = _
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 4, finite approximations in Theorem 4.3(i), p.38.
**Definition:** The stage graph is the second component of the corresponding state.
**Rationale:** The counter has been separated from the growing finite graph.
**Formalization:** Stage values remain elements of the same universe. -/
noncomputable def backAndForthStage (r s : V → V → Prop) (P Q eP eQ n : V) : V :=
  pairSecond (value (backAndForthStates r s P Q eP eQ) n)

/-- **Source:** Jech, Chapter 4, initial approximation in Theorem 4.3(i), p.38.
**Statement:** Stage zero is the graph on the empty domain.
**Proof:** Evaluate the zero state and its second coordinate.
**Formalization:** This graph is the empty matching. -/
theorem backAndForthStage_zero (r s : V → V → Prop) (P Q eP eQ : V) :
    backAndForthStage r s P Q eP eQ empty = graph empty (fun x => x) := by
  rw [backAndForthStage, backAndForthStates, omegaIteration_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, successor approximation in Theorem 4.3(i), p.38.
**Statement:** A successor stage is one round applied to the preceding stage.
**Proof:** Evaluate the successor state and use the counter identity.
**Formalization:** This is an equation of actual internal graph values. -/
theorem backAndForthStage_succ (r s : V → V → Prop) (P Q eP eQ : V)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    backAndForthStage r s P Q eP eQ (vsucc n) =
      backAndForthRound r s P Q eP eQ (backAndForthStage r s P Q eP eQ n) n := by
  change pairSecond (value (omegaIteration _ _) (vsucc n)) = _
  rw [omegaIteration_succ _ _ hn]
  change pairSecond (kpair _ (backAndForthRound r s P Q eP eQ
    (backAndForthStage r s P Q eP eQ n)
    (pairFirst (value (backAndForthStates r s P Q eP eQ) n)))) = _
  rw [pairSecond_kpair, backAndForthStates_counter r s P Q eP eQ hn]

/-- **Source:** Jech, Chapter 4, invariant in Theorem 4.3(i), p.38.
**Statement:** Every natural stage is a finite partial order isomorphism.
**Proof:** The empty graph starts the induction and the round specification
preserves its invariant.
**Formalization:** Only the supplied two enumerations and least-index rules are used. -/
theorem backAndForthStage_spec {r s : V → V → Prop} {P Q eP eQ : V}
    (hP : IsDenseOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hnoP : HasNoEndpoints r P) (hnoQ : HasNoEndpoints s Q)
    (heP : IsFunctionOnto eP omega P) (heQ : IsFunctionOnto eQ omega Q)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    IsFinitePartialOrderIso r s P Q (backAndForthStage r s P Q eP eQ n) := by
  apply natural_induction
    (fun n => IsFinitePartialOrderIso r s P Q (backAndForthStage r s P Q eP eQ n)) _ _ hn
  · rw [backAndForthStage_zero]
    constructor
    · rw [dom_graph]
      exact empty_subset _
    · rw [dom_graph]
      exact empty_finiteSet
    · rw [dom_graph]
      refine ⟨⟨graph_isFunctionFrom (fun x hx => False.elim (not_mem_empty x hx)),
        graph_isInjective (fun x _ hx _ _ => False.elim (not_mem_empty x hx))⟩, ?_⟩
      intro x hx
      exact False.elim (not_mem_empty x hx)
  · intro n hn ih
    rw [backAndForthStage_succ r s P Q eP eQ hn]
    exact (backAndForthRound_spec hP hQ hnoP hnoQ heP heQ ih hn).1

/-- **Source:** Jech, Chapter 4, increasing approximations in Theorem 4.3(i), p.38.
**Statement:** Every stage graph is a subset of its successor graph.
**Proof:** Use the graph inclusion from the complete round specification.
**Formalization:** Set inclusion means all already defined pairs are retained. -/
theorem backAndForthStage_subset_succ {r s : V → V → Prop} {P Q eP eQ : V}
    (hP : IsDenseOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hnoP : HasNoEndpoints r P) (hnoQ : HasNoEndpoints s Q)
    (heP : IsFunctionOnto eP omega P) (heQ : IsFunctionOnto eQ omega Q)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    backAndForthStage r s P Q eP eQ n ⊆ˢ backAndForthStage r s P Q eP eQ (vsucc n) := by
  rw [backAndForthStage_succ r s P Q eP eQ hn]
  exact (backAndForthRound_spec hP hQ hnoP hnoQ heP heQ
    (backAndForthStage_spec hP hQ hnoP hnoQ heP heQ hn) hn).2.1

/-- **Source:** Jech, Chapter 4, increasing approximations in Theorem 4.3(i), p.38.
**Statement:** An earlier finite stage graph is contained in every later one.
**Proof:** Induct through successive stage inclusions.
**Formalization:** External natural indices faithfully name the internal numerals. -/
theorem backAndForthStage_mono {r s : V → V → Prop} {P Q eP eQ : V}
    (hP : IsDenseOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hnoP : HasNoEndpoints r P) (hnoQ : HasNoEndpoints s Q)
    (heP : IsFunctionOnto eP omega P) (heQ : IsFunctionOnto eQ omega Q)
    {m n : Nat} (hmn : m ≤ n) :
    backAndForthStage r s P Q eP eQ (vnat m) ⊆ˢ backAndForthStage r s P Q eP eQ (vnat n) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Subset.refl _
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with h | h
    · intro p hp
      exact backAndForthStage_subset_succ hP hQ hnoP hnoQ heP heQ
        (vnat_mem_omega n) p (ih h p hp)
    · subst m
      exact Subset.refl _


/-- **Source:** Jech, Chapter 4, limiting graph in Theorem 4.3(i), p.38.
**Definition:** The back-and-forth map is the union of the internal set of
all finite stage graphs.
**Rationale:** Every pair assigned at any finite stage is retained.
**Formalization:** Replacement on omega and Union form an actual set of pairs. -/
noncomputable def backAndForthMap (r s : V → V → Prop) (P Q eP eQ : V) : V :=
  sUnion (image (backAndForthStage r s P Q eP eQ) omega)

/-- **Source:** Jech, Chapter 4, limiting graph in Theorem 4.3(i), p.38.
**Statement:** Membership in the union graph means membership in some finite stage.
**Proof:** Expand image and union membership.
**Formalization:** The witnessing index belongs to the internal omega. -/
theorem mem_backAndForthMap {r s : V → V → Prop} {P Q eP eQ p : V} :
    p ∈ˢ backAndForthMap r s P Q eP eQ ↔ ∃ n, n ∈ˢ (omega : V) ∧
      p ∈ˢ backAndForthStage r s P Q eP eQ n := by
  constructor
  · intro hp
    obtain ⟨A, hA, hpA⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact ⟨n, hn, hpA⟩
  · rintro ⟨n, hn, hp⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, hp⟩

/-- **Source:** Jech, Chapter 4, common-stage argument in Theorem 4.3(i), p.38.
**Statement:** Any two finite stage graphs are contained in a common stage.
**Proof:** Write both indices as finite numerals and take their maximum.
**Formalization:** The containing stage again has an internal natural index. -/
theorem backAndForthStage_directed {r s : V → V → Prop} {P Q eP eQ n m : V}
    (hP : IsDenseOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hnoP : HasNoEndpoints r P) (hnoQ : HasNoEndpoints s Q)
    (heP : IsFunctionOnto eP omega P) (heQ : IsFunctionOnto eQ omega Q)
    (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    ∃ k, k ∈ˢ (omega : V) ∧
      backAndForthStage r s P Q eP eQ n ⊆ˢ backAndForthStage r s P Q eP eQ k ∧
      backAndForthStage r s P Q eP eQ m ⊆ˢ backAndForthStage r s P Q eP eQ k := by
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp hn
  obtain ⟨j, rfl⟩ := mem_omega_iff.mp hm
  exact ⟨vnat (max i j), vnat_mem_omega _,
    backAndForthStage_mono hP hQ hnoP hnoQ heP heQ (Nat.le_max_left i j),
    backAndForthStage_mono hP hQ hnoP hnoQ heP heQ (Nat.le_max_right i j)⟩

/-- **Source:** Jech, Chapter 4, Theorem 4.3(i), p.38, construction with given enumerations.
**Statement:** The union produced by back-and-forth is an order isomorphism
between the two dense endpoint-free orders.
**Proof:** Common finite stages prove graph functionality, injectivity, and
order equivalence. The forward and backward obligations prove totality and
surjectivity on the two enumerated carriers.
**Formalization:** The witness is the constructed internal union graph.
**Axiom note:** Every recursive insertion uses a least enumeration index. -/
theorem backAndForthMap_isomorphism {r s : V → V → Prop} {P Q eP eQ : V}
    (hP : IsDenseOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hnoP : HasNoEndpoints r P) (hnoQ : HasNoEndpoints s Q)
    (heP : IsFunctionOnto eP omega P) (heQ : IsFunctionOnto eQ omega Q) :
    IsOrderIsomorphism r s P Q (backAndForthMap r s P Q eP eQ) := by
  let F := backAndForthMap r s P Q eP eQ
  let G := backAndForthStage r s P Q eP eQ
  have hG : ∀ n, n ∈ˢ (omega : V) → IsFinitePartialOrderIso r s P Q (G n) :=
    fun _ hn => backAndForthStage_spec hP hQ hnoP hnoQ heP heQ hn
  have hGF : ∀ n, n ∈ˢ (omega : V) → G n ⊆ˢ F :=
    fun n hn p hp => mem_backAndForthMap.mpr ⟨n, hn, hp⟩
  have hdir : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) →
      ∃ k, k ∈ˢ (omega : V) ∧ G n ⊆ˢ G k ∧ G m ⊆ˢ G k :=
    fun _ hn _ hm => backAndForthStage_directed hP hQ hnoP hnoQ heP heQ hn hm
  have hfunc : IsFunction F := by
    constructor
    · intro p hp
      obtain ⟨n, hn, hpn⟩ := mem_backAndForthMap.mp hp
      exact (hG n hn).embedding.1.1.1.1 p hpn
    · intro x y z hxy hxz
      obtain ⟨n, hn, hnxy⟩ := mem_backAndForthMap.mp hxy
      obtain ⟨m, hm, hmxz⟩ := mem_backAndForthMap.mp hxz
      obtain ⟨k, hk, hnk, hmk⟩ := hdir n hn m hm
      exact (hG k hk).embedding.1.1.1.2 x y z (hnk _ hnxy) (hmk _ hmxz)
  have hinj : IsInjective F := by
    intro x y z hxz hyz
    obtain ⟨n, hn, hnxz⟩ := mem_backAndForthMap.mp hxz
    obtain ⟨m, hm, hmyz⟩ := mem_backAndForthMap.mp hyz
    obtain ⟨k, hk, hnk, hmk⟩ := hdir n hn m hm
    exact (hG k hk).embedding.1.2 x y z (hnk _ hnxz) (hmk _ hmyz)
  have hrequests : ∀ n, n ∈ˢ (omega : V) →
      value eP n ∈ˢ dom (G (vsucc n)) ∧ value eQ n ∈ˢ ran (G (vsucc n)) := by
    intro n hn
    have hr := (backAndForthRound_spec hP hQ hnoP hnoQ heP heQ (hG n hn) hn).2.2
    simpa only [G, backAndForthStage_succ r s P Q eP eQ hn] using hr
  have hd : dom F = P := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hp⟩ := mem_dom.mp hx
      obtain ⟨n, hn, hpn⟩ := mem_backAndForthMap.mp hp
      exact (hG n hn).domain_subset x (mem_dom.mpr ⟨y, hpn⟩)
    · intro hx
      obtain ⟨n, hn, hnx⟩ := surjection_value_surjective heP hx
      exact hnx ▸ dom_mono (hGF (vsucc n) (vsucc_mem_omega hn)) _ (hrequests n hn).1
  have hr : ran F = Q := by
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hp⟩ := mem_ran.mp hy
      obtain ⟨n, hn, hpn⟩ := mem_backAndForthMap.mp hp
      exact (hG n hn).embedding.1.1.2.2 y (mem_ran.mpr ⟨x, hpn⟩)
    · intro hy
      obtain ⟨n, hn, hny⟩ := surjection_value_surjective heQ hy
      obtain ⟨x, hxy⟩ := mem_ran.mp ((hrequests n hn).2)
      exact hny ▸ mem_ran.mpr ⟨x, hGF (vsucc n) (vsucc_mem_omega hn) _ hxy⟩
  refine ⟨⟨⟨hfunc, hd, fun y hy => hr ▸ hy⟩, hinj, hr⟩, ?_⟩
  intro x hx y hy
  have hpx := pair_value_mem hfunc (hd.symm ▸ hx)
  have hpy := pair_value_mem hfunc (hd.symm ▸ hy)
  obtain ⟨n, hn, hnx⟩ := mem_backAndForthMap.mp hpx
  obtain ⟨m, hm, hmy⟩ := mem_backAndForthMap.mp hpy
  obtain ⟨k, hk, hnk, hmk⟩ := hdir n hn m hm
  have hxk := hnk _ hnx
  have hyk := hmk _ hmy
  have hxdom : x ∈ˢ dom (G k) := mem_dom.mpr ⟨value F x, hxk⟩
  have hydom : y ∈ˢ dom (G k) := mem_dom.mpr ⟨value F y, hyk⟩
  have hc := (hG k hk).embedding.2 x hxdom y hydom
  rw [value_eq_of_pair (hG k hk).embedding.1.1.1 hxk,
    value_eq_of_pair (hG k hk).embedding.1.1.1 hyk] at hc
  exact hc

/-- **Source:** Jech, Chapter 4, Theorem 4.3(i), Cantor, p.38.
**Statement:** Any two countable dense linear orders without endpoints are isomorphic.
**Proof:** Invert their counting bijections to obtain omega enumerations, and
apply the verified back-and-forth construction.
**Formalization:** Countable means equinumerous with omega; the resulting
isomorphism is an internal graph in the original set universe. -/
theorem countable_dense_orders_isomorphic {r s : V → V → Prop} {P Q : V}
    (hP : IsDenseOrderOn r P) (hQ : IsDenseOrderOn s Q)
    (hnoP : HasNoEndpoints r P) (hnoQ : HasNoEndpoints s Q)
    (hcP : CountableSet P) (hcQ : CountableSet Q) : OrderIsomorphic r s P Q := by
  obtain ⟨p, hp⟩ := hcP
  obtain ⟨q, hq⟩ := hcQ
  have hep := inverse_isBijectionFrom hp
  have heq := inverse_isBijectionFrom hq
  exact ⟨_, backAndForthMap_isomorphism hP hQ hnoP hnoQ
    ⟨hep.1, hep.2.2⟩ ⟨heq.1, heq.2.2⟩⟩

end Jech.Chapter04
