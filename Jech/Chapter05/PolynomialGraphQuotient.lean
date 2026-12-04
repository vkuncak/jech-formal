import Jech.Chapter01.Partitions
import Jech.Chapter02.OrderIsomorphisms
import Jech.Chapter02.GeometricOrders

/-!
# Graphs of operations on a quotient

An equivalence relation on a set gives an actual set of equivalence
classes. An operation that respects equivalence induces an operation
on these classes. We form the new graph by retaining the pairs for
which suitable representatives exist. Single-valuedness of the graph
comes from compatibility, without a choice of one representative from
each class.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
universe u
variable {V : Type u} [SetTheory V]

namespace GraphQuotient

/-- **Source:** Jech, Chapter 1, p. 11, functions, and Chapter 5, p. 50, quotient operations.
**Statement:** A relation inside a product is a function between the two factors
when every input in the first factor has a unique output.
**Proof:** The product bound specifies the coordinates and totality gives the reverse domain inclusion.
**Formalization:** This criterion keeps the graph and both carriers internal. -/
theorem functionFrom_of_bounded {F A B : V}
    (hF : F ⊆ˢ prod A B)
    (ht : ∀ x, x ∈ˢ A → ∃ y, kpair x y ∈ˢ F)
    (hu : ∀ x y z, kpair x y ∈ˢ F → kpair x z ∈ˢ F → y = z) :
    IsFunctionFrom F A B := by
  refine ⟨⟨(prod_isRelation A B).mono hF, hu⟩, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · rintro hx
      obtain ⟨y, hy⟩ := mem_dom.mp hx
      exact (kpair_mem_prod.mp (hF _ hy)).1
    · exact fun hx => mem_dom.mpr (ht x hx)
  · intro y hy
    obtain ⟨x, hx⟩ := mem_ran.mp hy
    exact (kpair_mem_prod.mp (hF _ hx)).2

private theorem class_mem {R A x : V} (hx : x ∈ˢ A) :
    equivClass R A x ∈ˢ quotient R A :=
  mem_quotient.mpr ⟨x, hx, rfl⟩

/-- **Source:** Jech, Chapter 1, p. 12, quotient, and Chapter 5, p. 50, adjoining a root.
**Definition:** The projection sends a point of the carrier to its equivalence class.
**Rationale:** Each class is recovered from its points.
**Formalization:** The graph is separated from the product of carrier and quotient. -/
noncomputable def projection (R A : V) : V :=
  sep (prod A (quotient R A))
    (fun q => pairSecond q = equivClass R A (pairFirst q))

private theorem mem_projection {R A x C : V} :
    kpair x C ∈ˢ projection R A ↔ (x ∈ˢ A ∧ C ∈ˢ quotient R A) ∧ C = equivClass R A x := by
  simp only [projection, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 1, p. 12, and Chapter 5, p. 50.
**Statement:** The projection is a function from the carrier onto its quotient.
**Proof:** Each point has exactly one class and each class has a representative.
**Formalization:** Both the domain and the range are equalities of internal sets. -/
theorem projection_isFunctionOnto (R A : V) :
    IsFunctionOnto (projection R A) A (quotient R A) := by
  have h := functionFrom_of_bounded (F := projection R A)
    sep_subset (fun x hx => ⟨equivClass R A x, mem_projection.mpr ⟨⟨hx, class_mem hx⟩, rfl⟩⟩)
    (fun _ _ _ hy hz => (mem_projection.mp hy).2.trans (mem_projection.mp hz).2.symm)
  refine ⟨h, ?_⟩
  apply ext
  intro C
  constructor
  · exact h.2.2 _
  · intro hC
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hC
    exact mem_ran.mpr ⟨x, mem_projection.mpr ⟨⟨hx, class_mem hx⟩, rfl⟩⟩

/-- **Source:** Jech, Chapter 1, p. 12, and Chapter 5, p. 50.
**Statement:** The value of the projection is the class of the given point.
**Proof:** The corresponding graph pair lies in the separated product.
**Formalization:** The equation applies on the projection's exact domain. -/
theorem projection_value {R A x : V} (hx : x ∈ˢ A) :
    value (projection R A) x = equivClass R A x :=
  value_eq_of_pair (projection_isFunctionOnto R A).1.1
    (mem_projection.mpr ⟨⟨hx, class_mem hx⟩, rfl⟩)

/-- **Source:** Jech, Chapter 5, p. 50, evaluation at an adjoined root.
**Definition:** The candidate factor of a graph through a quotient sends a class
to the images of its representatives.
**Rationale:** If the original function is constant on classes these images coincide.
**Formalization:** The candidate is separated from the product with the target carrier. -/
noncomputable def lift (R A B f : V) : V :=
  sep (prod (quotient R A) B) fun p =>
    ∃ x, x ∈ˢ A ∧ pairFirst p = equivClass R A x ∧ kpair x (pairSecond p) ∈ˢ f

private theorem mem_lift {R A B f C y : V} :
    kpair C y ∈ˢ lift R A B f ↔
      (C ∈ˢ quotient R A ∧ y ∈ˢ B) ∧
      ∃ x, x ∈ˢ A ∧ C = equivClass R A x ∧ kpair x y ∈ˢ f := by
  simp only [lift, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, p. 50, evaluation at an adjoined root.
**Statement:** A function constant on equivalence classes factors through the quotient.
**Proof:** A representative supplies an output. Related representatives have equal values.
**Formalization:** Factorization is a graph with domain exactly the quotient. -/
theorem lift_isFunctionFrom {R A B f : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f A B)
    (hcompat : ∀ x y, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R → value f x = value f y) :
    IsFunctionFrom (lift R A B f) (quotient R A) B := by
  apply functionFrom_of_bounded sep_subset
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hC
    exact ⟨value f x, mem_lift.mpr ⟨⟨hC, function_value_mem hf hx⟩,
      x, hx, rfl, pair_value_mem hf.1 (hf.2.1.symm ▸ hx)⟩⟩
  · intro C y z hy hz
    obtain ⟨_, x, hx, he, hxy⟩ := mem_lift.mp hy
    obtain ⟨_, w, hw, hE, hwz⟩ := mem_lift.mp hz
    rw [← value_eq_of_pair hf.1 hxy, ← value_eq_of_pair hf.1 hwz]
    exact hcompat x w hx hw ((equivClass_eq_iff hR hx hw).mp (he.symm.trans hE))

/-- **Source:** Jech, Chapter 5, p. 50, evaluation at an adjoined root.
**Statement:** The factor's value on a class is the original value of a representative.
**Proof:** That representative supplies a pair in the factor graph.
**Formalization:** Single-valuedness comes from the class compatibility hypothesis. -/
theorem lift_value {R A B f x : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f A B)
    (hcompat : ∀ x y, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R → value f x = value f y)
    (hx : x ∈ˢ A) :
    value (lift R A B f) (equivClass R A x) = value f x :=
  value_eq_of_pair (lift_isFunctionFrom hR hf hcompat).1
    (mem_lift.mpr ⟨⟨class_mem hx, function_value_mem hf hx⟩,
      x, hx, rfl, pair_value_mem hf.1 (hf.2.1.symm ▸ hx)⟩)

/-- **Source:** Jech, Chapter 5, p. 50, quotient arithmetic.
**Definition:** The unary operation on classes sends each class to the output class
of its representatives.
**Rationale:** This is the factor of the original operation followed by projection.
**Formalization:** The composition and factor are both internal graphs. -/
noncomputable def unary (R A f : V) : V :=
  lift R A (quotient R A) (compose (projection R A) f)

private theorem projection_comp_value {R A f x : V} (hf : IsFunctionFrom f A A)
    (hx : x ∈ˢ A) :
    value (compose (projection R A) f) x = equivClass R A (value f x) := by
  rw [value_compose (projection_isFunctionOnto R A).1.1 hf.1
    (fun z hz => (projection_isFunctionOnto R A).1.2.1.symm ▸ hf.2.2 _ hz)
    (hf.2.1.symm ▸ hx)]
  exact projection_value (function_value_mem hf hx)

private theorem projection_comp_compat {R A f : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f A A)
    (hcompat : ∀ x y, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R →
      kpair (value f x) (value f y) ∈ˢ R) :
    ∀ x y, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R →
      value (compose (projection R A) f) x = value (compose (projection R A) f) y := by
  intro x y hx hy hxy
  rw [projection_comp_value hf hx, projection_comp_value hf hy]
  exact equivClass_eq_of_related hR (function_value_mem hf hx) (function_value_mem hf hy)
    (hcompat x y hx hy hxy)

/-- **Source:** Jech, Chapter 5, p. 50, quotient arithmetic.
**Statement:** A relation-preserving unary operation gives a function on the quotient.
**Proof:** Its composite with projection takes the same value on related points.
**Formalization:** The result is typed on the actual quotient carrier. -/
theorem unary_isFunctionFrom {R A f : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f A A)
    (hcompat : ∀ x y, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R →
      kpair (value f x) (value f y) ∈ˢ R) :
    IsFunctionFrom (unary R A f) (quotient R A) (quotient R A) :=
  lift_isFunctionFrom hR (compose_isFunctionFrom (projection_isFunctionOnto R A).1 hf)
    (projection_comp_compat hR hf hcompat)

/-- **Source:** Jech, Chapter 5, p. 50, quotient arithmetic.
**Statement:** The induced unary operation on a class is the class of the representative's output.
**Proof:** Evaluate the factor and the projection.
**Formalization:** The representative belongs to the original carrier. -/
theorem unary_value {R A f x : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f A A)
    (hcompat : ∀ x y, x ∈ˢ A → y ∈ˢ A → kpair x y ∈ˢ R →
      kpair (value f x) (value f y) ∈ˢ R)
    (hx : x ∈ˢ A) :
    value (unary R A f) (equivClass R A x) = equivClass R A (value f x) :=
  (lift_value hR (compose_isFunctionFrom (projection_isFunctionOnto R A).1 hf)
    (projection_comp_compat hR hf hcompat) hx).trans (projection_comp_value hf hx)

/-- **Source:** Jech, Chapter 5, p. 50, quotient arithmetic.
**Definition:** The candidate binary operation on classes applies the given operation to representatives.
**Rationale:** The resulting class is independent of representatives for a congruence.
**Formalization:** The graph is separated from the bounded product of the two input and one output classes. -/
noncomputable def binary (R A f : V) : V :=
  sep (prod (prod (quotient R A) (quotient R A)) (quotient R A)) fun p =>
    ∃ x, x ∈ˢ A ∧ ∃ y, y ∈ˢ A ∧
      pairFirst p = kpair (equivClass R A x) (equivClass R A y) ∧
      pairSecond p = equivClass R A (value f (kpair x y))

private theorem mem_binary {R A f s C : V} :
    kpair s C ∈ˢ binary R A f ↔
      (s ∈ˢ prod (quotient R A) (quotient R A) ∧ C ∈ˢ quotient R A) ∧
      ∃ x, x ∈ˢ A ∧ ∃ y, y ∈ˢ A ∧
        s = kpair (equivClass R A x) (equivClass R A y) ∧
        C = equivClass R A (value f (kpair x y)) := by
  simp only [binary, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]

private theorem class_pair_mem {R A f x y : V} (hf : IsFunctionFrom f (prod A A) A)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    kpair (kpair (equivClass R A x) (equivClass R A y))
      (equivClass R A (value f (kpair x y))) ∈ˢ binary R A f :=
  mem_binary.mpr ⟨⟨kpair_mem_prod.mpr ⟨class_mem hx, class_mem hy⟩,
    class_mem (function_value_mem hf (kpair_mem_prod.mpr ⟨hx, hy⟩))⟩, x, hx, y, hy, rfl, rfl⟩

/-- **Source:** Jech, Chapter 5, p. 50, quotient arithmetic.
**Statement:** A compatible binary operation gives a function on pairs of quotient elements.
**Proof:** Choose witnesses of the two class memberships, then use compatibility for uniqueness.
**Formalization:** The product of the quotient carrier with itself is the exact function domain. -/
theorem binary_isFunctionFrom {R A f : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f (prod A A) A)
    (hcompat : ∀ x y x' y', x ∈ˢ A → y ∈ˢ A → x' ∈ˢ A → y' ∈ˢ A →
      kpair x x' ∈ˢ R → kpair y y' ∈ˢ R →
      kpair (value f (kpair x y)) (value f (kpair x' y')) ∈ˢ R) :
    IsFunctionFrom (binary R A f) (prod (quotient R A) (quotient R A)) (quotient R A) := by
  apply functionFrom_of_bounded sep_subset
  · intro s hs
    obtain ⟨C, hC, D, hD, rfl⟩ := mem_prod.mp hs
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hC
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hD
    exact ⟨_, class_pair_mem hf hx hy⟩
  · intro s C D hC hD
    obtain ⟨_, x, hx, y, hy, hxs, rfl⟩ := mem_binary.mp hC
    obtain ⟨_, x', hx', y', hy', hxs', rfl⟩ := mem_binary.mp hD
    obtain ⟨hxx', hyy'⟩ := kpair_inj (hxs.symm.trans hxs')
    exact equivClass_eq_of_related hR
      (function_value_mem hf (kpair_mem_prod.mpr ⟨hx, hy⟩))
      (function_value_mem hf (kpair_mem_prod.mpr ⟨hx', hy'⟩))
      (hcompat x y x' y' hx hy hx' hy'
        ((equivClass_eq_iff hR hx hx').mp hxx') ((equivClass_eq_iff hR hy hy').mp hyy'))

/-- **Source:** Jech, Chapter 5, p. 50, quotient arithmetic.
**Statement:** Applying the quotient binary operation to two classes takes the class of
the original operation on their representatives.
**Proof:** Those representatives supply the required pair in the quotient operation graph.
**Formalization:** All projections and applications refer to internal graphs. -/
theorem binary_value {R A f x y : V} (hR : IsEquivalenceOn R A)
    (hf : IsFunctionFrom f (prod A A) A)
    (hcompat : ∀ x y x' y', x ∈ˢ A → y ∈ˢ A → x' ∈ˢ A → y' ∈ˢ A →
      kpair x x' ∈ˢ R → kpair y y' ∈ˢ R →
      kpair (value f (kpair x y)) (value f (kpair x' y')) ∈ˢ R)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    value (binary R A f) (kpair (equivClass R A x) (equivClass R A y)) =
      equivClass R A (value f (kpair x y)) :=
  value_eq_of_pair (binary_isFunctionFrom hR hf hcompat).1 (class_pair_mem hf hx hy)

end GraphQuotient
end Jech.Chapter05
