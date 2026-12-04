import Jech.Chapter05.Zorn

/-!
# Compatible operation graphs along a chain

Take the union of a family of functions when the graphs are ordered by
inclusion. A pair of competing outputs lies in a single graph, so the union
is a function. Its domain and range are the respective unions of the
domains and ranges. In a chain of carriers, every pair of elements lies
together in a stage, which lets binary operations retain the exact
Cartesian-product domain.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** The union of the sets in a bounded family.
**Rationale:** Chain bounds use the union of the carrier and of each operation graph.
**Formalization:** Restricted Replacement forms the family of values before taking its union. -/
noncomputable def familyUnion (C : V) (A : V → V) : V := sUnion (image A C)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Members of a family union are the members of some stage.
**Proof:** Expand union and Replacement-image membership.
**Formalization:** The stage belongs to the actual index set. -/
theorem mem_familyUnion {C x : V} {A : V → V} :
    x ∈ˢ familyUnion C A ↔ ∃ c, c ∈ˢ C ∧ x ∈ˢ A c := by
  constructor
  · intro hx
    obtain ⟨B, hB, hx⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hB
    exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    exact mem_sUnion.mpr ⟨A c, mem_image.mpr ⟨c, hc, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A family union of comparable function graphs is a function
between the unions of the stated domains and codomain bounds.
**Proof:** Compare the stages containing two candidate outputs. For the
domain and range conditions, use the exact function data of one stage.
**Formalization:** The union is an actual graph. Its domain can be empty. -/
theorem familyUnion_isFunctionFrom {C : V} {f A B : V → V}
    (hf : ∀ c, c ∈ˢ C → IsFunctionFrom (f c) (A c) (B c))
    (hcompare : ∀ c d, c ∈ˢ C → d ∈ˢ C → f c ⊆ˢ f d ∨ f d ⊆ˢ f c) :
    IsFunctionFrom (familyUnion C f) (familyUnion C A) (familyUnion C B) := by
  constructor
  · constructor
    · intro p hp
      obtain ⟨c, hc, hp⟩ := mem_familyUnion.mp hp
      exact (hf c hc).1.1 p hp
    · intro x y z hy hz
      obtain ⟨c, hc, hy⟩ := mem_familyUnion.mp hy
      obtain ⟨d, hd, hz⟩ := mem_familyUnion.mp hz
      rcases hcompare c d hc hd with h | h
      · exact (hf d hd).1.2 x y z (h _ hy) hz
      · exact (hf c hc).1.2 x y z hy (h _ hz)
  · constructor
    · apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := mem_dom.mp hx
        obtain ⟨c, hc, hy⟩ := mem_familyUnion.mp hy
        refine mem_familyUnion.mpr ⟨c, hc, ?_⟩
        rw [← (hf c hc).2.1]
        exact mem_dom.mpr ⟨y, hy⟩
      · intro hx
        obtain ⟨c, hc, hx⟩ := mem_familyUnion.mp hx
        rw [← (hf c hc).2.1] at hx
        obtain ⟨y, hy⟩ := mem_dom.mp hx
        exact mem_dom.mpr ⟨y, mem_familyUnion.mpr ⟨c, hc, hy⟩⟩
    · intro y hy
      obtain ⟨x, hx⟩ := mem_ran.mp hy
      obtain ⟨c, hc, hx⟩ := mem_familyUnion.mp hx
      exact mem_familyUnion.mpr ⟨c, hc, (hf c hc).2.2 y (mem_ran.mpr ⟨x, hx⟩)⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Two points of a union of comparable sets occur in one stage.
**Proof:** Choose membership witnesses for both points and use the larger stage.
**Formalization:** This concerns two actual members of the internal union. -/
theorem locateTwo_familyUnion {C x y : V} {A : V → V}
    (hcompare : ∀ c d, c ∈ˢ C → d ∈ˢ C → A c ⊆ˢ A d ∨ A d ⊆ˢ A c)
    (hx : x ∈ˢ familyUnion C A) (hy : y ∈ˢ familyUnion C A) :
    ∃ c, c ∈ˢ C ∧ x ∈ˢ A c ∧ y ∈ˢ A c := by
  obtain ⟨c, hc, hx⟩ := mem_familyUnion.mp hx
  obtain ⟨d, hd, hy⟩ := mem_familyUnion.mp hy
  rcases hcompare c d hc hd with h | h
  · exact ⟨d, hd, h _ hx, hy⟩
  · exact ⟨c, hc, hx, h _ hy⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Three points of a union of comparable sets occur in one stage.
**Proof:** First put two points together, then compare with a stage for the third point.
**Formalization:** No common stage for an infinite sequence of arguments is asserted. -/
theorem locateThree_familyUnion {C x y z : V} {A : V → V}
    (hcompare : ∀ c d, c ∈ˢ C → d ∈ˢ C → A c ⊆ˢ A d ∨ A d ⊆ˢ A c)
    (hx : x ∈ˢ familyUnion C A) (hy : y ∈ˢ familyUnion C A) (hz : z ∈ˢ familyUnion C A) :
    ∃ c, c ∈ˢ C ∧ x ∈ˢ A c ∧ y ∈ˢ A c ∧ z ∈ˢ A c := by
  obtain ⟨c, hc, hx, hy⟩ := locateTwo_familyUnion hcompare hx hy
  obtain ⟨d, hd, hz⟩ := mem_familyUnion.mp hz
  rcases hcompare c d hc hd with h | h
  · exact ⟨d, hd, h _ hx, h _ hy, hz⟩
  · exact ⟨c, hc, hx, hy, h _ hz⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The union of the squares of comparable carriers is the square
of the union.
**Proof:** Put both coordinates in a common stage for the reverse inclusion.
**Formalization:** The square is the internal Cartesian product. -/
theorem familyUnion_prod_self {C : V} {A : V → V}
    (hcompare : ∀ c d, c ∈ˢ C → d ∈ˢ C → A c ⊆ˢ A d ∨ A d ⊆ˢ A c) :
    familyUnion C (fun c => prod (A c) (A c)) =
      prod (familyUnion C A) (familyUnion C A) := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨c, hc, hp⟩ := mem_familyUnion.mp hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    exact kpair_mem_prod.mpr ⟨mem_familyUnion.mpr ⟨c, hc, ha⟩, mem_familyUnion.mpr ⟨c, hc, hb⟩⟩
  · intro hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    obtain ⟨c, hc, ha, hb⟩ := locateTwo_familyUnion hcompare ha hb
    exact mem_familyUnion.mpr ⟨c, hc, kpair_mem_prod.mpr ⟨ha, hb⟩⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A larger function graph preserves the values of a smaller
function at elements of its domain.
**Proof:** Transfer the graph pair for the old value and use functionality.
**Formalization:** The larger graph can have a larger domain. -/
theorem value_eq_of_graphSubset {f g A B x : V} (hf : IsFunctionFrom f A B)
    (hg : IsFunction g) (hfg : f ⊆ˢ g) (hx : x ∈ˢ A) :
    value f x = value g x := by
  exact (value_eq_of_pair hg (hfg _ (pair_value_mem hf.1 (hf.2.1.symm ▸ hx)))).symm

end Jech.Chapter05.FieldGraph
