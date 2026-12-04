import Jech.Chapter05.InternalFields
import Jech.Chapter05.Zorn

/-!
# Partial field embeddings and Zorn's lemma

A partial field embedding has a subfield as its domain. Its graph is a subset
of the Cartesian product of the two field carriers. We can therefore form
the set of all such graphs by Separation. Compatible graphs in a chain
have a union. Operations and single-valuedness can be checked in individual
chain members, since any two pairs of the union belong to a common member.

If every graph with a missing input can be strictly extended, a maximal
graph is defined on the whole source field. Keeping a fixed base graph
inside all the candidates ensures that the final embedding respects the
specified maps of the base field.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic closure application of Zorn, p. 50.
**Definition:** An injective graph between subfields of fixed internal fields, preserving the field operations.
**Rationale:** Field operations on the source domain are witnessed by their resulting pairs, including reciprocals.
**Formalization:** The function graph and its domain are actual internal sets. -/
structure IsFieldPartialEmbedding (F G : InternalField V) (g : V) : Prop where
  bound : g ⊆ˢ prod F.carrier G.carrier
  function : IsFunction g
  injective : ∀ {x y z : V}, kpair x z ∈ˢ g → kpair y z ∈ˢ g → x = y
  zero : kpair (0 : F.Point).val (0 : G.Point).val ∈ˢ g
  one : kpair (1 : F.Point).val (1 : G.Point).val ∈ˢ g
  add : ∀ {x y : F.Point} {a b : G.Point}, kpair x.val a.val ∈ˢ g →
    kpair y.val b.val ∈ˢ g → kpair (x + y).val (a + b).val ∈ˢ g
  mul : ∀ {x y : F.Point} {a b : G.Point}, kpair x.val a.val ∈ˢ g →
    kpair y.val b.val ∈ˢ g → kpair (x * y).val (a * b).val ∈ˢ g
  neg : ∀ {x : F.Point} {a : G.Point}, kpair x.val a.val ∈ˢ g →
    kpair (-x).val (-a).val ∈ˢ g
  inv : ∀ {x : F.Point} {a : G.Point}, kpair x.val a.val ∈ˢ g →
    kpair (x⁻¹).val (a⁻¹).val ∈ˢ g

namespace IsFieldPartialEmbedding

variable {F G : InternalField V} {g : V}

/-- **Source:** Jech, Chapter 5, bounded partial embeddings in the algebraic closure application, p. 50.
**Statement:** The domain of a partial field embedding is contained in the source field.
**Proof:** A pair witnessing domain membership lies in the bounded Cartesian product.
**Formalization:** Domain membership is the first projection of the actual internal graph. -/
theorem domain_subset (h : IsFieldPartialEmbedding F G g) : dom g ⊆ˢ F.carrier := by
  intro x hx
  obtain ⟨y, hy⟩ := mem_dom.mp hx
  exact (kpair_mem_prod.mp (h.bound _ hy)).1

private theorem pair_closed {C : V}
    (hchain : ∀ f, f ∈ˢ C → ∀ e, e ∈ˢ C → f ⊆ˢ e ∨ e ⊆ˢ f)
    {p q : V} (hp : p ∈ˢ sUnion C) (hq : q ∈ˢ sUnion C) :
    ∃ e, e ∈ˢ C ∧ p ∈ˢ e ∧ q ∈ˢ e := by
  obtain ⟨a, ha, hpa⟩ := mem_sUnion.mp hp
  obtain ⟨b, hb, hqb⟩ := mem_sUnion.mp hq
  rcases hchain a ha b hb with hab | hba
  · exact ⟨b, hb, hab _ hpa, hqb⟩
  · exact ⟨a, ha, hpa, hba _ hqb⟩

/-- **Source:** Jech, Chapter 5, chain upper bounds for the algebraic closure application, p. 50.
**Statement:** The union of a nonempty inclusion chain of partial embeddings is a partial embedding.
**Proof:** Both inputs of every binary law occur together in a chain member, and unary laws are witnessed in any member containing the input.
**Formalization:** The upper bound is the actual set union of the graphs. -/
theorem chain_union {C : V}
    (hne : ∃ e, e ∈ˢ C) (hembed : ∀ e, e ∈ˢ C → IsFieldPartialEmbedding F G e)
    (hchain : ∀ f, f ∈ˢ C → ∀ e, e ∈ˢ C → f ⊆ˢ e ∨ e ⊆ˢ f) :
    IsFieldPartialEmbedding F G (sUnion C) := by
  obtain ⟨e₀, he₀⟩ := hne
  refine {
    bound := ?_
    function := ⟨?_, ?_⟩
    injective := ?_
    zero := mem_sUnion.mpr ⟨e₀, he₀, (hembed e₀ he₀).zero⟩
    one := mem_sUnion.mpr ⟨e₀, he₀, (hembed e₀ he₀).one⟩
    add := ?_
    mul := ?_
    neg := ?_
    inv := ?_ }
  · intro q hq
    obtain ⟨e, he, hq⟩ := mem_sUnion.mp hq
    exact (hembed e he).bound _ hq
  · intro q hq
    obtain ⟨e, he, hq⟩ := mem_sUnion.mp hq
    exact (hembed e he).function.1 q hq
  · intro x y z hx hy
    obtain ⟨e, he, hx, hy⟩ := pair_closed hchain hx hy
    exact (hembed e he).function.2 x y z hx hy
  · intro x y z hx hy
    obtain ⟨e, he, hx, hy⟩ := pair_closed hchain hx hy
    exact (hembed e he).injective hx hy
  · intro x y a b hx hy
    obtain ⟨e, he, hx, hy⟩ := pair_closed hchain hx hy
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).add (x := x) (y := y) (a := a) (b := b) hx hy⟩
  · intro x y a b hx hy
    obtain ⟨e, he, hx, hy⟩ := pair_closed hchain hx hy
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).mul (x := x) (y := y) (a := a) (b := b) hx hy⟩
  · intro x a hx
    obtain ⟨e, he, hx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).neg (x := x) (a := a) hx⟩
  · intro x a hx
    obtain ⟨e, he, hx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).inv (x := x) (a := a) hx⟩

/-- **Source:** Jech, Chapter 5, partial embeddings in the algebraic closure application of Zorn, p. 50.
**Statement:** If every extending partial embedding with a missing input can be enlarged to include it, an extending embedding has the whole source as its domain.
**Proof:** Apply Zorn to the bounded family of extending graphs and use the chain union as an upper bound.
**Formalization:** The hypothesis must supply a new graph containing the old graph and the new input. -/
theorem exists_total_of_extend (hAC : AxiomOfChoice V) (hbase : IsFieldPartialEmbedding F G g)
    (extend : ∀ e, IsFieldPartialEmbedding F G e → g ⊆ˢ e →
      ∀ x, x ∈ˢ F.carrier → ¬ x ∈ˢ dom e →
        ∃ f, IsFieldPartialEmbedding F G f ∧ e ⊆ˢ f ∧ x ∈ˢ dom f) :
    ∃ f, IsFieldPartialEmbedding F G f ∧ g ⊆ˢ f ∧ dom f = F.carrier := by
  let P := sep (power (prod F.carrier G.carrier)) (fun e => IsFieldPartialEmbedding F G e ∧ g ⊆ˢ e)
  let r := fun e f : V => e ⊆ˢ f ∧ e ≠ f
  have hmem : ∀ {e}, e ∈ˢ P → IsFieldPartialEmbedding F G e ∧ g ⊆ˢ e :=
    fun he => (mem_sep.mp he).2
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro e f k _ _ _ hef hfk
    refine ⟨Subset.trans hef.1 hfk.1, ?_⟩
    intro he
    exact hef.2 (Subset.antisymm hef.1 (he.symm ▸ hfk.1))
  have hne : ∃ e, e ∈ˢ P :=
    ⟨g, mem_sep.mpr ⟨mem_power.mpr hbase.bound, hbase, fun _ h => h⟩⟩
  have hb : HasChainUpperBounds r P := by
    intro C hC
    have hchain : ∀ e, e ∈ˢ C → ∀ f, f ∈ˢ C → e ⊆ˢ f ∨ f ⊆ˢ e := by
      intro e he f hf
      rcases hC.2.2.trichotomy he hf with hef | h | hfe
      · exact Or.inl hef.1
      · subst f
        exact Or.inl (fun _ h => h)
      · exact Or.inr hfe.1
    have hu := chain_union hC.2.1 (fun e he => (hmem (hC.1 e he)).1) hchain
    obtain ⟨e, he⟩ := hC.2.1
    refine ⟨sUnion C, mem_sep.mpr ⟨mem_power.mpr hu.bound, hu, ?_⟩, ?_⟩
    · exact fun q hq => mem_sUnion.mpr ⟨e, he, (hmem (hC.1 e he)).2 _ hq⟩
    · intro f hf
      by_cases h : f = sUnion C
      · exact Or.inl h
      · exact Or.inr ⟨fun q hq => mem_sUnion.mpr ⟨f, hf, hq⟩, h⟩
  obtain ⟨e, he, hm⟩ := zorn hAC hr hne hb
  obtain ⟨hembed, heg⟩ := hmem he
  refine ⟨e, hembed, heg, Subset.antisymm hembed.domain_subset ?_⟩
  intro x hx
  apply Classical.byContradiction
  intro hn
  obtain ⟨f, hf, hef, hx⟩ := extend e hembed heg x hx hn
  apply hm f (mem_sep.mpr ⟨mem_power.mpr hf.bound, hf, Subset.trans heg hef⟩)
  exact ⟨hef, fun heq => hn (heq.symm ▸ hx)⟩

/-- **Source:** Jech, Chapter 5, partial embeddings in the algebraic closure application, p. 50.
**Statement:** The domain is a subfield of the source.
**Proof:** The graph closure laws supply a pair for each resulting element.
**Formalization:** The subfield carrier is the actual domain set, with operations restricted from the source field. -/
theorem domain_field (h : IsFieldPartialEmbedding F G g) : F.FieldSubset (dom g) := by
  let fromPair : ∀ {x : V}, x ∈ˢ dom g → ∃ y : G.Point, kpair x y.val ∈ˢ g := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact ⟨⟨y, (kpair_mem_prod.mp (h.bound _ hy)).2⟩, hy⟩
  refine ⟨h.domain_subset, mem_dom.mpr ⟨_, h.zero⟩, mem_dom.mpr ⟨_, h.one⟩, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨a, ha⟩ := fromPair hx
    obtain ⟨b, hb⟩ := fromPair hy
    exact mem_dom.mpr ⟨_, h.add (x := x) (y := y) (a := a) (b := b) ha hb⟩
  · intro x y hx hy
    obtain ⟨a, ha⟩ := fromPair hx
    obtain ⟨b, hb⟩ := fromPair hy
    exact mem_dom.mpr ⟨_, h.mul (x := x) (y := y) (a := a) (b := b) ha hb⟩
  · intro x hx
    obtain ⟨a, ha⟩ := fromPair hx
    exact mem_dom.mpr ⟨_, h.neg (x := x) (a := a) ha⟩
  · intro x hx
    obtain ⟨a, ha⟩ := fromPair hx
    exact mem_dom.mpr ⟨_, h.inv (x := x) (a := a) ha⟩

/-- **Source:** Jech, Chapter 5, partial embeddings in the algebraic closure application, p. 50.
**Definition:** The typed embedding represented by the graph, defined on its exact domain.
**Rationale:** This allows the algebraic extension of an internal graph to be carried out using typed field operations.
**Formalization:** The map uses the existing graph value operation on each domain point. -/
noncomputable def toEmbedding (h : IsFieldPartialEmbedding F G g) :
    FieldEmbedding (F.subfield h.domain_field).Point G.Point := by
  let D := F.subfield h.domain_field
  let i := F.subfieldEmbedding h.domain_field
  let f : D.Point → G.Point := fun x =>
    ⟨value g x.val, (kpair_mem_prod.mp (h.bound _ (pair_value_mem h.function x.property))).2⟩
  have hf : ∀ x : D.Point, kpair x.val (f x).val ∈ˢ g :=
    fun x => pair_value_mem h.function x.property
  refine {
    toFun := f
    injective := ?_
    map_zero := ?_
    map_one := ?_
    map_add := ?_
    map_mul := ?_
    map_neg := ?_ }
  · intro x y e
    apply Subtype.ext
    exact h.injective (hf x) (e.symm ▸ hf y)
  · apply Subtype.ext
    have hz := h.zero
    rw [← i.map_zero] at hz
    exact h.function.2 _ _ _ (hf 0) hz
  · apply Subtype.ext
    have ho := h.one
    rw [← i.map_one] at ho
    exact h.function.2 _ _ _ (hf 1) ho
  · intro x y
    apply Subtype.ext
    have he := h.add (x := i x) (y := i y) (a := f x) (b := f y) (hf x) (hf y)
    rw [← i.map_add] at he
    exact h.function.2 _ _ _ (hf (x + y)) he
  · intro x y
    apply Subtype.ext
    have he := h.mul (x := i x) (y := i y) (a := f x) (b := f y) (hf x) (hf y)
    rw [← i.map_mul] at he
    exact h.function.2 _ _ _ (hf (x * y)) he
  · intro x
    apply Subtype.ext
    have he := h.neg (x := i x) (a := f x) (hf x)
    rw [← i.map_neg] at he
    exact h.function.2 _ _ _ (hf (-x)) he

/-- **Source:** Jech, Chapter 5, partial embeddings in the algebraic closure application, p. 50.
**Statement:** Evaluation of the typed embedding agrees with each pair in the graph.
**Proof:** The value of a function is uniquely determined by its pair.
**Formalization:** The domain membership proof is taken from the given pair. -/
theorem toEmbedding_val (h : IsFieldPartialEmbedding F G g) {x y : V} (hxy : kpair x y ∈ˢ g) :
    (h.toEmbedding ⟨x, mem_dom.mpr ⟨y, hxy⟩⟩).val = y :=
  value_eq_of_pair h.function hxy

/-- **Source:** Jech, Chapter 5, completing a partial embedding, p. 50.
**Definition:** A partial field embedding with full domain defines a total field embedding.
**Rationale:** The domain equality lets us evaluate directly at any source field element.
**Formalization:** The witnesses of the field laws are the corresponding preserved graph pairs. -/
noncomputable def totalEmbedding (h : IsFieldPartialEmbedding F G g) (hdom : dom g = F.carrier) :
    FieldEmbedding F.Point G.Point := by
  let f : F.Point → G.Point := fun x =>
    ⟨value g x.val, (kpair_mem_prod.mp (h.bound _
      (pair_value_mem h.function (hdom.symm ▸ x.property)))).2⟩
  have hf : ∀ x : F.Point, kpair x.val (f x).val ∈ˢ g :=
    fun x => pair_value_mem h.function (hdom.symm ▸ x.property)
  exact {
    toFun := f
    injective := fun x y e => Subtype.ext (h.injective (hf x) (e.symm ▸ hf y))
    map_zero := Subtype.ext (h.function.2 _ _ _ (hf 0) h.zero)
    map_one := Subtype.ext (h.function.2 _ _ _ (hf 1) h.one)
    map_add := fun x y => Subtype.ext (h.function.2 _ _ _ (hf (x + y))
      (h.add (x := x) (y := y) (a := f x) (b := f y) (hf x) (hf y)))
    map_mul := fun x y => Subtype.ext (h.function.2 _ _ _ (hf (x * y))
      (h.mul (x := x) (y := y) (a := f x) (b := f y) (hf x) (hf y)))
    map_neg := fun x => Subtype.ext (h.function.2 _ _ _ (hf (-x))
      (h.neg (x := x) (a := f x) (hf x))) }

/-- **Source:** Jech, Chapter 5, completing a partial embedding, p. 50.
**Statement:** The total embedding sends each graph input to its matching graph output.
**Proof:** A graph pair determines the value.
**Formalization:** The source point may be any member of the whole source field. -/
theorem totalEmbedding_val (h : IsFieldPartialEmbedding F G g) (hdom : dom g = F.carrier)
    {x : F.Point} {y : V} (hxy : kpair x.val y ∈ˢ g) : (h.totalEmbedding hdom x).val = y :=
  value_eq_of_pair h.function hxy

variable {D : Type u} [Lean.Grind.Field D]

/-- **Source:** Jech, Chapter 5, partial embeddings in the algebraic closure application, p. 50.
**Definition:** Two embeddings of a common field give the graph identifying their images.
**Rationale:** This construction supplies both the initial base graph and the graph of a one-element extension.
**Formalization:** The graph is separated from the Cartesian product of the two internal carriers. -/
noncomputable def fromEmbeddings (i : FieldEmbedding D F.Point) (j : FieldEmbedding D G.Point) : V :=
  sep (prod F.carrier G.carrier) (fun p => ∃ z : D, p = kpair (i z).val (j z).val)

/-- **Source:** Jech, Chapter 5, partial embeddings in the algebraic closure application, p. 50.
**Statement:** The pairs in the graph induced by two embeddings are exactly their matching values.
**Proof:** Take the common input as a witness and use injectivity of the internal ordered-pair coding.
**Formalization:** The witness belongs to the common field subtype while the graph entries are sets. -/
theorem mem_fromEmbeddings {i : FieldEmbedding D F.Point} {j : FieldEmbedding D G.Point} {x y : V} :
    kpair x y ∈ˢ fromEmbeddings i j ↔ ∃ z : D, x = (i z).val ∧ y = (j z).val := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (mem_sep.mp h).2
    exact ⟨z, kpair_inj hz⟩
  · rintro ⟨z, rfl, rfl⟩
    exact mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨(i z).property, (j z).property⟩, z, rfl⟩

/-- **Source:** Jech, Chapter 5, partial embeddings in the algebraic closure application, p. 50.
**Statement:** The graph matching two images is a partial field embedding.
**Proof:** Both embeddings are injective and preserve field operations.
**Formalization:** The two inverse laws follow from preservation of the multiplicative unit and injectivity of the field embeddings. -/
theorem fromEmbeddings_isPartial (i : FieldEmbedding D F.Point) (j : FieldEmbedding D G.Point) :
    IsFieldPartialEmbedding F G (fromEmbeddings i j) := by
  refine {
    bound := sep_subset
    function := ⟨?_, ?_⟩
    injective := ?_
    zero := mem_fromEmbeddings.mpr ⟨0, congrArg Subtype.val i.map_zero.symm,
      congrArg Subtype.val j.map_zero.symm⟩
    one := mem_fromEmbeddings.mpr ⟨1, congrArg Subtype.val i.map_one.symm,
      congrArg Subtype.val j.map_one.symm⟩
    add := ?_
    mul := ?_
    neg := ?_
    inv := ?_ }
  · intro q hq
    obtain ⟨z, rfl⟩ := (mem_sep.mp hq).2
    exact ⟨_, _, rfl⟩
  · intro x y z hxy hxz
    obtain ⟨a, hx, hy⟩ := mem_fromEmbeddings.mp hxy
    obtain ⟨b, hx', hz⟩ := mem_fromEmbeddings.mp hxz
    have hab := i.injective (Subtype.ext (hx.symm.trans hx'))
    exact hy.trans (hab ▸ hz.symm)
  · intro x y z hxz hyz
    obtain ⟨a, hx, hz⟩ := mem_fromEmbeddings.mp hxz
    obtain ⟨b, hy, hz'⟩ := mem_fromEmbeddings.mp hyz
    have hab := j.injective (Subtype.ext (hz.symm.trans hz'))
    exact hx.trans (hab ▸ hy.symm)
  · intro x y a b hx hy
    obtain ⟨s, hx₁, ha⟩ := mem_fromEmbeddings.mp hx
    obtain ⟨t, hy₁, hb⟩ := mem_fromEmbeddings.mp hy
    have hx₂ : x = i s := Subtype.ext hx₁
    have hy₂ : y = i t := Subtype.ext hy₁
    have ha₂ : a = j s := Subtype.ext ha
    have hb₂ : b = j t := Subtype.ext hb
    subst x; subst y; subst a; subst b
    exact mem_fromEmbeddings.mpr ⟨s + t, congrArg Subtype.val (i.map_add s t).symm,
      congrArg Subtype.val (j.map_add s t).symm⟩
  · intro x y a b hx hy
    obtain ⟨s, hx₁, ha⟩ := mem_fromEmbeddings.mp hx
    obtain ⟨t, hy₁, hb⟩ := mem_fromEmbeddings.mp hy
    have hx₂ : x = i s := Subtype.ext hx₁
    have hy₂ : y = i t := Subtype.ext hy₁
    have ha₂ : a = j s := Subtype.ext ha
    have hb₂ : b = j t := Subtype.ext hb
    subst x; subst y; subst a; subst b
    exact mem_fromEmbeddings.mpr ⟨s * t, congrArg Subtype.val (i.map_mul s t).symm,
      congrArg Subtype.val (j.map_mul s t).symm⟩
  · intro x a hx
    obtain ⟨s, hx₁, ha⟩ := mem_fromEmbeddings.mp hx
    have hx₂ : x = i s := Subtype.ext hx₁
    have ha₂ : a = j s := Subtype.ext ha
    subst x; subst a
    exact mem_fromEmbeddings.mpr ⟨-s, congrArg Subtype.val (i.map_neg s).symm,
      congrArg Subtype.val (j.map_neg s).symm⟩
  · intro x a hx
    obtain ⟨s, hx₁, ha⟩ := mem_fromEmbeddings.mp hx
    have hx₂ : x = i s := Subtype.ext hx₁
    have ha₂ : a = j s := Subtype.ext ha
    subst x; subst a
    exact mem_fromEmbeddings.mpr ⟨s⁻¹, congrArg Subtype.val (i.map_inv s).symm,
      congrArg Subtype.val (j.map_inv s).symm⟩

end IsFieldPartialEmbedding
end Jech.Chapter05
