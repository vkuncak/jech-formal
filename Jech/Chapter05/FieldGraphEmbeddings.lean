import Jech.Chapter05.FieldGraphs
import Jech.Chapter05.Zorn

/-!
# Field embeddings as internal graphs

An embedding between two field codes is an injective graph on their set
carriers that carries paired inputs to paired results of the field operations.
A partial embedding uses the same preservation laws with a smaller domain.
The laws then say that this domain is closed under all field operations.
Since the candidate graphs are subsets of one Cartesian product, the set
of extensions of a fixed graph is formed by Separation.

In a chain under graph inclusion, any two pairs belonging to the union
already belong together to one member of the chain. This proves the
function, injectivity and preservation laws for the union.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** An injective partial graph between field carriers, closed under paired field operations.
**Rationale:** Its domain and range are subfields because all the images of the field operations are themselves pairs in the graph.
**Formalization:** The graph, its domain and its range are internal sets. -/
structure IsPartialFieldGraphEmbedding (F G g : V) : Prop where
  bound : g ⊆ˢ prod (FieldGraph.carrier F) (FieldGraph.carrier G)
  function : IsFunction g
  injective : IsInjective g
  zero : kpair (FieldGraph.zero F) (FieldGraph.zero G) ∈ˢ g
  one : kpair (FieldGraph.one F) (FieldGraph.one G) ∈ˢ g
  add : ∀ {x y a b : V}, kpair x a ∈ˢ g → kpair y b ∈ˢ g →
    kpair (FieldGraph.add F x y) (FieldGraph.add G a b) ∈ˢ g
  mul : ∀ {x y a b : V}, kpair x a ∈ˢ g → kpair y b ∈ˢ g →
    kpair (FieldGraph.mul F x y) (FieldGraph.mul G a b) ∈ˢ g
  neg : ∀ {x a : V}, kpair x a ∈ˢ g → kpair (FieldGraph.neg F x) (FieldGraph.neg G a) ∈ˢ g
  inv : ∀ {x a : V}, kpair x a ∈ˢ g → kpair (FieldGraph.inv F x) (FieldGraph.inv G a) ∈ˢ g

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A field graph embedding is a partial field embedding with full source domain.
**Rationale:** Declaring the exact domain ensures that evaluation is defined at every source point.
**Formalization:** Both field codes and the embedding graph belong to the set universe. -/
structure IsFieldGraphEmbedding (F G g : V) : Prop extends IsPartialFieldGraphEmbedding F G g where
  dom_eq : dom g = FieldGraph.carrier F

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A field graph isomorphism is an embedding with range equal to the target carrier.
**Rationale:** Totality, injectivity and this range condition make the same graph a field-operation-preserving bijection.
**Formalization:** The isomorphism is an internal graph between the two actual field carriers. -/
structure IsFieldGraphIsomorphism (F G g : V) : Prop extends IsFieldGraphEmbedding F G g where
  ran_eq : ran g = FieldGraph.carrier G

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Definition:** An isomorphism over the base field carries its source copy of the base to its target copy by the specified maps.
**Rationale:** The comparison respects the two copies pointwise.
**Formalization:** Base commutation is equality of the composite and target base graphs. -/
structure IsFieldGraphIsomorphismOver (K F G i j g : V) : Prop where
  left_base : IsFieldGraphEmbedding K F i
  right_base : IsFieldGraphEmbedding K G j
  iso : IsFieldGraphIsomorphism F G g
  commutes : compose g i = j

namespace IsPartialFieldGraphEmbedding

variable {F G H g f : V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The domain of a partial field embedding lies in its source field.
**Proof:** Read the first coordinate of a bounded graph pair.
**Formalization:** The domain is the actual first projection of the graph. -/
theorem domain_subset (h : IsPartialFieldGraphEmbedding F G g) : dom g ⊆ˢ FieldGraph.carrier F := by
  intro x hx
  obtain ⟨y, hy⟩ := mem_dom.mp hx
  exact (kpair_mem_prod.mp (h.bound _ hy)).1

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The range of a partial field embedding lies in its target field.
**Proof:** Read the second coordinate of a bounded graph pair.
**Formalization:** The range is the actual second projection of the graph. -/
theorem range_subset (h : IsPartialFieldGraphEmbedding F G g) : ran g ⊆ˢ FieldGraph.carrier G := by
  intro y hy
  obtain ⟨x, hx⟩ := mem_ran.mp hy
  exact (kpair_mem_prod.mp (h.bound _ hx)).2

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Partial graph embeddings compose.
**Proof:** Use the intermediate pair values in the two graphs, also for the results of the unary and binary operations.
**Formalization:** Composition is the ordinary internal relation composition, whose domain may shrink for partial maps. -/
theorem comp (hf : IsPartialFieldGraphEmbedding G H f) (hg : IsPartialFieldGraphEmbedding F G g) :
    IsPartialFieldGraphEmbedding F H (compose f g) := by
  refine {
    bound := ?_
    function := compose_isFunction hf.function hg.function
    injective := ?_
    zero := kpair_mem_compose.mpr ⟨FieldGraph.zero G, hg.zero, hf.zero⟩
    one := kpair_mem_compose.mpr ⟨FieldGraph.one G, hg.one, hf.one⟩
    add := ?_
    mul := ?_
    neg := ?_
    inv := ?_ }
  · intro p hp
    obtain ⟨x, z, rfl⟩ := (compose_isFunction hf.function hg.function).1 p hp
    obtain ⟨y, hy, hz⟩ := kpair_mem_compose.mp hp
    exact kpair_mem_prod.mpr ⟨(kpair_mem_prod.mp (hg.bound _ hy)).1,
      (kpair_mem_prod.mp (hf.bound _ hz)).2⟩
  · intro x y z hx hy
    obtain ⟨a, hxa, haz⟩ := kpair_mem_compose.mp hx
    obtain ⟨b, hyb, hbz⟩ := kpair_mem_compose.mp hy
    obtain rfl := hf.injective a b z haz hbz
    exact hg.injective x y a hxa hyb
  · intro x y a b hx hy
    obtain ⟨c, hxc, hca⟩ := kpair_mem_compose.mp hx
    obtain ⟨d, hyd, hdb⟩ := kpair_mem_compose.mp hy
    exact kpair_mem_compose.mpr ⟨_, hg.add hxc hyd, hf.add hca hdb⟩
  · intro x y a b hx hy
    obtain ⟨c, hxc, hca⟩ := kpair_mem_compose.mp hx
    obtain ⟨d, hyd, hdb⟩ := kpair_mem_compose.mp hy
    exact kpair_mem_compose.mpr ⟨_, hg.mul hxc hyd, hf.mul hca hdb⟩
  · intro x a hx
    obtain ⟨b, hxb, hba⟩ := kpair_mem_compose.mp hx
    exact kpair_mem_compose.mpr ⟨_, hg.neg hxb, hf.neg hba⟩
  · intro x a hx
    obtain ⟨b, hxb, hba⟩ := kpair_mem_compose.mp hx
    exact kpair_mem_compose.mpr ⟨_, hg.inv hxb, hf.inv hba⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Reversing a partial field embedding swaps its source and target.
**Proof:** The reversed graph is single-valued by injectivity and injective by single-valuedness. Operation pairs reverse as well.
**Formalization:** The inverse graph is the ordinary internal relation inverse. -/
theorem reverse (h : IsPartialFieldGraphEmbedding F G g) :
    IsPartialFieldGraphEmbedding G F (inverse g) := by
  refine {
    bound := ?_
    function := inverse_isFunction h.injective
    injective := inverse_isInjective h.function
    zero := kpair_mem_inverse.mpr h.zero
    one := kpair_mem_inverse.mpr h.one
    add := fun hx hy => kpair_mem_inverse.mpr (h.add (kpair_mem_inverse.mp hx) (kpair_mem_inverse.mp hy))
    mul := fun hx hy => kpair_mem_inverse.mpr (h.mul (kpair_mem_inverse.mp hx) (kpair_mem_inverse.mp hy))
    neg := fun hx => kpair_mem_inverse.mpr (h.neg (kpair_mem_inverse.mp hx))
    inv := fun hx => kpair_mem_inverse.mpr (h.inv (kpair_mem_inverse.mp hx)) }
  intro p hp
  obtain ⟨x, y, rfl⟩ := (inverse_isRelation g) p hp
  obtain ⟨hy, hx⟩ := kpair_mem_prod.mp (h.bound _ (kpair_mem_inverse.mp hp))
  exact kpair_mem_prod.mpr ⟨hx, hy⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Restricting a partial embedding to a set closed under the source field operations gives a partial embedding.
**Proof:** Retain each preserved pair whose first coordinate is in the smaller set. The closure assumptions ensure that operation results remain in the restricted graph.
**Formalization:** The restriction takes the actual internal set as its input bound. -/
theorem restrict_closed (h : IsPartialFieldGraphEmbedding F G g) {A : V}
    (hz : FieldGraph.zero F ∈ˢ A) (hu : FieldGraph.one F ∈ˢ A)
    (ha : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → FieldGraph.add F x y ∈ˢ A)
    (hm : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → FieldGraph.mul F x y ∈ˢ A)
    (hn : ∀ {x}, x ∈ˢ A → FieldGraph.neg F x ∈ˢ A)
    (hi : ∀ {x}, x ∈ˢ A → FieldGraph.inv F x ∈ˢ A) :
    IsPartialFieldGraphEmbedding F G (restrict g A) where
  bound := Subset.trans (restrict_subset _ _) h.bound
  function := restrict_isFunction h.function _
  injective x y z hx hy := h.injective x y z (restrict_subset _ _ _ hx) (restrict_subset _ _ _ hy)
  zero := kpair_mem_restrict.mpr ⟨h.zero, hz⟩
  one := kpair_mem_restrict.mpr ⟨h.one, hu⟩
  add hx hy :=
    let hxp := kpair_mem_restrict.mp hx
    let hyp := kpair_mem_restrict.mp hy
    kpair_mem_restrict.mpr ⟨h.add hxp.1 hyp.1, ha hxp.2 hyp.2⟩
  mul hx hy :=
    let hxp := kpair_mem_restrict.mp hx
    let hyp := kpair_mem_restrict.mp hy
    kpair_mem_restrict.mpr ⟨h.mul hxp.1 hyp.1, hm hxp.2 hyp.2⟩
  neg hx :=
    let hxp := kpair_mem_restrict.mp hx
    kpair_mem_restrict.mpr ⟨h.neg hxp.1, hn hxp.2⟩
  inv hx :=
    let hxp := kpair_mem_restrict.mp hx
    kpair_mem_restrict.mpr ⟨h.inv hxp.1, hi hxp.2⟩

private theorem pair_closed {C : V}
    (hchain : ∀ f, f ∈ˢ C → ∀ e, e ∈ˢ C → f ⊆ˢ e ∨ e ⊆ˢ f)
    {p q : V} (hp : p ∈ˢ sUnion C) (hq : q ∈ˢ sUnion C) :
    ∃ e, e ∈ˢ C ∧ p ∈ˢ e ∧ q ∈ˢ e := by
  obtain ⟨a, ha, hpa⟩ := mem_sUnion.mp hp
  obtain ⟨b, hb, hqb⟩ := mem_sUnion.mp hq
  rcases hchain a ha b hb with hab | hba
  · exact ⟨b, hb, hab _ hpa, hqb⟩
  · exact ⟨a, ha, hpa, hba _ hqb⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The ordinary union of a nonempty inclusion chain of partial embeddings is a partial embedding.
**Proof:** Any two pairs of the union already lie together in one member. For a preserved constant, use any member of the nonempty chain.
**Formalization:** Both the chain and the union graph are actual internal sets. -/
theorem chain_union {C : V}
    (hne : ∃ e, e ∈ˢ C) (hembed : ∀ e, e ∈ˢ C → IsPartialFieldGraphEmbedding F G e)
    (hchain : ∀ f, f ∈ˢ C → ∀ e, e ∈ˢ C → f ⊆ˢ e ∨ e ⊆ˢ f) :
    IsPartialFieldGraphEmbedding F G (sUnion C) := by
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
    exact (hembed e he).injective x y z hx hy
  · intro x y a b hx hy
    obtain ⟨e, he, hx, hy⟩ := pair_closed hchain hx hy
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).add hx hy⟩
  · intro x y a b hx hy
    obtain ⟨e, he, hx, hy⟩ := pair_closed hchain hx hy
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).mul hx hy⟩
  · intro x a hx
    obtain ⟨e, he, hx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).neg hx⟩
  · intro x a hx
    obtain ⟨e, he, hx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨e, he, (hembed e he).inv hx⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** If each partial extension of the base graph can be enlarged to cover any missing source input, some extending graph is a total field embedding.
**Proof:** Apply Zorn to the bounded set of extending graphs. A missing input in a maximal graph would give a strict enlargement.
**Formalization:** Separation bounds the graphs by a power set and chain upper bounds are internal unions. -/
theorem exists_total_of_extend (hAC : AxiomOfChoice V) (hbase : IsPartialFieldGraphEmbedding F G g)
    (extend : ∀ e, IsPartialFieldGraphEmbedding F G e → g ⊆ˢ e →
      ∀ x, x ∈ˢ FieldGraph.carrier F → ¬ x ∈ˢ dom e →
        ∃ f, IsPartialFieldGraphEmbedding F G f ∧ e ⊆ˢ f ∧ x ∈ˢ dom f) :
    ∃ f, IsFieldGraphEmbedding F G f ∧ g ⊆ˢ f := by
  let P := sep (power (prod (FieldGraph.carrier F) (FieldGraph.carrier G)))
    (fun e => IsPartialFieldGraphEmbedding F G e ∧ g ⊆ˢ e)
  let r := fun e f : V => e ⊆ˢ f ∧ e ≠ f
  have hmem : ∀ {e}, e ∈ˢ P → IsPartialFieldGraphEmbedding F G e ∧ g ⊆ˢ e :=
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
  refine ⟨e, ⟨hembed, Subset.antisymm hembed.domain_subset ?_⟩, heg⟩
  intro x hx
  apply Classical.byContradiction
  intro hn
  obtain ⟨r, hr, her, hx⟩ := extend e hembed heg x hx hn
  apply hm r (mem_sep.mpr ⟨mem_power.mpr hr.bound, hr, Subset.trans heg her⟩)
  exact ⟨her, fun heq => hn (heq.symm ▸ hx)⟩

end IsPartialFieldGraphEmbedding

namespace IsFieldGraphEmbedding

variable {F G H g f : V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every field graph embedding is an injection between the actual carriers.
**Proof:** Combine its exact domain with boundedness and injectivity.
**Formalization:** This produces the existing Chapter 3 injection predicate. -/
theorem isInjectionFrom (h : IsFieldGraphEmbedding F G g) :
    IsInjectionFrom g (FieldGraph.carrier F) (FieldGraph.carrier G) :=
  ⟨⟨h.function, h.dom_eq, h.range_subset⟩, h.injective⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The graph contains its evaluation pair at every source point.
**Proof:** Use totality of the embedding graph on the source carrier.
**Formalization:** The operation `value` is the internal graph evaluation. -/
theorem pair (h : IsFieldGraphEmbedding F G g) {x : V} (hx : x ∈ˢ FieldGraph.carrier F) :
    kpair x (value g x) ∈ˢ g := pair_value_mem h.function (h.dom_eq.symm ▸ hx)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The value at every source point belongs to the target field.
**Proof:** The value occurs in the graph range, which is bounded by the target carrier.
**Formalization:** The value is a set and the carrier assertion is internal membership. -/
theorem value_mem (h : IsFieldGraphEmbedding F G g) {x : V} (hx : x ∈ˢ FieldGraph.carrier F) :
    value g x ∈ˢ FieldGraph.carrier G :=
  h.range_subset _ (mem_ran.mpr ⟨x, h.pair hx⟩)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A field graph embedding preserves zero.
**Proof:** Its preserved pair determines the value at the corresponding source element.
**Formalization:** All evaluations are on the actual internal graphs. -/
theorem map_zero (h : IsFieldGraphEmbedding F G g) :
    value g (FieldGraph.zero F) = FieldGraph.zero G :=
  value_eq_of_pair h.function h.zero

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A field graph embedding preserves the unit.
**Proof:** Its preserved pair determines the value at the corresponding source element.
**Formalization:** All evaluations are on the actual internal graphs. -/
theorem map_one (h : IsFieldGraphEmbedding F G g) :
    value g (FieldGraph.one F) = FieldGraph.one G :=
  value_eq_of_pair h.function h.one

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A field graph embedding preserves addition.
**Proof:** Its preserved pair determines the value at the corresponding source element.
**Formalization:** All evaluations are on the actual internal graphs. -/
theorem map_add (h : IsFieldGraphEmbedding F G g) {x y : V}
    (hx : x ∈ˢ FieldGraph.carrier F) (hy : y ∈ˢ FieldGraph.carrier F) :
    value g (FieldGraph.add F x y) = FieldGraph.add G (value g x) (value g y) :=
  value_eq_of_pair h.function (h.add (h.pair hx) (h.pair hy))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A field graph embedding preserves multiplication.
**Proof:** Its preserved pair determines the value at the corresponding source element.
**Formalization:** All evaluations are on the actual internal graphs. -/
theorem map_mul (h : IsFieldGraphEmbedding F G g) {x y : V}
    (hx : x ∈ˢ FieldGraph.carrier F) (hy : y ∈ˢ FieldGraph.carrier F) :
    value g (FieldGraph.mul F x y) = FieldGraph.mul G (value g x) (value g y) :=
  value_eq_of_pair h.function (h.mul (h.pair hx) (h.pair hy))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A field graph embedding preserves negation.
**Proof:** Its preserved pair determines the value at the corresponding source element.
**Formalization:** All evaluations are on the actual internal graphs. -/
theorem map_neg (h : IsFieldGraphEmbedding F G g) {x : V} (hx : x ∈ˢ FieldGraph.carrier F) :
    value g (FieldGraph.neg F x) = FieldGraph.neg G (value g x) :=
  value_eq_of_pair h.function (h.neg (h.pair hx))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A field graph embedding preserves reciprocal.
**Proof:** Its preserved pair determines the value at the corresponding source element.
**Formalization:** All evaluations are on the actual internal graphs. -/
theorem map_inv (h : IsFieldGraphEmbedding F G g) {x : V} (hx : x ∈ˢ FieldGraph.carrier F) :
    value g (FieldGraph.inv F x) = FieldGraph.inv G (value g x) :=
  value_eq_of_pair h.function (h.inv (h.pair hx))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An injection between the field carriers is an embedding if its values preserve the field operations.
**Proof:** At every source input, the membership pair is determined by its evaluated value. The assumed equations supply the needed result pairs.
**Formalization:** This is the passage from value equations to preservation by the actual graph. -/
theorem of_preserves (hF : IsFieldGraph F)
    (hg : IsInjectionFrom g (FieldGraph.carrier F) (FieldGraph.carrier G))
    (hz : value g (FieldGraph.zero F) = FieldGraph.zero G)
    (hu : value g (FieldGraph.one F) = FieldGraph.one G)
    (ha : ∀ {x y}, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      value g (FieldGraph.add F x y) = FieldGraph.add G (value g x) (value g y))
    (hm : ∀ {x y}, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      value g (FieldGraph.mul F x y) = FieldGraph.mul G (value g x) (value g y))
    (hn : ∀ {x}, x ∈ˢ FieldGraph.carrier F →
      value g (FieldGraph.neg F x) = FieldGraph.neg G (value g x))
    (hi : ∀ {x}, x ∈ˢ FieldGraph.carrier F →
      value g (FieldGraph.inv F x) = FieldGraph.inv G (value g x)) :
    IsFieldGraphEmbedding F G g := by
  have hpair {x} (hx : x ∈ˢ FieldGraph.carrier F) : kpair x (value g x) ∈ˢ g :=
    pair_value_mem hg.1.1 (hg.1.2.1.symm ▸ hx)
  have hxmem {x y} (hp : kpair x y ∈ˢ g) : x ∈ˢ FieldGraph.carrier F :=
    hg.1.2.1 ▸ mem_dom.mpr ⟨y, hp⟩
  refine {
    bound := ?_
    function := hg.1.1
    injective := hg.2
    zero := hz ▸ hpair hF.zero_mem
    one := hu ▸ hpair hF.one_mem
    add := ?_
    mul := ?_
    neg := ?_
    inv := ?_
    dom_eq := hg.1.2.1 }
  · intro p hp
    obtain ⟨x, y, rfl⟩ := hg.1.1.1 p hp
    exact kpair_mem_prod.mpr ⟨hxmem hp, hg.1.2.2 y (mem_ran.mpr ⟨x, hp⟩)⟩
  · intro x y a b hxa hyb
    have hx := hxmem hxa
    have hy := hxmem hyb
    rw [← value_eq_of_pair hg.1.1 hxa, ← value_eq_of_pair hg.1.1 hyb, ← ha hx hy]
    exact hpair (hF.add_closed hx hy)
  · intro x y a b hxa hyb
    have hx := hxmem hxa
    have hy := hxmem hyb
    rw [← value_eq_of_pair hg.1.1 hxa, ← value_eq_of_pair hg.1.1 hyb, ← hm hx hy]
    exact hpair (hF.mul_closed hx hy)
  · intro x a hxa
    have hx := hxmem hxa
    rw [← value_eq_of_pair hg.1.1 hxa, ← hn hx]
    exact hpair (hF.neg_closed hx)
  · intro x a hxa
    have hx := hxmem hxa
    rw [← value_eq_of_pair hg.1.1 hxa, ← hi hx]
    exact hpair (hF.inv_closed hx)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Consecutive total field graph embeddings compose to a total field graph embedding.
**Proof:** Partial embeddings compose, and the intermediate range lies in the domain of the second embedding.
**Formalization:** The composite is the existing internal graph composition. -/
theorem comp (hf : IsFieldGraphEmbedding G H f) (hg : IsFieldGraphEmbedding F G g) :
    IsFieldGraphEmbedding F H (compose f g) :=
  ⟨hf.toIsPartialFieldGraphEmbedding.comp hg.toIsPartialFieldGraphEmbedding,
    (compose_isFunctionFrom hf.isInjectionFrom.1 hg.isInjectionFrom.1).2.1⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The composite embedding evaluates by first applying the first embedding and then the second.
**Proof:** The domain of the second embedding is its whole carrier, which bounds the first embedding's range.
**Formalization:** Use the composition law for internal functions. -/
theorem value_comp (hf : IsFieldGraphEmbedding G H f) (hg : IsFieldGraphEmbedding F G g)
    {x : V} (hx : x ∈ˢ FieldGraph.carrier F) :
    value (compose f g) x = value f (value g x) :=
  value_compose hf.function hg.function (fun y hy => hf.dom_eq.symm ▸ hg.range_subset y hy)
    (hg.dom_eq.symm ▸ hx)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Embedding graphs with the same source and pointwise equal values are equal as sets.
**Proof:** A graph pair's input determines its value in both embeddings.
**Formalization:** Equality is extensional equality of the internal ordered-pair graphs. -/
theorem ext {d : V} (hg : IsFieldGraphEmbedding F G g) (hd : IsFieldGraphEmbedding F G d)
    (h : ∀ x, x ∈ˢ FieldGraph.carrier F → value g x = value d x) : g = d := by
  apply ConLeche.SetTheory.ext
  intro q
  constructor
  · intro hq
    obtain ⟨x, y, rfl⟩ := hg.function.1 q hq
    have hx := (kpair_mem_prod.mp (hg.bound _ hq)).1
    rw [← value_eq_of_pair hg.function hq, h x hx]
    exact hd.pair hx
  · intro hq
    obtain ⟨x, y, rfl⟩ := hd.function.1 q hq
    have hx := (kpair_mem_prod.mp (hd.bound _ hq)).1
    rw [← value_eq_of_pair hd.function hq, ← h x hx]
    exact hg.pair hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The identity graph on a subcarrier is a field embedding if the two field codes agree there.
**Proof:** The identity assignment is injective and preserves the shared constants and operations.
**Formalization:** This is a criterion for an actual inclusion embedding. -/
theorem of_inclusion (hF : IsFieldGraph F)
    (hsub : FieldGraph.carrier F ⊆ˢ FieldGraph.carrier G)
    (hz : FieldGraph.zero F = FieldGraph.zero G) (hu : FieldGraph.one F = FieldGraph.one G)
    (ha : ∀ {x y}, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      FieldGraph.add F x y = FieldGraph.add G x y)
    (hm : ∀ {x y}, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      FieldGraph.mul F x y = FieldGraph.mul G x y)
    (hn : ∀ {x}, x ∈ˢ FieldGraph.carrier F → FieldGraph.neg F x = FieldGraph.neg G x)
    (hi : ∀ {x}, x ∈ˢ FieldGraph.carrier F → FieldGraph.inv F x = FieldGraph.inv G x) :
    IsFieldGraphEmbedding F G (graph (FieldGraph.carrier F) id) := by
  refine of_preserves hF (graph_isInjectionFrom hsub (fun _ _ _ _ he => he)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (value_graph_on _ id hF.zero_mem).trans hz
  · exact (value_graph_on _ id hF.one_mem).trans hu
  · intro x y hx hy
    rw [value_graph_on _ id (hF.add_closed hx hy), value_graph_on _ id hx, value_graph_on _ id hy]
    exact ha hx hy
  · intro x y hx hy
    rw [value_graph_on _ id (hF.mul_closed hx hy), value_graph_on _ id hx, value_graph_on _ id hy]
    exact hm hx hy
  · intro x hx
    rw [value_graph_on _ id (hF.neg_closed hx), value_graph_on _ id hx]
    exact hn hx
  · intro x hx
    rw [value_graph_on _ id (hF.inv_closed hx), value_graph_on _ id hx]
    exact hi hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Restricting a field graph embedding along an actual field inclusion gives a field embedding of the subfield.
**Proof:** The restriction is the composite with the inclusion graph.
**Formalization:** Both the inclusion and the restriction are ordinary internal graphs. -/
theorem restrict_source {D : V} (h : IsFieldGraphEmbedding F G g)
    (hD : IsFieldGraphEmbedding D F (graph (FieldGraph.carrier D) id)) :
    IsFieldGraphEmbedding D G (restrict g (FieldGraph.carrier D)) := by
  have hc := h.comp hD
  have he : compose g (graph (FieldGraph.carrier D) id) = restrict g (FieldGraph.carrier D) := by
    apply ConLeche.SetTheory.ext
    intro q
    constructor
    · intro hq
      obtain ⟨x, z, rfl⟩ := hc.function.1 q hq
      obtain ⟨y, hy, hgy⟩ := kpair_mem_compose.mp hq
      obtain ⟨hx, rfl⟩ := kpair_mem_graph.mp hy
      exact kpair_mem_restrict.mpr ⟨hgy, hx⟩
    · intro hq
      obtain ⟨x, z, rfl⟩ := (restrict_isFunction h.function _) |>.1 q hq
      obtain ⟨hx, hD⟩ := kpair_mem_restrict.mp hq
      exact kpair_mem_compose.mpr ⟨x, kpair_mem_graph.mpr ⟨hD, rfl⟩, hx⟩
  exact he ▸ hc

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An embedding whose range lies in a subfield is also an embedding into that subfield.
**Proof:** Evaluate the inclusion graph at the image arguments and at the operation results. Its preservation laws identify the restricted field operations with the original ones.
**Formalization:** Only the codomain changes, so the internal graph stays the same. -/
theorem corestrict {D : V} (h : IsFieldGraphEmbedding F G g) (hF : IsFieldGraph F)
    (hD : IsFieldGraph D) (hinc : IsFieldGraphEmbedding D G (graph (FieldGraph.carrier D) id))
    (hr : ran g ⊆ˢ FieldGraph.carrier D) : IsFieldGraphEmbedding F D g := by
  have ht {x : V} (hx : x ∈ˢ FieldGraph.carrier F) : value g x ∈ˢ FieldGraph.carrier D :=
    hr _ (mem_ran.mpr ⟨x, h.pair hx⟩)
  have hid {x : V} (hx : x ∈ˢ FieldGraph.carrier D) :
      value (graph (FieldGraph.carrier D) id) x = x := value_graph_on _ id hx
  refine of_preserves hF ⟨⟨h.function, h.dom_eq, hr⟩, h.injective⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h.map_zero]
    exact (hid hD.zero_mem).symm.trans hinc.map_zero |>.symm
  · rw [h.map_one]
    exact (hid hD.one_mem).symm.trans hinc.map_one |>.symm
  · intro x y hx hy
    rw [h.map_add hx hy]
    have he := hinc.map_add (ht hx) (ht hy)
    rw [hid (hD.add_closed (ht hx) (ht hy)), hid (ht hx), hid (ht hy)] at he
    exact he.symm
  · intro x y hx hy
    rw [h.map_mul hx hy]
    have he := hinc.map_mul (ht hx) (ht hy)
    rw [hid (hD.mul_closed (ht hx) (ht hy)), hid (ht hx), hid (ht hy)] at he
    exact he.symm
  · intro x hx
    rw [h.map_neg hx]
    have he := hinc.map_neg (ht hx)
    rw [hid (hD.neg_closed (ht hx)), hid (ht hx)] at he
    exact he.symm
  · intro x hx
    rw [h.map_inv hx]
    have he := hinc.map_inv (ht hx)
    rw [hid (hD.inv_closed (ht hx)), hid (ht hx)] at he
    exact he.symm

end IsFieldGraphEmbedding

namespace IsFieldGraphIsomorphism

variable {F G H g f : V}

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The graph of a field isomorphism is an internal bijection of its carriers.
**Proof:** Use the underlying injection and exact range.
**Formalization:** This is the ordinary internal bijection predicate. -/
theorem isBijectionFrom (h : IsFieldGraphIsomorphism F G g) :
    IsBijectionFrom g (FieldGraph.carrier F) (FieldGraph.carrier G) :=
  ⟨h.isInjectionFrom.1, h.injective, h.ran_eq⟩

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** Every field graph isomorphism has an inverse field graph isomorphism.
**Proof:** Reverse the pairs and interchange the domain and range.
**Formalization:** The inverse graph is formed by the internal inverse construction. -/
theorem symm (h : IsFieldGraphIsomorphism F G g) : IsFieldGraphIsomorphism G F (inverse g) :=
  ⟨⟨h.toIsPartialFieldGraphEmbedding.reverse, (dom_inverse g).trans h.ran_eq⟩,
    (ran_inverse g).trans h.dom_eq⟩

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** Consecutive field graph isomorphisms compose to a field graph isomorphism.
**Proof:** For a target point, take a predecessor in the second graph and then a predecessor in the first graph.
**Formalization:** The range equality is extensional equality of internal sets. -/
theorem comp (hf : IsFieldGraphIsomorphism G H f) (hg : IsFieldGraphIsomorphism F G g) :
    IsFieldGraphIsomorphism F H (compose f g) := by
  have hc := hf.toIsFieldGraphEmbedding.comp hg.toIsFieldGraphEmbedding
  refine ⟨hc, Subset.antisymm hc.range_subset ?_⟩
  intro z hz
  obtain ⟨y, hy⟩ := mem_ran.mp (hf.ran_eq.symm ▸ hz)
  have hyG := (kpair_mem_prod.mp (hf.bound _ hy)).1
  obtain ⟨x, hx⟩ := mem_ran.mp (hg.ran_eq.symm ▸ hyG)
  exact mem_ran.mpr ⟨x, kpair_mem_compose.mpr ⟨y, hx, hy⟩⟩

end IsFieldGraphIsomorphism
namespace IsFieldGraphIsomorphismOver

variable {K F G H i j k g f : V}

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** The inverse of an isomorphism over the base field is again over that base.
**Proof:** The graph equation says that each pair of base values belongs to the original graph, so the reversed pair belongs to its inverse.
**Formalization:** Both commuting triangles are equations of internal compositions. -/
theorem symm (h : IsFieldGraphIsomorphismOver K F G i j g) :
    IsFieldGraphIsomorphismOver K G F j i (inverse g) := by
  have hs := h.iso.symm
  refine ⟨h.right_base, h.left_base, hs,
    (hs.toIsFieldGraphEmbedding.comp h.right_base).ext h.left_base ?_⟩
  intro x hx
  rw [hs.value_comp h.right_base hx]
  have he : value g (value i x) = value j x := by
    rw [← h.iso.value_comp h.left_base hx, h.commutes]
  have hp := h.iso.pair (h.left_base.value_mem hx)
  rw [he] at hp
  exact value_eq_of_pair hs.function (kpair_mem_inverse.mpr hp)

/-- **Source:** Jech, Chapter 5, uniqueness of algebraic closure, p. 50.
**Statement:** Two consecutive isomorphisms over the base field compose to an isomorphism over the base.
**Proof:** Evaluate both base triangles at each base point and compose the resulting equalities.
**Formalization:** Extensionality turns pointwise equality into equality of the two internal graphs. -/
theorem comp (hf : IsFieldGraphIsomorphismOver K G H j k f)
    (hg : IsFieldGraphIsomorphismOver K F G i j g) :
    IsFieldGraphIsomorphismOver K F H i k (compose f g) := by
  have hc := hf.iso.comp hg.iso
  refine ⟨hg.left_base, hf.right_base, hc,
    (hc.toIsFieldGraphEmbedding.comp hg.left_base).ext hf.right_base ?_⟩
  intro x hx
  rw [hc.value_comp hg.left_base hx, hf.iso.value_comp hg.iso.toIsFieldGraphEmbedding (hg.left_base.value_mem hx),
    ← hg.iso.value_comp hg.left_base hx, hg.commutes, ← hf.iso.value_comp hf.left_base hx, hf.commutes]

end IsFieldGraphIsomorphismOver

end Jech.Chapter05
