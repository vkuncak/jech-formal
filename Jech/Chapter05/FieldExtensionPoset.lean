import Jech.Chapter05.InternalFields
import Jech.Chapter05.Zorn

/-!
# A set of extensions ordered by inclusion

To use Zorn's lemma, fix a set of available points. Each candidate field
is represented by its carrier and its four operation graphs. Put the zero
and unit of the base field in every candidate, and order the codes by
coordinatewise inclusion. The union of a chain carries the operations
from its stages. Any finite list of inputs lies in a single stage, so
all the field laws continue to hold in the union.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** An inclusion is a field embedding that sends each carrier
point to the very same set.
**Rationale:** This is the agreement of field operations required to take a
union of increasing extensions.
**Formalization:** The embedding operates on the member subtypes. -/
def FieldInclusion (F G : InternalField V) : Prop :=
  ∃ f : FieldEmbedding F.Point G.Point, ∀ x, (f x).val = x.val

namespace FieldInclusion

variable {F G H : InternalField V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every field includes itself.
**Proof:** Use the identity embedding.
**Formalization:** It fixes the underlying sets definitionally. -/
theorem refl (F : InternalField V) : FieldInclusion F F :=
  ⟨FieldEmbedding.id, fun _ => rfl⟩

/-- **Source:** Jech, Chapter 5, algebraic extensions, p. 50.
**Definition:** The point-preserving embedding of an inclusion.
**Rationale:** This makes the inclusion available for transporting polynomial evaluations.
**Formalization:** Its values are determined on every point. -/
noncomputable def embedding (h : FieldInclusion F G) : FieldEmbedding F.Point G.Point :=
  Classical.choose h

/-- **Source:** Jech, Chapter 5, algebraic extensions, p. 50.
**Statement:** The chosen inclusion fixes the underlying sets.
**Proof:** Use its specification.
**Formalization:** Subtype extensionality therefore determines the embedding on members. -/
theorem embedding_val (h : FieldInclusion F G) (x : F.Point) :
    (h.embedding x).val = x.val :=
  Classical.choose_spec h x

/-- **Source:** Jech, Chapter 5, algebraic extensions, p. 50.
**Statement:** A field inclusion gives a subset inclusion on carriers.
**Proof:** The image witness belongs to the larger carrier and represents the same set.
**Formalization:** Quantifies over the internal carrier. -/
theorem subset (h : FieldInclusion F G) : F.carrier ⊆ˢ G.carrier := by
  intro x hx
  have hm := (h.embedding ⟨x, hx⟩).property
  rw [h.embedding_val] at hm
  exact hm

/-- **Source:** Jech, Chapter 5, algebraic extensions, p. 50.
**Statement:** Consecutive inclusions compose.
**Proof:** Compose their embeddings, both of which fix underlying values.
**Formalization:** The map respects all field operations by composition. -/
theorem trans (hFG : FieldInclusion F G) (hGH : FieldInclusion G H) :
    FieldInclusion F H := by
  refine ⟨hGH.embedding.comp hFG.embedding, ?_⟩
  intro x
  change (hGH.embedding (hFG.embedding x)).val = x.val
  rw [hGH.embedding_val, hFG.embedding_val]

end FieldInclusion

private structure FieldCode (V : Type u) where
  carrier : V
  addition : V
  multiplication : V
  negation : V
  inverse : V

private noncomputable def FieldCode.encode (c : FieldCode V) : V :=
  kpair c.carrier (kpair c.addition (kpair c.multiplication (kpair c.negation c.inverse)))

private noncomputable def FieldCode.decode (p : V) : FieldCode V :=
  let rest := pairSecond p
  let rest' := pairSecond rest
  let rest'' := pairSecond rest'
  ⟨pairFirst p, pairFirst rest, pairFirst rest', pairFirst rest'', pairSecond rest''⟩

@[simp] private theorem FieldCode.decode_encode (c : FieldCode V) :
    decode c.encode = c := by
  cases c
  simp [decode, encode, pairFirst_kpair, pairSecond_kpair]

private noncomputable def unaryFieldOp (F : InternalField V) (f : F.Point → F.Point) (x : V) : V := by
  classical
  exact if hx : x ∈ˢ F.carrier then (f ⟨x, hx⟩).val else empty

private noncomputable def binaryFieldOp (F : InternalField V)
    (f : F.Point → F.Point → F.Point) (p : V) : V := by
  classical
  exact if hx : pairFirst p ∈ˢ F.carrier then
    if hy : pairSecond p ∈ˢ F.carrier then (f ⟨pairFirst p, hx⟩ ⟨pairSecond p, hy⟩).val
    else empty
  else empty

private theorem unaryFieldOp_on (F : InternalField V) (f : F.Point → F.Point) (x : F.Point) :
    unaryFieldOp F f x.val = (f x).val := by
  simp [unaryFieldOp, x.property]

private theorem binaryFieldOp_on (F : InternalField V)
    (f : F.Point → F.Point → F.Point) (x y : F.Point) :
    binaryFieldOp F f (kpair x.val y.val) = (f x y).val := by
  simp [binaryFieldOp, pairFirst_kpair, pairSecond_kpair, x.property, y.property]

private noncomputable def unaryFieldGraph (F : InternalField V) (f : F.Point → F.Point) :=
  Jech.Chapter01.graph F.carrier (unaryFieldOp F f)

private noncomputable def binaryFieldGraph (F : InternalField V) (f : F.Point → F.Point → F.Point) :=
  Jech.Chapter01.graph (prod F.carrier F.carrier) (binaryFieldOp F f)

private noncomputable def FieldCode.ofField (F : InternalField V) : FieldCode V :=
  ⟨F.carrier, binaryFieldGraph F (· + ·), binaryFieldGraph F (· * ·),
    unaryFieldGraph F Neg.neg, unaryFieldGraph F Inv.inv⟩

private theorem mem_unaryFieldGraph {F : InternalField V} {f : F.Point → F.Point} {p : V} :
    p ∈ˢ unaryFieldGraph F f ↔ ∃ x : F.Point, p = kpair x.val (f x).val := by
  constructor
  · intro hp
    obtain ⟨x, hx, hp⟩ := Jech.Chapter01.mem_graph.mp hp
    exact ⟨⟨x, hx⟩, hp.trans (congrArg (kpair x) (unaryFieldOp_on F f ⟨x, hx⟩))⟩
  · rintro ⟨x, rfl⟩
    exact Jech.Chapter01.mem_graph.mpr ⟨x.val, x.property, congrArg (kpair x.val) (unaryFieldOp_on F f x).symm⟩

private theorem mem_binaryFieldGraph {F : InternalField V} {f : F.Point → F.Point → F.Point} {p : V} :
    p ∈ˢ binaryFieldGraph F f ↔ ∃ x y : F.Point, p = kpair (kpair x.val y.val) (f x y).val := by
  constructor
  · intro hp
    obtain ⟨q, hq, hp⟩ := Jech.Chapter01.mem_graph.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hq
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hp.trans (congrArg (kpair (kpair x y))
      (binaryFieldOp_on F f ⟨x, hx⟩ ⟨y, hy⟩))⟩
  · rintro ⟨x, y, rfl⟩
    exact Jech.Chapter01.mem_graph.mpr ⟨kpair x.val y.val, kpair_mem_prod.mpr ⟨x.property, y.property⟩,
      congrArg (kpair (kpair x.val y.val)) (binaryFieldOp_on F f x y).symm⟩

private theorem unaryFieldGraph_subset {F G : InternalField V}
    {f : F.Point → F.Point} {g : G.Point → G.Point}
    (h : FieldInclusion F G)
    (hop : ∀ x, h.embedding (f x) = g (h.embedding x)) :
    unaryFieldGraph F f ⊆ˢ unaryFieldGraph G g := by
  intro z hz
  obtain ⟨x, rfl⟩ := mem_unaryFieldGraph.mp hz
  refine mem_unaryFieldGraph.mpr ⟨h.embedding x, ?_⟩
  rw [← hop, h.embedding_val, h.embedding_val]

private theorem binaryFieldGraph_subset {F G : InternalField V}
    {f : F.Point → F.Point → F.Point} {g : G.Point → G.Point → G.Point}
    (h : FieldInclusion F G)
    (hop : ∀ x y, h.embedding (f x y) = g (h.embedding x) (h.embedding y)) :
    binaryFieldGraph F f ⊆ˢ binaryFieldGraph G g := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := mem_binaryFieldGraph.mp hz
  refine mem_binaryFieldGraph.mpr ⟨h.embedding x, h.embedding y, ?_⟩
  rw [← hop, h.embedding_val, h.embedding_val, h.embedding_val]

private structure FieldCode.Extends (a b : FieldCode V) : Prop where
  carrier : a.carrier ⊆ˢ b.carrier
  addition : a.addition ⊆ˢ b.addition
  multiplication : a.multiplication ⊆ˢ b.multiplication
  negation : a.negation ⊆ˢ b.negation
  inverse : a.inverse ⊆ˢ b.inverse

private theorem FieldCode.Extends.refl (a : FieldCode V) : a.Extends a :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

private theorem FieldCode.Extends.trans {a b c : FieldCode V} (hab : a.Extends b) (hbc : b.Extends c) :
    a.Extends c :=
  ⟨fun x h => hbc.carrier x (hab.carrier x h), fun x h => hbc.addition x (hab.addition x h),
    fun x h => hbc.multiplication x (hab.multiplication x h), fun x h => hbc.negation x (hab.negation x h),
    fun x h => hbc.inverse x (hab.inverse x h)⟩

private theorem FieldCode.Extends.antisymm {a b : FieldCode V} (hab : a.Extends b) (hba : b.Extends a) :
    a = b := by
  cases a
  cases b
  congr
  · exact Subset.antisymm hab.carrier hba.carrier
  · exact Subset.antisymm hab.addition hba.addition
  · exact Subset.antisymm hab.multiplication hba.multiplication
  · exact Subset.antisymm hab.negation hba.negation
  · exact Subset.antisymm hab.inverse hba.inverse

private theorem FieldCode.extends_of_inclusion {F G : InternalField V} (h : FieldInclusion F G) :
    (ofField F).Extends (ofField G) :=
  ⟨h.subset, binaryFieldGraph_subset h h.embedding.map_add, binaryFieldGraph_subset h h.embedding.map_mul,
    unaryFieldGraph_subset h h.embedding.map_neg, unaryFieldGraph_subset h h.embedding.map_inv⟩

private def FieldCode.lt (a b : V) : Prop :=
  (decode a).Extends (decode b) ∧ decode a ≠ decode b

private theorem FieldCode.strictOrder (S : V) : IsStrictOrderOn lt S := by
  refine ⟨fun _ h => h.2 rfl, ?_⟩
  intro a b c _ _ _ hab hbc
  refine ⟨hab.1.trans hbc.1, ?_⟩
  intro he
  exact hab.2 (hab.1.antisymm (he ▸ hbc.1))

private noncomputable def familyUnion (C : V) (F : V → V) : V :=
  sUnion (image F C)

private theorem mem_familyUnion {C x : V} {F : V → V} :
    x ∈ˢ familyUnion C F ↔ ∃ c, c ∈ˢ C ∧ x ∈ˢ F c := by
  constructor
  · intro hx
    obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hA
    exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    exact mem_sUnion.mpr ⟨F c, mem_image.mpr ⟨c, hc, rfl⟩, hx⟩

private theorem familyUnion_isFunction (C : V) (F : V → V)
    (hF : ∀ c, c ∈ˢ C → IsFunction (F c))
    (hlinear : ∀ a b, a ∈ˢ C → b ∈ˢ C → F a ⊆ˢ F b ∨ F b ⊆ˢ F a) :
    IsFunction (familyUnion C F) := by
  constructor
  · intro p hp
    obtain ⟨c, hc, hp⟩ := mem_familyUnion.mp hp
    exact (hF c hc).1 p hp
  · intro x y z hy hz
    obtain ⟨a, ha, hy⟩ := mem_familyUnion.mp hy
    obtain ⟨b, hb, hz⟩ := mem_familyUnion.mp hz
    rcases hlinear a b ha hb with h | h
    · exact (hF b hb).2 x y z (h _ hy) hz
    · exact (hF a ha).2 x y z hy (h _ hz)

private structure FieldChain (K : InternalField V) (C : V) where
  stage : {c : V // c ∈ˢ C} → InternalField V
  stageCode : ∀ i, FieldCode.decode i.val = FieldCode.ofField (stage i)
  base : ∀ i, FieldInclusion K (stage i)
  first : {c : V // c ∈ˢ C}
  compare : ∀ i j : {c : V // c ∈ˢ C},
    (FieldCode.decode i.val).Extends (FieldCode.decode j.val) ∨
      (FieldCode.decode j.val).Extends (FieldCode.decode i.val)

namespace FieldChain

variable {K : InternalField V} {C : V} (D : FieldChain K C)

private noncomputable def carrier (_D : FieldChain K C) : V :=
  familyUnion C (fun c => (FieldCode.decode c).carrier)

private abbrev Point := {x : V // x ∈ˢ D.carrier}

private def lift (i : {c : V // c ∈ˢ C}) (x : (D.stage i).Point) : D.Point :=
  ⟨x.val, mem_familyUnion.mpr ⟨i.val, i.property, by
    rw [D.stageCode i]
    exact x.property⟩⟩

private theorem locate (x : D.Point) :
    ∃ i, ∃ a : (D.stage i).Point, D.lift i a = x := by
  obtain ⟨c, hc, hx⟩ := mem_familyUnion.mp x.property
  let i : {c : V // c ∈ˢ C} := ⟨c, hc⟩
  change x.val ∈ˢ (FieldCode.decode i.val).carrier at hx
  rw [D.stageCode i] at hx
  exact ⟨i, ⟨x.val, hx⟩, Subtype.ext rfl⟩

private theorem common (i j : {c : V // c ∈ˢ C}) :
    ∃ k, (D.stage i).carrier ⊆ˢ (D.stage k).carrier ∧
      (D.stage j).carrier ⊆ˢ (D.stage k).carrier := by
  rcases D.compare i j with hij | hji
  · rw [D.stageCode i, D.stageCode j] at hij
    exact ⟨j, hij.carrier, fun _ h => h⟩
  · rw [D.stageCode i, D.stageCode j] at hji
    exact ⟨i, fun _ h => h, hji.carrier⟩

private theorem locateTwo (x y : D.Point) :
    ∃ i, ∃ a b : (D.stage i).Point, D.lift i a = x ∧ D.lift i b = y := by
  obtain ⟨i, a, rfl⟩ := D.locate x
  obtain ⟨j, b, rfl⟩ := D.locate y
  obtain ⟨k, hi, hj⟩ := D.common i j
  exact ⟨k, ⟨a.val, hi _ a.property⟩, ⟨b.val, hj _ b.property⟩, Subtype.ext rfl, Subtype.ext rfl⟩

private theorem locateThree (x y z : D.Point) :
    ∃ i, ∃ a b c : (D.stage i).Point, D.lift i a = x ∧ D.lift i b = y ∧ D.lift i c = z := by
  obtain ⟨i, a, b, rfl, rfl⟩ := D.locateTwo x y
  obtain ⟨j, c, rfl⟩ := D.locate z
  obtain ⟨k, hi, hj⟩ := D.common i j
  exact ⟨k, ⟨a.val, hi _ a.property⟩, ⟨b.val, hi _ b.property⟩, ⟨c.val, hj _ c.property⟩,
    Subtype.ext rfl, Subtype.ext rfl, Subtype.ext rfl⟩

include D in
private theorem join_isFunction (project : FieldCode V → V)
    (hFun : ∀ i : {c : V // c ∈ˢ C}, IsFunction (project (FieldCode.decode i.val)))
    (hproject : ∀ a b, a.Extends b → project a ⊆ˢ project b) :
    IsFunction (familyUnion C (project ∘ FieldCode.decode)) := by
  apply familyUnion_isFunction
  · exact fun c hc => hFun ⟨c, hc⟩
  · intro a b ha hb
    rcases D.compare ⟨a, ha⟩ ⟨b, hb⟩ with h | h
    · exact Or.inl (hproject _ _ h)
    · exact Or.inr (hproject _ _ h)

private theorem unary_eq (project : FieldCode V → V)
    (op : ∀ i : {c : V // c ∈ˢ C}, (D.stage i).Point → (D.stage i).Point)
    (hproject : ∀ a b, a.Extends b → project a ⊆ˢ project b)
    (hgraph : ∀ i, project (FieldCode.decode i.val) = unaryFieldGraph (D.stage i) (op i))
    (i : {c : V // c ∈ˢ C}) (x : (D.stage i).Point) :
    value (familyUnion C (project ∘ FieldCode.decode)) x.val = (op i x).val := by
  apply value_eq_of_pair (D.join_isFunction project ?_ hproject)
  · apply mem_familyUnion.mpr
    refine ⟨i.val, i.property, ?_⟩
    change kpair x.val (op i x).val ∈ˢ project (FieldCode.decode i.val)
    rw [hgraph]
    exact mem_unaryFieldGraph.mpr ⟨x, rfl⟩
  · intro j
    rw [hgraph]
    exact graph_isFunction _ _

private theorem binary_eq (project : FieldCode V → V)
    (op : ∀ i : {c : V // c ∈ˢ C}, (D.stage i).Point → (D.stage i).Point → (D.stage i).Point)
    (hproject : ∀ a b, a.Extends b → project a ⊆ˢ project b)
    (hgraph : ∀ i, project (FieldCode.decode i.val) = binaryFieldGraph (D.stage i) (op i))
    (i : {c : V // c ∈ˢ C}) (x y : (D.stage i).Point) :
    value (familyUnion C (project ∘ FieldCode.decode)) (kpair x.val y.val) = (op i x y).val := by
  apply value_eq_of_pair (D.join_isFunction project ?_ hproject)
  · apply mem_familyUnion.mpr
    refine ⟨i.val, i.property, ?_⟩
    change kpair (kpair x.val y.val) (op i x y).val ∈ˢ project (FieldCode.decode i.val)
    rw [hgraph]
    exact mem_binaryFieldGraph.mpr ⟨x, y, rfl⟩
  · intro j
    rw [hgraph]
    exact graph_isFunction _ _

private noncomputable def unary (project : FieldCode V → V)
    (op : ∀ i : {c : V // c ∈ˢ C}, (D.stage i).Point → (D.stage i).Point)
    (hproject : ∀ a b, a.Extends b → project a ⊆ˢ project b)
    (hgraph : ∀ i, project (FieldCode.decode i.val) = unaryFieldGraph (D.stage i) (op i))
    (x : D.Point) : D.Point :=
  ⟨value (familyUnion C (project ∘ FieldCode.decode)) x.val, by
    obtain ⟨i, a, rfl⟩ := D.locate x
    change value _ a.val ∈ˢ D.carrier
    rw [D.unary_eq project op hproject hgraph i a]
    exact (D.lift i (op i a)).property⟩

private noncomputable def binary (project : FieldCode V → V)
    (op : ∀ i : {c : V // c ∈ˢ C}, (D.stage i).Point → (D.stage i).Point → (D.stage i).Point)
    (hproject : ∀ a b, a.Extends b → project a ⊆ˢ project b)
    (hgraph : ∀ i, project (FieldCode.decode i.val) = binaryFieldGraph (D.stage i) (op i))
    (x y : D.Point) : D.Point :=
  ⟨value (familyUnion C (project ∘ FieldCode.decode)) (kpair x.val y.val), by
    obtain ⟨i, a, b, rfl, rfl⟩ := D.locateTwo x y
    change value _ (kpair a.val b.val) ∈ˢ D.carrier
    rw [D.binary_eq project op hproject hgraph i a b]
    exact (D.lift i (op i a b)).property⟩

private noncomputable def zero : D.Point := D.lift D.first ((D.base D.first).embedding 0)
private noncomputable def one : D.Point := D.lift D.first ((D.base D.first).embedding 1)

private noncomputable def add : D.Point → D.Point → D.Point :=
  D.binary FieldCode.addition (fun _ => (· + ·)) (fun _ _ h => h.addition)
    (fun i => congrArg FieldCode.addition (D.stageCode i))

private noncomputable def mul : D.Point → D.Point → D.Point :=
  D.binary FieldCode.multiplication (fun _ => (· * ·)) (fun _ _ h => h.multiplication)
    (fun i => congrArg FieldCode.multiplication (D.stageCode i))

private noncomputable def neg : D.Point → D.Point :=
  D.unary FieldCode.negation (fun _ => Neg.neg) (fun _ _ h => h.negation)
    (fun i => congrArg FieldCode.negation (D.stageCode i))

private noncomputable def inv : D.Point → D.Point :=
  D.unary FieldCode.inverse (fun _ => Inv.inv) (fun _ _ h => h.inverse)
    (fun i => congrArg FieldCode.inverse (D.stageCode i))

private theorem lift_zero (i : {c : V // c ∈ˢ C}) :
    D.lift i 0 = D.zero := by
  apply Subtype.ext
  have h (j : {c : V // c ∈ˢ C}) :
      (0 : (D.stage j).Point).val = (0 : K.Point).val := by
    have hf := (D.base j).embedding_val (0 : K.Point)
    rwa [(D.base j).embedding.map_zero] at hf
  change (0 : (D.stage i).Point).val = ((D.base D.first).embedding (0 : K.Point)).val
  rw [(D.base D.first).embedding.map_zero, h i, h D.first]

private theorem lift_one (i : {c : V // c ∈ˢ C}) :
    D.lift i 1 = D.one := by
  apply Subtype.ext
  have h (j : {c : V // c ∈ˢ C}) :
      (1 : (D.stage j).Point).val = (1 : K.Point).val := by
    have hf := (D.base j).embedding_val (1 : K.Point)
    rwa [(D.base j).embedding.map_one] at hf
  change (1 : (D.stage i).Point).val = ((D.base D.first).embedding (1 : K.Point)).val
  rw [(D.base D.first).embedding.map_one, h i, h D.first]

private theorem lift_add (i : {c : V // c ∈ˢ C}) (x y : (D.stage i).Point) :
    D.lift i (x + y) = D.add (D.lift i x) (D.lift i y) :=
  Subtype.ext (D.binary_eq FieldCode.addition (fun _ => (· + ·)) (fun _ _ h => h.addition)
    (fun j => congrArg FieldCode.addition (D.stageCode j)) i x y).symm

private theorem lift_mul (i : {c : V // c ∈ˢ C}) (x y : (D.stage i).Point) :
    D.lift i (x * y) = D.mul (D.lift i x) (D.lift i y) :=
  Subtype.ext (D.binary_eq FieldCode.multiplication (fun _ => (· * ·)) (fun _ _ h => h.multiplication)
    (fun j => congrArg FieldCode.multiplication (D.stageCode j)) i x y).symm

private theorem lift_neg (i : {c : V // c ∈ˢ C}) (x : (D.stage i).Point) :
    D.lift i (-x) = D.neg (D.lift i x) :=
  Subtype.ext (D.unary_eq FieldCode.negation (fun _ => Neg.neg) (fun _ _ h => h.negation)
    (fun j => congrArg FieldCode.negation (D.stageCode j)) i x).symm

private theorem lift_inv (i : {c : V // c ∈ˢ C}) (x : (D.stage i).Point) :
    D.lift i x⁻¹ = D.inv (D.lift i x) :=
  Subtype.ext (D.unary_eq FieldCode.inverse (fun _ => Inv.inv) (fun _ _ h => h.inverse)
    (fun j => congrArg FieldCode.inverse (D.stageCode j)) i x).symm

private theorem lift_injective (i : {c : V // c ∈ˢ C})
    {x y : (D.stage i).Point} (h : D.lift i x = D.lift i y) : x = y :=
  Subtype.ext (congrArg (fun p : D.Point => p.val) h)

private noncomputable def laws : FieldLaws D.Point where
  zero := D.zero
  one := D.one
  add := D.add
  mul := D.mul
  neg := D.neg
  inv := D.inv
  add_zero x := by
    obtain ⟨i, a, rfl⟩ := D.locate x
    rw [← D.lift_zero i, ← D.lift_add, Lean.Grind.Semiring.add_zero]
  add_comm x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := D.locateTwo x y
    simp only [← D.lift_add, Lean.Grind.Semiring.add_comm a b]
  add_assoc x y z := by
    obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := D.locateThree x y z
    simp only [← D.lift_add, Lean.Grind.Semiring.add_assoc]
  mul_assoc x y z := by
    obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := D.locateThree x y z
    simp only [← D.lift_mul, Lean.Grind.Semiring.mul_assoc]
  mul_one x := by
    obtain ⟨i, a, rfl⟩ := D.locate x
    rw [← D.lift_one i, ← D.lift_mul, Lean.Grind.Semiring.mul_one]
  mul_comm x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := D.locateTwo x y
    simp only [← D.lift_mul, Lean.Grind.CommSemiring.mul_comm a b]
  mul_add x y z := by
    obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := D.locateThree x y z
    simp only [← D.lift_mul, ← D.lift_add, Lean.Grind.Semiring.left_distrib]
  zero_mul x := by
    obtain ⟨i, a, rfl⟩ := D.locate x
    simp only [← D.lift_zero i, ← D.lift_mul, Lean.Grind.Semiring.zero_mul]
  add_neg x := by
    obtain ⟨i, a, rfl⟩ := D.locate x
    simp only [← D.lift_neg, ← D.lift_add, ← D.lift_zero i, Lean.Grind.AddCommGroup.add_neg_cancel]
  zero_ne_one := by
    rw [← D.lift_zero D.first, ← D.lift_one D.first]
    intro h
    exact Lean.Grind.Field.zero_ne_one (D.lift_injective D.first h)
  inv_zero := by
    simp only [← D.lift_zero D.first, ← D.lift_inv, Lean.Grind.Field.inv_zero]
  mul_inv_cancel := by
    intro x hx
    obtain ⟨i, a, rfl⟩ := D.locate x
    have ha : a ≠ 0 := fun he => hx (he ▸ D.lift_zero i)
    simp only [← D.lift_inv, ← D.lift_mul, ← D.lift_one i,
      Lean.Grind.Field.mul_inv_cancel ha]

private noncomputable def field : InternalField V := ⟨D.carrier, (D.laws).toField⟩

private theorem included (i : {c : V // c ∈ˢ C}) :
    FieldInclusion (D.stage i) D.field := by
  let incl : FieldEmbedding (D.stage i).Point D.field.Point := {
    toFun := D.lift i
    injective := fun _ _ h => D.lift_injective i h
    map_zero := D.lift_zero i
    map_one := by
      change D.lift i (1 : (D.stage i).Point) =
        @OfNat.ofNat D.Point 1 (D.laws.toField.toSemiring.ofNat 1)
      rw [(D.laws).toField_one]
      exact D.lift_one i
    map_add := D.lift_add i
    map_mul := D.lift_mul i
    map_neg := D.lift_neg i }
  exact ⟨incl, fun _ => rfl⟩

end FieldChain

private noncomputable def FieldCode.bound (S : V) : V :=
  let graphs := power (binUnion (prod S S) (prod (prod S S) S))
  prod (power S) (prod graphs (prod graphs (prod graphs graphs)))

private theorem FieldCode.mem_bound {S : V} (F : InternalField V) (hF : F.carrier ⊆ˢ S) :
    (ofField F).encode ∈ˢ bound S := by
  have hu (f : F.Point → F.Point) :
      unaryFieldGraph F f ∈ˢ power (binUnion (prod S S) (prod (prod S S) S)) := by
    apply mem_power.mpr
    intro z hz
    obtain ⟨x, rfl⟩ := mem_unaryFieldGraph.mp hz
    exact mem_binUnion.mpr (Or.inl (kpair_mem_prod.mpr
      ⟨hF _ x.property, hF _ (f x).property⟩))
  have hb (f : F.Point → F.Point → F.Point) :
      binaryFieldGraph F f ∈ˢ power (binUnion (prod S S) (prod (prod S S) S)) := by
    apply mem_power.mpr
    intro z hz
    obtain ⟨x, y, rfl⟩ := mem_binaryFieldGraph.mp hz
    exact mem_binUnion.mpr (Or.inr (kpair_mem_prod.mpr
      ⟨kpair_mem_prod.mpr ⟨hF _ x.property, hF _ y.property⟩, hF _ (f x y).property⟩))
  exact kpair_mem_prod.mpr ⟨mem_power.mpr hF, kpair_mem_prod.mpr
    ⟨hb _, kpair_mem_prod.mpr ⟨hb _, kpair_mem_prod.mpr ⟨hu _, hu _⟩⟩⟩⟩

private abbrev FieldPointProperty (K : InternalField V) :=
  ∀ F : InternalField V, FieldInclusion K F → F.Point → Prop

private noncomputable def fieldCandidates (K : InternalField V) (S : V)
    (good : FieldPointProperty K) : V :=
  sep (FieldCode.bound S) (fun c => ∃ (F : InternalField V) (hKF : FieldInclusion K F),
    (FieldCode.ofField F).encode = c ∧ F.carrier ⊆ˢ S ∧ ∀ x, good F hKF x)

private theorem fieldCandidate_mem {K : InternalField V} {S : V} {good : FieldPointProperty K}
    (F : InternalField V) (hKF : FieldInclusion K F) (hFS : F.carrier ⊆ˢ S)
    (hgood : ∀ x, good F hKF x) : (FieldCode.ofField F).encode ∈ˢ fieldCandidates K S good :=
  mem_sep.mpr ⟨FieldCode.mem_bound F hFS, F, hKF, rfl, hFS, hgood⟩

private theorem fieldCandidates_hasUpperBounds {K : InternalField V} {S : V}
    (good : FieldPointProperty K)
    (hstep : ∀ (F G : InternalField V) (hKF : FieldInclusion K F) (hKG : FieldInclusion K G)
      (hFG : FieldInclusion F G) (x : F.Point), good F hKF x → good G hKG (hFG.embedding x)) :
    HasChainUpperBounds FieldCode.lt (fieldCandidates K S good) := by
  classical
  intro C hC
  obtain ⟨first, hfirst⟩ := hC.2.1
  have rep (i : {c : V // c ∈ˢ C}) :
      ∃ (F : InternalField V) (hKF : FieldInclusion K F),
        (FieldCode.ofField F).encode = i.val ∧ F.carrier ⊆ˢ S ∧ ∀ x, good F hKF x :=
    (mem_sep.mp (hC.1 _ i.property)).2
  let F (i : {c : V // c ∈ˢ C}) := Classical.choose (rep i)
  let base (i : {c : V // c ∈ˢ C}) : FieldInclusion K (F i) :=
    Classical.choose (Classical.choose_spec (rep i))
  have hs (i : {c : V // c ∈ˢ C}) :
      (FieldCode.ofField (F i)).encode = i.val ∧
        (F i).carrier ⊆ˢ S ∧ ∀ x, good (F i) (base i) x :=
    Classical.choose_spec (Classical.choose_spec (rep i))
  let D : FieldChain K C := {
    stage := F
    stageCode := fun i => by rw [← (hs i).1, FieldCode.decode_encode]
    base := base
    first := ⟨first, hfirst⟩
    compare := fun i j => by
      rcases hC.2.2.trichotomy i.property j.property with h | h | h
      · exact Or.inl h.1
      · exact Or.inl (by rw [h]; exact FieldCode.Extends.refl _)
      · exact Or.inr h.1 }
  let G := D.field
  have hKG : FieldInclusion K G := (D.base D.first).trans (D.included D.first)
  have hGS : G.carrier ⊆ˢ S := by
    intro x hx
    obtain ⟨i, a, h⟩ := D.locate ⟨x, hx⟩
    have he : a.val = x := congrArg Subtype.val h
    exact he ▸ (hs i).2.1 a.val a.property
  have hg (x : G.Point) : good G hKG x := by
    obtain ⟨i, a, h⟩ := D.locate x
    have he : (D.included i).embedding a = x :=
      Subtype.ext (((D.included i).embedding_val a).trans (congrArg Subtype.val h))
    exact he ▸ hstep (D.stage i) G (D.base i) hKG (D.included i) a ((hs i).2.2 a)
  refine ⟨(FieldCode.ofField G).encode, fieldCandidate_mem G hKG hGS hg, ?_⟩
  intro c hc
  let i : {c : V // c ∈ˢ C} := ⟨c, hc⟩
  have hle := FieldCode.extends_of_inclusion (D.included i)
  have hi : FieldCode.decode c = FieldCode.ofField (F i) := D.stageCode i
  by_cases he : FieldCode.ofField (F i) = FieldCode.ofField G
  · exact Or.inl ((hs i).1.symm.trans (congrArg FieldCode.encode he))
  · exact Or.inr (by simpa only [FieldCode.lt, hi, FieldCode.decode_encode] using And.intro hle he)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Among extensions on a fixed set whose elements satisfy an
inclusion-stable property, an extension of the given base field has maximal carrier.
**Proof:** Order the internal set of graph codes by inclusion. Take unions of
the carriers and operation graphs along chains, where each element inherits
its property from a stage. Apply Zorn to the resulting partial order.
**Formalization:** The reservoir is an actual set, and the embedding into each
candidate fixes all the base-field points. -/
theorem exists_maximalField_with_property (hAC : AxiomOfChoice V)
    (K : InternalField V) (S : V) (hKS : K.carrier ⊆ˢ S)
    (good : ∀ F : InternalField V, FieldInclusion K F → F.Point → Prop)
    (hK : ∀ x, good K (FieldInclusion.refl K) x)
    (hstep : ∀ (F G : InternalField V) (hKF : FieldInclusion K F) (hKG : FieldInclusion K G)
      (hFG : FieldInclusion F G) (x : F.Point), good F hKF x → good G hKG (hFG.embedding x)) :
    ∃ (F : InternalField V) (hKF : FieldInclusion K F), F.carrier ⊆ˢ S ∧ (∀ x, good F hKF x) ∧
      ∀ (G : InternalField V) (hKG : FieldInclusion K G), G.carrier ⊆ˢ S →
        (∀ x, good G hKG x) → FieldInclusion F G → G.carrier ⊆ˢ F.carrier := by
  classical
  obtain ⟨code, hcode, hmax⟩ := zorn hAC (FieldCode.strictOrder (fieldCandidates K S good))
    ⟨_, fieldCandidate_mem K (FieldInclusion.refl K) hKS hK⟩
    (fieldCandidates_hasUpperBounds good hstep)
  obtain ⟨F, hKF, hEq, hFS, hg⟩ := (mem_sep.mp hcode).2
  refine ⟨F, hKF, hFS, hg, ?_⟩
  intro G hKG hGS hGG hFG
  by_cases h : FieldCode.ofField F = FieldCode.ofField G
  · have he : F.carrier = G.carrier := congrArg FieldCode.carrier h
    exact fun x hx => he.symm ▸ hx
  · exfalso
    apply hmax _ (fieldCandidate_mem G hKG hGS hGG)
    rw [← hEq]
    simpa only [FieldCode.lt, FieldCode.decode_encode] using
      And.intro (FieldCode.extends_of_inclusion hFG) h

end Jech.Chapter05
