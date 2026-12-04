import Jech.Chapter05.FieldVectorSpaces
import Jech.Chapter05.FieldLaws
import Jech.Chapter05.AdjoinFieldMap

/-!
# Fields on sets and embeddings

A field extension is a field together with an embedding of a specified base
field. Here both fields have actual set carriers. Working with the subtype
of carrier members lets us perform algebra without repeating membership
hypotheses. The set-theoretic constructions use the original carriers and
the graphs of their operations.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter07 Lean.Grind

universe u v w

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** An embedding of fields is an injective function preserving the
two constants and the ring operations.
**Rationale:** An extension records the specified map on its base field.
**Formalization:** The operation equalities use the field instances on the two types. -/
structure FieldEmbedding (K : Type u) (L : Type v) [Field K] [Field L] where
  toFun : K → L
  injective : Function.Injective toFun
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
  map_neg : ∀ a, toFun (-a) = -toFun a

namespace FieldEmbedding

variable {K : Type u} {L : Type v} {M : Type w} [Field K] [Field L] [Field M]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Apply the underlying function of the field embedding.
**Rationale:** Coercion makes application use ordinary function notation. -/
private instance : CoeFun (FieldEmbedding K L) (fun _ => K → L) where
  coe := FieldEmbedding.toFun

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** An embedding preserves the operations of the underlying ring.
**Proof:** These equalities occur in the embedding record.
**Formalization:** The ring map has the same underlying function. -/
theorem toFieldMap (e : FieldEmbedding K L) : FieldMap e.toFun :=
  ⟨e.map_zero, e.map_one, e.map_add, e.map_mul, e.map_neg⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** An operation-preserving function between fields as an embedding.
**Rationale:** Such a function is injective since a field has no proper nonzero
ideal. The proof uses multiplication by an inverse.
**Formalization:** The field source and target supply the needed inverse laws. -/
def ofFieldMap {f : K → L} (h : FieldMap f) : FieldEmbedding K L :=
  ⟨f, h.injective, h.map_zero, h.map_one, h.map_add, h.map_mul, h.map_neg⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** Every field embedding preserves reciprocal.
**Proof:** The underlying ring map has this property between fields.
**Formalization:** Reciprocal preservation uses the field operations on both carriers. -/
theorem map_inv (e : FieldEmbedding K L) (a : K) : e (a⁻¹) = (e a)⁻¹ :=
  e.toFieldMap.map_inv a

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** The identity field embedding.
**Rationale:** This is the extension of a field by itself.
**Formalization:** Both field instances are the same instance. -/
def id : FieldEmbedding K K := ofFieldMap FieldMap.id

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Composition of field embeddings.
**Rationale:** Composition preserves the base-field agreement through towers.
**Formalization:** The composite has the source of the first map and the target of the second. -/
def comp (g : FieldEmbedding L M) (f : FieldEmbedding K L) : FieldEmbedding K M :=
  ofFieldMap (g.toFieldMap.comp f.toFieldMap)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** Composite embeddings apply the two maps in order.
**Proof:** Unfold composition.
**Formalization:** The equality is pointwise on the typed source. -/
@[simp] theorem comp_apply (g : FieldEmbedding L M) (f : FieldEmbedding K L) (a : K) :
    g.comp f a = g (f a) := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** An embedding taking a point to zero takes it from zero.
**Proof:** The map preserves zero and is injective.
**Formalization:** The zeros are the typed field constants. -/
theorem map_ne_zero (f : FieldEmbedding K L) {a : K} (ha : a ≠ 0) : f a ≠ 0 :=
  fun h => ha (f.injective (h.trans f.map_zero.symm))

private noncomputable def inverseFun (e : FieldEmbedding K L)
    (h : Function.Surjective e) (b : L) : K :=
  Classical.choose (h b)

private theorem apply_inverseFun (e : FieldEmbedding K L)
    (h : Function.Surjective e) (b : L) : e (inverseFun e h b) = b :=
  Classical.choose_spec (h b)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** The inverse embedding of a surjective field embedding.
**Rationale:** Each point has one preimage, and the original embedding reflects the
algebraic operations.
**Formalization:** The preimage is unique by injectivity. -/
noncomputable def inverse (e : FieldEmbedding K L) (h : Function.Surjective e) :
    FieldEmbedding L K :=
  ofFieldMap (f := inverseFun e h) {
    map_zero := e.injective (by rw [apply_inverseFun, e.map_zero])
    map_one := e.injective (by rw [apply_inverseFun, e.map_one])
    map_add a b := e.injective (by rw [apply_inverseFun, e.map_add, apply_inverseFun, apply_inverseFun])
    map_mul a b := e.injective (by rw [apply_inverseFun, e.map_mul, apply_inverseFun, apply_inverseFun])
    map_neg a := e.injective (by rw [apply_inverseFun, e.map_neg, apply_inverseFun]) }

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** The embedding takes the inverse image back to the original value.
**Proof:** This holds by the defining property of the chosen preimage.
**Formalization:** The chosen inverse function is the embedding function of the inverse record. -/
@[simp] theorem apply_inverse (e : FieldEmbedding K L) (h : Function.Surjective e) (b : L) :
    e (e.inverse h b) = b := apply_inverseFun e h b

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** The inverse embedding cancels the original embedding.
**Proof:** The defining property of the inverse and injectivity identify the original point.
**Formalization:** The equality uses the source field points. -/
@[simp] theorem inverse_apply (e : FieldEmbedding K L) (h : Function.Surjective e) (a : K) :
    e.inverse h (e a) = a := e.injective (e.apply_inverse h (e a))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** Pointwise equal field embeddings coincide.
**Proof:** A field embedding is its function with proofs of its preservation laws.
**Formalization:** The remaining structure fields are propositions. -/
theorem ext {e g : FieldEmbedding K L} (h : ∀ a, e a = g a) : e = g := by
  have he : e.toFun = g.toFun := funext h
  cases e
  cases g
  cases he
  rfl

end FieldEmbedding

private def fieldLawsFromInjection {K : Type u} {L : Type v} [Field L]
    (f : K → L) (hf : Function.Injective f) (zero one : K)
    (add mul : K → K → K) (neg inv : K → K)
    (map_zero : f zero = 0) (map_one : f one = 1)
    (map_add : ∀ x y, f (add x y) = f x + f y)
    (map_mul : ∀ x y, f (mul x y) = f x * f y)
    (map_neg : ∀ x, f (neg x) = -f x)
    (map_inv : ∀ x, f (inv x) = (f x)⁻¹) : FieldLaws K where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  inv := inv
  add_zero a := hf (by rw [map_add, map_zero, Semiring.add_zero])
  add_comm a b := hf (by rw [map_add, map_add, Semiring.add_comm])
  add_assoc a b c := hf (by simp only [map_add, Semiring.add_assoc])
  mul_assoc a b c := hf (by simp only [map_mul, Semiring.mul_assoc])
  mul_one a := hf (by rw [map_mul, map_one, Semiring.mul_one])
  mul_comm a b := hf (by rw [map_mul, map_mul, CommRing.mul_comm])
  mul_add a b c := hf (by simp only [map_mul, map_add, Semiring.left_distrib])
  zero_mul a := hf (by rw [map_mul, map_zero, Semiring.zero_mul])
  add_neg a := hf (by rw [map_add, map_neg, map_zero, AddCommGroup.add_neg_cancel])
  zero_ne_one ha := Field.zero_ne_one (map_zero.symm.trans ((congrArg f ha).trans map_one))
  inv_zero := hf (by rw [map_inv, map_zero, Field.inv_zero])
  mul_inv_cancel {a} ha := hf (by
    have hz : f a ≠ 0 := fun h => ha (hf (h.trans map_zero.symm))
    rw [map_mul, map_inv, Field.mul_inv_cancel hz, map_one])

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** A field on an internal set, with algebra carried out on its
subtype of members.
**Rationale:** The carrier remains an actual set throughout the construction.
**Formalization:** The field structure is on the subtype of members of the internal carrier. -/
structure InternalField (V : Type u) [SetTheory V] where
  carrier : V
  field : Field {x : V // x ∈ˢ carrier}

namespace InternalField

variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** A point of the field is a set belonging to its carrier.
**Rationale:** All typed algebra is on these members.
**Formalization:** Its first projection is the represented set. -/
abbrev Point (F : InternalField V) := {x : V // x ∈ˢ F.carrier}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** The field operations on the members of an internal field.
**Rationale:** This exposes the stored field operations to Lean. -/
private instance (F : InternalField V) : Field F.Point := F.field

variable (F : InternalField V)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Guarded conversion of a set to a field point.
**Rationale:** Restricted function graphs need values only on the carrier.
Outside it the conversion uses zero.
**Formalization:** The fallback uses the bundled field zero. -/
noncomputable def point (x : V) : F.Point := by
  classical
  exact if h : x ∈ˢ F.carrier then ⟨x, h⟩ else 0

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** The guarded conversion recovers a member of the carrier.
**Proof:** Its membership proof selects the first branch.
**Formalization:** The original value and its carrier proof give the subtype point. -/
@[simp] theorem point_val (x : F.Point) : F.point x.val = x := by
  unfold point
  rw [dite_eq_left x.property]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** The member of the field with the specified value in its carrier.
**Rationale:** This expresses the on-carrier case of the guarded conversion.
**Formalization:** The result has the original set as its first projection. -/
theorem point_of_mem {x : V} (hx : x ∈ˢ F.carrier) : F.point x = ⟨x, hx⟩ := by
  unfold point
  rw [dite_eq_left hx]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Addition on the set carrier, totalized through the guarded conversion.
**Rationale:** Its restriction is the original typed addition.
**Formalization:** Both membership guards are evaluated before applying typed addition. -/
noncomputable def add (x y : V) : V := (F.point x + F.point y).val

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Multiplication on the set carrier, totalized through the guarded conversion.
**Rationale:** Its restriction is the original typed multiplication.
**Formalization:** Both membership guards are evaluated before applying typed multiplication. -/
noncomputable def mul (x y : V) : V := (F.point x * F.point y).val

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Negation on the set carrier, totalized through the guarded conversion.
**Rationale:** Its restriction is the original typed negation.
**Formalization:** The first projection returns the actual carrier member. -/
noncomputable def neg (x : V) : V := (-F.point x).val

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Reciprocal on the set carrier, totalized through the guarded conversion.
**Rationale:** Its restriction is the original typed reciprocal.
**Formalization:** The first projection returns the actual reciprocal. -/
noncomputable def inv (x : V) : V := (F.point x)⁻¹.val

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** The field operations satisfy the existing internal field predicate.
**Proof:** Push all field equalities through the projection to the carrier.
**Formalization:** The carrier and the constants are exactly those of the bundled field. -/
theorem isFieldOn : IsFieldOn F.carrier (0 : F.Point).val (1 : F.Point).val F.add F.mul F.neg F.inv where
  zero_mem := (0 : F.Point).property
  one_mem := (1 : F.Point).property
  zero_ne_one h := Field.zero_ne_one (Subtype.ext h)
  add_closed {_ _} _ _ := (F.point _ + F.point _).property
  mul_closed {_ _} _ _ := (F.point _ * F.point _).property
  neg_closed {_} _ := (-F.point _).property
  inv_closed {_} _ := ((F.point _)⁻¹).property
  add_comm _ _ := congrArg Subtype.val (Semiring.add_comm _ _)
  add_assoc _ _ _ := by simp [add, Semiring.add_assoc]
  add_zero hx := by simp [F.point_of_mem hx, add, Semiring.add_zero]
  zero_add hx := by simp [F.point_of_mem hx, add, AddCommMonoid.zero_add]
  add_neg _ := by simp [add, neg, AddCommGroup.add_neg_cancel]
  mul_comm _ _ := congrArg Subtype.val (CommRing.mul_comm _ _)
  mul_assoc _ _ _ := by simp [mul, Semiring.mul_assoc]
  mul_one hx := by simp [F.point_of_mem hx, mul, Semiring.mul_one]
  one_mul hx := by simp [F.point_of_mem hx, mul, Semiring.one_mul]
  mul_zero _ := by simp [mul, Semiring.mul_zero]
  zero_mul _ := by simp [mul, Semiring.zero_mul]
  mul_add _ _ _ := by simp [mul, add, Semiring.left_distrib]
  add_mul _ _ _ := by simp [mul, add, Semiring.right_distrib]
  inv_zero := by simp [inv, Field.inv_zero]
  mul_inv_cancel {a} ha h := by
    have hp : F.point a ≠ 0 := by
      rw [F.point_of_mem ha]
      exact fun he => h (congrArg Subtype.val he)
    unfold mul inv
    rw [F.point_val, Field.mul_inv_cancel hp]

variable {K zero one : V} {addK mulK : V → V → V} {negK invK : V → V}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Bundle the previous internal field data as a field on its members.
**Rationale:** Carry membership proofs for each operation along with its value.
**Formalization:** Numerals and powers are supplied by the field laws bridge. -/
def ofIsFieldOn (h : IsFieldOn K zero one addK mulK negK invK) : InternalField V where
  carrier := K
  field := FieldLaws.toField {
    zero := ⟨zero, h.zero_mem⟩
    one := ⟨one, h.one_mem⟩
    add a b := ⟨addK a.val b.val, h.add_closed a.property b.property⟩
    mul a b := ⟨mulK a.val b.val, h.mul_closed a.property b.property⟩
    neg a := ⟨negK a.val, h.neg_closed a.property⟩
    inv a := ⟨invK a.val, h.inv_closed a.property⟩
    add_zero a := Subtype.ext (h.add_zero a.property)
    add_comm a b := Subtype.ext (h.add_comm a.property b.property)
    add_assoc a b c := Subtype.ext (h.add_assoc a.property b.property c.property)
    mul_assoc a b c := Subtype.ext (h.mul_assoc a.property b.property c.property)
    mul_one a := Subtype.ext (h.mul_one a.property)
    mul_comm a b := Subtype.ext (h.mul_comm a.property b.property)
    mul_add a b c := Subtype.ext (h.mul_add a.property b.property c.property)
    zero_mul a := Subtype.ext (h.zero_mul a.property)
    add_neg a := Subtype.ext (h.add_neg a.property)
    zero_ne_one := fun he => h.zero_ne_one (congrArg Subtype.val he)
    inv_zero := Subtype.ext h.inv_zero
    mul_inv_cancel := fun {a} ha => Subtype.ext (h.mul_inv_cancel a.property (fun he => ha (Subtype.ext he))) }

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** A subset closed under the two constants and all field operations.
**Rationale:** Such a subset carries a subfield with its original membership.
**Formalization:** Closure is expressed on points of the larger field. -/
structure FieldSubset (A : V) : Prop where
  subset : A ⊆ˢ F.carrier
  zero_mem : (0 : F.Point).val ∈ˢ A
  one_mem : (1 : F.Point).val ∈ˢ A
  add_mem : ∀ {x y : F.Point}, x.val ∈ˢ A → y.val ∈ˢ A → (x + y).val ∈ˢ A
  mul_mem : ∀ {x y : F.Point}, x.val ∈ˢ A → y.val ∈ˢ A → (x * y).val ∈ˢ A
  neg_mem : ∀ {x : F.Point}, x.val ∈ˢ A → (-x).val ∈ˢ A
  inv_mem : ∀ {x : F.Point}, x.val ∈ˢ A → x⁻¹.val ∈ˢ A

variable {A : V}

private def subfieldPoint (h : F.FieldSubset A) (x : {x : V // x ∈ˢ A}) : F.Point :=
  ⟨x.val, h.subset x.val x.property⟩

private def subfieldLaws (h : F.FieldSubset A) : FieldLaws {x : V // x ∈ˢ A} :=
  fieldLawsFromInjection (F.subfieldPoint h) (fun _ _ he => Subtype.ext (congrArg (fun x : F.Point => x.val) he))
    ⟨(0 : F.Point).val, h.zero_mem⟩ ⟨(1 : F.Point).val, h.one_mem⟩
    (fun a b => ⟨(F.subfieldPoint h a + F.subfieldPoint h b).val, h.add_mem a.property b.property⟩)
    (fun a b => ⟨(F.subfieldPoint h a * F.subfieldPoint h b).val, h.mul_mem a.property b.property⟩)
    (fun a => ⟨(-F.subfieldPoint h a).val, h.neg_mem a.property⟩)
    (fun a => ⟨(F.subfieldPoint h a)⁻¹.val, h.inv_mem a.property⟩)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Give a closed subset the restricted field operations.
**Rationale:** The inclusion into the original field witnesses each algebraic law.
**Formalization:** The new carrier is definitionally the given subset. -/
def subfield (h : F.FieldSubset A) : InternalField V :=
  ⟨A, (F.subfieldLaws h).toField⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** The original-member embedding of a subfield.
**Rationale:** Each point is sent to the same set regarded as a member of the larger carrier.
**Formalization:** The underlying map changes only the membership proof. -/
def subfieldEmbedding (h : F.FieldSubset A) : FieldEmbedding (F.subfield h).Point F.Point where
  toFun := F.subfieldPoint h
  injective := fun _ _ he => Subtype.ext (congrArg (fun x : F.Point => x.val) he)
  map_zero := rfl
  map_one := congrArg (F.subfieldPoint h) (F.subfieldLaws h).toField_one
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** The subfield embedding sends each point to the same underlying set.
**Proof:** The inclusion adds only a proof of membership in the larger carrier.
**Formalization:** The values agree definitionally as elements of the set universe. -/
@[simp] theorem subfieldEmbedding_val (h : F.FieldSubset A) (x : (F.subfield h).Point) :
    (F.subfieldEmbedding h x).val = x.val := rfl

section Internalize
variable {X : Type v} (f : X → {x : V // x ∈ˢ A})

private noncomputable def codeCarrier : V :=
  sep A (fun y => ∃ x, (f x).val = y)

private def encode (x : X) : {y : V // y ∈ˢ codeCarrier f} :=
  ⟨(f x).val, mem_sep.mpr ⟨(f x).property, x, rfl⟩⟩

private theorem encode_surjective (x : {y : V // y ∈ˢ codeCarrier f}) :
    ∃ y, encode f y = x := by
  obtain ⟨y, hy⟩ := (mem_sep.mp x.property).2
  exact ⟨y, Subtype.ext hy⟩

private noncomputable def decode (x : {y : V // y ∈ˢ codeCarrier f}) : X :=
  Classical.choose (encode_surjective f x)

private theorem encode_decode (x : {y : V // y ∈ˢ codeCarrier f}) : encode f (decode f x) = x :=
  Classical.choose_spec (encode_surjective f x)

private theorem decode_encode (hf : Function.Injective f) (x : X) : decode f (encode f x) = x :=
  hf (Subtype.ext (congrArg (fun y : {y : V // y ∈ˢ codeCarrier f} => y.val)
    (encode_decode f (encode f x))))

variable [Field X]

private noncomputable def internalizedLaws (hf : Function.Injective f) :
    FieldLaws {y : V // y ∈ˢ codeCarrier f} :=
  fieldLawsFromInjection (decode f)
    (fun a b h => (encode_decode f a).symm.trans ((congrArg (encode f) h).trans (encode_decode f b)))
    (encode f 0) (encode f 1)
    (fun a b => encode f (decode f a + decode f b))
    (fun a b => encode f (decode f a * decode f b))
    (fun a => encode f (-decode f a))
    (fun a => encode f (decode f a)⁻¹)
    (decode_encode f hf _) (decode_encode f hf _)
    (fun _ _ => decode_encode f hf _) (fun _ _ => decode_encode f hf _)
    (fun _ => decode_encode f hf _) (fun _ => decode_encode f hf _)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Transport a typed field to the image of an injective encoding into an actual set.
**Rationale:** Separation constructs the field carrier and transport supplies the operations.
**Formalization:** Each carrier point has a uniquely determined decoded value. -/
noncomputable def internalize (hf : Function.Injective f) : InternalField V :=
  ⟨codeCarrier f, (internalizedLaws f hf).toField⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** The transported field's carrier lies in the original code set.
**Proof:** The carrier is obtained by Separation on the code set.
**Formalization:** The relation is internal subset inclusion. -/
theorem internalize_subset (hf : Function.Injective f) : (internalize f hf).carrier ⊆ˢ A :=
  sep_subset

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** The original encoding as an embedding into the transported field.
**Rationale:** The transported operations are defined by encoding their values.
**Formalization:** The map retains the encoded set as its first projection. -/
noncomputable def internalizeEmbedding (hf : Function.Injective f) :
    FieldEmbedding X (internalize f hf).Point where
  toFun := encode f
  injective := fun _ _ h => hf (Subtype.ext (congrArg (fun y : {y : V // y ∈ˢ codeCarrier f} => y.val) h))
  map_zero := rfl
  map_one := (internalizedLaws f hf).toField_one.symm
  map_add a b := by
    change encode f (a + b) = encode f (decode f (encode f a) + decode f (encode f b))
    rw [decode_encode f hf, decode_encode f hf]
  map_mul a b := by
    change encode f (a * b) = encode f (decode f (encode f a) * decode f (encode f b))
    rw [decode_encode f hf, decode_encode f hf]
  map_neg a := by
    change encode f (-a) = encode f (-decode f (encode f a))
    rw [decode_encode f hf]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** Encoding into the transported field preserves the given codes.
**Proof:** Transport leaves the value of each encoded subtype point unchanged.
**Formalization:** Equality is in the set universe, with no subtype coercion. -/
@[simp] theorem internalizeEmbedding_val (hf : Function.Injective f) (x : X) :
    (internalizeEmbedding f hf x).val = (f x).val := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** Every point of the transported field represents a point of the original field.
**Proof:** Separation retained exactly the image of the encoding.
**Formalization:** Decoding assigns each such point its unique original element. -/
theorem internalizeEmbedding_surjective (hf : Function.Injective f) :
    ∀ y, ∃ x, internalizeEmbedding f hf x = y :=
  encode_surjective f

end Internalize

section Quotient
variable {X : Type v} (f : {x : V // x ∈ˢ A} → X)
variable (hf : Function.Surjective f)

private noncomputable def classCode (x : X) : V :=
  sep A (fun z => ∃ hz : z ∈ˢ A, f ⟨z, hz⟩ = x)

private noncomputable def quotientEncoding (x : X) : {z : V // z ∈ˢ power A} :=
  ⟨classCode f x, mem_power.mpr sep_subset⟩

include hf in
private theorem quotientEncoding_injective : Function.Injective (quotientEncoding f) := by
  intro x y h
  obtain ⟨z, hz⟩ := hf x
  have hm : z.val ∈ˢ classCode f x := mem_sep.mpr ⟨z.property, z.property, hz⟩
  have he : classCode f x = classCode f y :=
    congrArg (fun a : {z : V // z ∈ˢ power A} => a.val) h
  obtain ⟨hzy, hy⟩ := (mem_sep.mp (he ▸ hm)).2
  exact hz.symm.trans hy

variable [Field X]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** The field on the actual set of fibres of a surjective code map.
**Rationale:** Each element is represented by its entire equivalence class of codes.
**Formalization:** The fibres are subsets of the code set and form a set by Separation
inside its power set. The field operations are transported to these subsets. -/
noncomputable def internalizeQuotient : InternalField V :=
  internalize (quotientEncoding f) (quotientEncoding_injective f hf)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Definition:** Send each field element to its actual class of codes.
**Rationale:** This is the operator-preserving identification between the typed quotient
and the set quotient.
**Formalization:** Its value represents the whole fibre as an element of the power set. -/
noncomputable def internalizeQuotientEmbedding :
    FieldEmbedding X (internalizeQuotient f hf).Point :=
  internalizeEmbedding (quotientEncoding f) (quotientEncoding_injective f hf)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** A member of the code set belongs to the class of precisely its decoded element.
**Proof:** Separation retains exactly the fibre.
**Formalization:** The left side is membership in the actual fibre set. -/
theorem mem_internalizeQuotientEmbedding (x : X) (z : {z : V // z ∈ˢ A}) :
    z.val ∈ˢ (internalizeQuotientEmbedding f hf x).val ↔ f z = x := by
  change z.val ∈ˢ classCode f x ↔ _
  constructor
  · intro h
    obtain ⟨_, he⟩ := (mem_sep.mp h).2
    exact he
  · intro h
    exact mem_sep.mpr ⟨z.property, z.property, h⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p.50.
**Statement:** Every member of the set quotient is the class of some field element.
**Proof:** The carrier consists exactly of fibres of the code map.
**Formalization:** The quantified target is the subtype of actual quotient members. -/
theorem internalizeQuotientEmbedding_surjective :
    Function.Surjective (internalizeQuotientEmbedding f hf) :=
  internalizeEmbedding_surjective (quotientEncoding f) (quotientEncoding_injective f hf)

end Quotient

end InternalField

namespace FieldEmbedding
variable {V : Type u} [SetTheory V] {F G : InternalField V}

/-- **Source:** Jech, Chapter 5, the field-extension application, p.50.
**Definition:** The actual internal graph of an embedding.
**Rationale:** Set-sized chain constructions manipulate graphs of these maps.
**Formalization:** The graph is taken on the exact source carrier. -/
noncomputable def internalGraph (e : FieldEmbedding F.Point G.Point) : V :=
  graph F.carrier (fun x => (e (F.point x)).val)

/-- **Source:** Jech, Chapter 5, the field-extension application, p.50.
**Statement:** Internal graph evaluation on a point gives its embedded value.
**Proof:** The guarded point conversion recovers the original point.
**Formalization:** Evaluation has an explicit source membership witness. -/
theorem value_internalGraph (e : FieldEmbedding F.Point G.Point) (x : F.Point) :
    value e.internalGraph x.val = (e x).val := by
  rw [internalGraph, value_graph_on _ _ x.property, F.point_val]

/-- **Source:** Jech, Chapter 5, the field-extension application, p.50.
**Statement:** The internal graph is an injection between the two carrier sets.
**Proof:** The typed embedding has values in the target and is injective.
**Formalization:** The graph domain is the whole source carrier. -/
theorem internalGraph_isInjectionFrom (e : FieldEmbedding F.Point G.Point) :
    IsInjectionFrom e.internalGraph F.carrier G.carrier :=
  graph_isInjectionFrom (fun x _ => (e (F.point x)).property) (by
    intro x y hx hy he
    have hi := congrArg (fun p : F.Point => p.val) (e.injective (Subtype.ext he))
    rw [F.point_of_mem hx, F.point_of_mem hy] at hi
    exact hi)

/-- **Source:** Jech, Chapter 5, the field-extension application, p.50.
**Statement:** A surjective embedding gives a bijection between the actual field carriers.
**Proof:** Transfer injectivity and surjectivity to its internal graph.
**Formalization:** The codomain of the graph is the whole target carrier. -/
theorem internalGraph_isBijectionFrom (e : FieldEmbedding F.Point G.Point)
    (h : Function.Surjective e) : IsBijectionFrom e.internalGraph F.carrier G.carrier := by
  apply graph_isBijectionFrom (fun x _ => (e (F.point x)).property)
  · intro x y hx hy he
    have hi := congrArg (fun p : F.Point => p.val) (e.injective (Subtype.ext he))
    rw [F.point_of_mem hx, F.point_of_mem hy] at hi
    exact hi
  · intro y hy
    obtain ⟨x, he⟩ := h ⟨y, hy⟩
    exact ⟨x.val, x.property, by rw [F.point_val, he]⟩

end FieldEmbedding
end Jech.Chapter05
