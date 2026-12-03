import Jech.Chapter01.Classes
import Jech.Chapter01.Functions

/-!
# Relations and functions on classes

## Formulas still make sense when a set bound is absent

The preceding constructions began with sets of pairs. We can use many
of the same descriptions for classes. A **class relation** is a
condition $R(x,y)$ on two sets. Its graph class consists of all pairs
$(x,y)$ satisfying that condition. The arguments $x$ and $y$ remain
sets; calling the graph a class does not introduce a new sort of
element into the membership universe.

The domain and range are described by the same existential conditions:

$$
\operatorname{dom}(R)=\{x:\exists y\ R(x,y)\},\qquad
\operatorname{ran}(R)=\{y:\exists x\ R(x,y)\}.
$$

The field is their union. Each formula specifies a class, but these
classes need not be sets. For a set relation we proved domain and
range were sets by bounding them inside its double union. With a
proper graph class, there is no such set bound to start from.

For example, the condition $y=x$ describes the identity assignment on
every set. Its domain and range are the universal class. Its graph
is a proper class, although it is described by an elementary formula.

<details class="proof" markdown="1">
<summary>Proof that the identity graph is proper</summary>

If the graph were a set, its domain would be a set by the domain
construction. That domain contains every set, contradicting the
nonexistence of a universal set.

</details>

The formal development represents a class by a predicate and records
first-order definability separately. This is a distinction between how
classes are represented and which descriptions belong to the book's
first-order language. It does not make arbitrary classes into sets.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, pp. 11–12, class-function definition.
**Definition:** A class relation is a function when each input has at most one
output. **Rationale:** Undefined inputs remain permissible.
**Formalization notes:** This reuses the partial Replacement bridge's predicate. -/
abbrev IsClassFunction (R : ClassRelation V) : Prop :=
  Jech.Foundations.SingleValued R

/-- **Source:** Jech, Chapter 1, pp. 10–12, domain extended to classes.
**Definition:** The domain class consists of inputs having a related output.
**Rationale:** The same existential condition defines set and class domains.
**Formalization notes:** No set bound is assumed. -/
def classDomain (R : ClassRelation V) : Class V := fun x => ∃ y, R x y

/-- **Source:** Jech, Chapter 1, pp. 10–12, range extended to classes.
**Definition:** The range class consists of outputs having a related input.
**Rationale:** This extends the set-level range predicate.
**Formalization notes:** Set-sizedness follows only with an appropriate hypothesis. -/
def classRange (R : ClassRelation V) : Class V := fun y => ∃ x, R x y

/-- **Source:** Jech, Chapter 1, pp. 10–12, field extended to classes.
**Definition:** The field class is the union of the domain and range classes.
**Rationale:** It collects every coordinate occurring in the relation.
**Formalization notes:** Class union is a predicate operation. -/
def classField (R : ClassRelation V) : Class V :=
  classUnion (classDomain R) (classRange R)

/-- **Source:** Jech, Chapter 1, pp. 11–12, class function on a class.
**Definition:** A class function on `C` has domain exactly `C`.
**Rationale:** The domain is fixed independently of any codomain.
**Formalization notes:** Equality of classes is predicate extensionality. -/
def IsClassFunctionOn (R : ClassRelation V) (C : Class V) : Prop :=
  IsClassFunction R ∧ classDomain R = C

/-- **Source:** Jech, Chapter 1, pp. 11–12, class mapping.
**Definition:** A class function from `C` to `D` has domain `C` and range
included in `D`. **Rationale:** This extends the ordinary mapping convention.
**Formalization notes:** No set of all such class functions is asserted. -/
def IsClassFunctionFrom (R : ClassRelation V) (C D : Class V) : Prop :=
  IsClassFunctionOn R C ∧ ClassSubset (classRange R) D

/-- **Source:** Jech, Chapter 1, pp. 11–12, onto class function.
**Definition:** A class function from `C` onto `D` has range equal to `D`.
**Rationale:** Surjectivity strengthens range inclusion to equality.
**Formalization notes:** The carrier classes may be proper. -/
def IsClassFunctionOnto (R : ClassRelation V) (C D : Class V) : Prop :=
  IsClassFunctionFrom R C D ∧ classRange R = D

/-- **Source:** Jech, Chapter 1, pp. 11–12, one-to-one class function.
**Definition:** A class relation is injective when a shared output forces equal
inputs. **Rationale:** This is the graph form of injectivity.
**Formalization notes:** Functionality is imposed separately when needed. -/
def IsClassInjective (R : ClassRelation V) : Prop :=
  ∀ x y z, R x z → R y z → x = y

/-!
## Class functions and unique outputs

A **class function** is a class relation with at most one output at
each input:

$$R(x,y)\ \text{and}\ R(x,z)\quad\Longrightarrow\quad y=z.$$

Every member of its domain consequently has exactly one output.
The domain may itself be a proper class, as in the identity example,
and it need not include every set. Undefined inputs are permitted.

A class function on $C$ has domain exactly $C$. A class function
from $C$ to $D$ additionally has range included in $D$; it is onto
$D$ when that inclusion is equality. It is injective when an output
has at most one input. These descriptions have the same meanings as
for set functions. We can express their laws directly in terms of
related inputs and outputs, without assigning a value to an input
outside the domain.
-/

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, unique class-function values.
**Statement:** Each member of a class function's domain has exactly one output.
**Proof idea:** Domain membership supplies existence; functionality supplies
uniqueness. **Formalization notes:** This relational statement avoids constructing
a metalevel evaluation selector. -/
theorem class_function_value_unique {R : ClassRelation V} (hR : IsClassFunction R)
    {x : V} (hx : classDomain R x) : ∃ y, R x y ∧ ∀ z, R x z → z = y := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy, fun z hz => hR x z y hz hy⟩

/-!
## Restriction, composition, and the two image operations

Restricting $R$ to a class $C$ adds the condition $x\in C$ to
$R(x,y)$. The restricted domain is
$\operatorname{dom}(R)\cap C$. If $R$ is a class function, its
restriction is one too: removing pairs cannot destroy uniqueness.

The composite of $S$ followed by $R$ is described by

$$(R\circ S)(x,z)\quad\Longleftrightarrow\quad
\exists y\bigl(S(x,y)\ \text{and}\ R(y,z)\bigr).$$

The **direct image** of a class $C$ under $R$ is described using a
related input from $C$: 

$$R[C]=\{y:\exists x\in C\ R(x,y)\}.$$

Its **inverse image** of a class $D$ is the class of inputs having
an output in $D$:

$$R^{-1}(D)=\{x:\exists y\in D\ R(x,y)\}.$$

These are class descriptions even when no bounding set is known.
They should not be read as existence assertions for new sets. The
inverse relation is simply the reversed condition $R(y,x)$; as
before, reversing an injective class relation gives a class function.
Reversing a class function exchanges its domain and range, but it
need not preserve functionality without injectivity.
-/

/-- **Source:** Jech, Chapter 1, pp. 11–12, class restriction.
**Definition:** Restriction retains exactly those related pairs whose first
coordinate lies in `C`. **Rationale:** It imposes the input-class condition.
**Formalization notes:** This is meaningful for arbitrary class relations. -/
def classRestriction (R : ClassRelation V) (C : Class V) : ClassRelation V :=
  fun x y => C x ∧ R x y

/-- **Source:** Jech, Chapter 1, pp. 11–12, class composition.
**Definition:** Compose class relations through an intermediate coordinate.
**Rationale:** This is the same relational composition as for set graphs.
**Formalization notes:** `classComposition R S` applies `S` first. -/
def classComposition (R S : ClassRelation V) : ClassRelation V :=
  fun x z => ∃ y, S x y ∧ R y z

/-- **Source:** Jech, Chapter 1, pp. 11–12, inverse image for classes.
**Definition:** The inverse image of a class contains inputs with a related
output in that class. **Rationale:** It is the existential graph description.
**Formalization notes:** Inputs outside the domain are excluded automatically. -/
def classPreimage (R : ClassRelation V) (C : Class V) : Class V :=
  fun x => ∃ y, C y ∧ R x y

/-- **Source:** Jech, Chapter 1, pp. 11–12, inverse class relation.
**Definition:** Reverse the coordinates of a class relation.
**Rationale:** For an injective class function this gives its inverse function.
**Formalization notes:** The relation itself is defined without injectivity. -/
def classInverse (R : ClassRelation V) : ClassRelation V := fun x y => R y x

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, restriction preserves functions.
**Statement:** A restricted class function is a class function.
**Proof idea:** The original uniqueness property remains valid for retained pairs.
**Formalization notes:** No set construction or Choice principle is involved. -/
theorem classRestriction_isFunction {R : ClassRelation V}
    (hR : IsClassFunction R) (C : Class V) : IsClassFunction (classRestriction R C) :=
  fun x y z hy hz => hR x y z hy.2 hz.2

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, composition preserves functions.
**Statement:** Composing class functions gives a class function.
**Proof idea:** First identify the intermediate values, then the final outputs.
**Formalization notes:** Domain compatibility is needed only for an exact-domain claim. -/
theorem classComposition_isFunction {R S : ClassRelation V}
    (hR : IsClassFunction R) (hS : IsClassFunction S) :
    IsClassFunction (classComposition R S) := by
  rintro x y z ⟨a, ha, hay⟩ ⟨b, hb, hbz⟩
  obtain rfl := hS x a b ha hb
  exact hR a y z hay hbz

/-!
## The familiar function arguments still apply

**Proposition.** Composition preserves class functionality. If
$\operatorname{ran}(S)\subseteq\operatorname{dom}(R)$, then
$\operatorname{dom}(R\circ S)=\operatorname{dom}(S)$.
An extension of a class function is equivalently a class function
with a larger domain that agrees on every original input.

<details class="proof" markdown="1">
<summary>Proof</summary>

Uniqueness of composite outputs follows in two steps: the inner class
function determines the intermediate value, and the outer one
determines the final value. If
$\operatorname{ran}(S)\subseteq\operatorname{dom}(R)$, every input of
$S$ has both steps available, so
$\operatorname{dom}(R\circ S)=\operatorname{dom}(S)$. Without that
condition some inputs can be lost, just as for set functions.

There is also an exact extension criterion. A class function $S$
extends $R$ when every pair related by $R$ is also related by $S$.
This implies domain inclusion and agreement of outputs wherever $R$
is defined. Conversely, domain inclusion ensures that $S$ has an
output at each old input; agreement identifies it with the original
output, so every old pair remains present. These arguments concern
the logical relations between inputs and outputs and do not require
the graph classes to be sets.

</details>

-/

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, compatible class composition.
**Statement:** If the inner range lies in the outer domain, the composite has
the inner domain. **Proof idea:** Each inner output then has an outer output.
**Formalization notes:** The result holds even without single-valuedness. -/
theorem classDomain_composition {R S : ClassRelation V}
    (h : ClassSubset (classRange S) (classDomain R)) :
    classDomain (classComposition R S) = classDomain S := by
  apply class_ext_iff.mpr
  intro x
  constructor
  · rintro ⟨z, y, hxy, _⟩
    exact ⟨y, hxy⟩
  · rintro ⟨y, hxy⟩
    obtain ⟨z, hyz⟩ := h y ⟨x, hxy⟩
    exact ⟨z, y, hxy, hyz⟩

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, class extension.
**Statement:** Extending a class function is equivalent to extending its domain
and agreeing with every original output wherever both graphs are defined.
**Proof idea:** Graph inclusion gives agreement by uniqueness; conversely domain
inclusion supplies an output which agreement identifies with the original one.
**Formalization notes:** Agreement is stated relationally to avoid chosen evaluators. -/
theorem classFunction_extension_iff {R S : ClassRelation V}
    (hS : IsClassFunction S) :
    (∀ x y, R x y → S x y) ↔
      ClassSubset (classDomain R) (classDomain S) ∧
        ∀ x y z, R x y → S x z → y = z := by
  constructor
  · intro h
    exact ⟨fun x ⟨y, hy⟩ => ⟨y, h x y hy⟩,
      fun x y z hy hz => hS x y z (h x y hy) hz⟩
  · rintro ⟨hd, ha⟩ x y hxy
    obtain ⟨z, hxz⟩ := hd x ⟨y, hxy⟩
    exact (ha x y z hxy hxz).symm ▸ hxz

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, class inverse.
**Statement:** The inverse of an injective class relation is a class function.
**Proof idea:** Swapping coordinates exchanges injectivity and single-valuedness.
**Formalization notes:** No proper class is represented by a set in this argument. -/
theorem classInverse_isFunction {R : ClassRelation V} (hR : IsClassInjective R) :
    IsClassFunction (classInverse R) := fun x y z hy hz => hR y z x hy hz

/-!
## Agreement with the set constructions

Whenever a set graph $f$ is available, it determines a class relation
by the condition $(x,y)\in f$. The class graph then has exactly the
members of $f$, provided $f$ is a relation. The class domain and range
are represented by the already constructed sets
$\operatorname{dom}(f)$ and $\operatorname{ran}(f)$.

The same agreement holds for restriction, composition, direct image,
inverse image, and reversal.

<details class="proof" markdown="1">
<summary>Proof of compatibility</summary>

For example, saying that $y$ is in the
class image of a set $A$ means that there is an $x\in A$ with
$(x,y)\in f$. This is exactly the membership rule for the set direct
image. Each other comparison follows by matching its defining
membership conditions.

</details>

These agreements let us change the mode of description without
changing the mathematics. When a set bound is available, we retain
the corresponding set construction. When it is absent, the class
predicate still expresses the relation, and an additional argument
is required before claiming set-sizedness.
-/

/-- **Source:** Jech, Chapter 1, pp. 10–12, sets as class relations.
**Definition:** A set graph gives the class relation of its pair memberships.
**Rationale:** This connects internal graph operations to the class vocabulary.
**Formalization notes:** Non-pair members are ignored unless `IsRelation` is assumed. -/
def setRelation (f : V) : ClassRelation V := fun x y => kpair x y ∈ˢ f

/-- **Source:** Jech, Chapter 1, pp. 10–12, class graph representation.
**Statement:** A set relation's graph class is the member class of the original
set. **Proof idea:** Every member has pair coordinates, and each related pair is
an original member. **Formalization notes:** The relation hypothesis excludes garbage. -/
theorem classGraph_setRelation {f : V} (hf : IsRelation f) :
    classRelationGraph (setRelation f) = classOf f := by
  apply class_ext_iff.mpr
  intro p
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact hxy
  · intro hp
    obtain ⟨x, y, rfl⟩ := hf p hp
    exact ⟨x, y, hp, rfl⟩

/-- **Source:** Jech, Chapter 1, pp. 10–12, domain compatibility.
**Statement:** The class domain of a set graph is represented by its set domain.
**Proof idea:** The existential pair conditions coincide.
**Formalization notes:** This verifies agreement of the two representation levels. -/
theorem classDomain_setRelation (f : V) :
    classDomain (setRelation f) = classOf (dom f) :=
  class_ext_iff.mpr fun _ => mem_dom.symm

/-- **Source:** Jech, Chapter 1, pp. 10–12, range compatibility.
**Statement:** The class range of a set graph is represented by its set range.
**Proof idea:** Both use the same existential pair condition.
**Formalization notes:** The theorem is a named representation bridge. -/
theorem classRange_setRelation (f : V) :
    classRange (setRelation f) = classOf (ran f) :=
  class_ext_iff.mpr fun _ => mem_ran.symm

/-- **Source:** Jech, Chapter 1, pp. 11–12, function compatibility.
**Statement:** A set-coded function induces a class function.
**Proof idea:** Their single-valuedness conditions are identical.
**Formalization notes:** No additional choice is made. -/
theorem setRelation_isClassFunction {f : V} (hf : IsFunction f) :
    IsClassFunction (setRelation f) := hf.2

/-- **Source:** Jech, Chapter 1, pp. 11–12, direct-image compatibility.
**Statement:** The class image under a set relation of a set's member class is
represented by the internal direct image.
**Proof idea:** Both membership conditions have the same witnessing graph pair.
**Formalization notes:** This does not use a partial evaluator. -/
theorem classImage_setRelation (f A : V) :
    classImage (setRelation f) (classOf A) = classOf (directImage f A) :=
  class_ext_iff.mpr fun _ => mem_directImage.symm

/-- **Source:** Jech, Chapter 1, pp. 11–12, inverse-image compatibility.
**Statement:** Class and set inverse images agree on set graph and set target.
**Proof idea:** Their existential graph conditions coincide.
**Formalization notes:** No injectivity assumption is needed. -/
theorem classPreimage_setRelation (f B : V) :
    classPreimage (setRelation f) (classOf B) = classOf (inverseImage f B) :=
  class_ext_iff.mpr fun _ => mem_inverseImage.symm

/-- **Source:** Jech, Chapter 1, pp. 11–12, inverse compatibility.
**Statement:** Reversing a set relation and then viewing it as a class agrees
with reversing its class relation.
**Proof idea:** Both exchange the two pair coordinates.
**Formalization notes:** Functionality is irrelevant for this compatibility. -/
theorem classInverse_setRelation (f : V) :
    classInverse (setRelation f) = setRelation (inverse f) := by
  apply funext
  intro x
  apply funext
  intro y
  exact propext kpair_mem_inverse.symm

/-- **Source:** Jech, Chapter 1, pp. 11–12, composition compatibility.
**Statement:** Class composition of set relations is represented by the internal
composite graph. **Proof idea:** Both quantify over the same intermediate value.
**Formalization notes:** Exact domains are handled by separate compatibility laws. -/
theorem classComposition_setRelation (f g : V) :
    classComposition (setRelation f) (setRelation g) = setRelation (compose f g) := by
  apply funext
  intro x
  apply funext
  intro z
  exact propext kpair_mem_compose.symm

/-!
## Equivalence classes can be proper classes

An equivalence relation on a class $C$ has its coordinates in $C$ and
satisfies reflexivity, symmetry, and transitivity there. The class of
$x\in C$ is still described by

$$[x]_R=\{y\in C:R(y,x)\}.$$

The proofs that related elements have equal classes and that classes
are disjoint or equal use only the equivalence laws. But the earlier
proof that a class was a set used Separation from a **set** carrier.
That step is unavailable for an arbitrary proper class.

**Example.** There is an equivalence relation on the universal
class whose every equivalence class is proper.

<details class="proof" markdown="1">
<summary>Proof</summary>

There is a decisive example. Let $C$ be the universal class and
relate every set to every other set. This relation is reflexive,
symmetric, and transitive. For any set $x$, its equivalence class is
the universal class itself. That class is proper, so this is an
equivalence relation with a proper equivalence class. No change of
representative can make that class into a set: every representative
describes the same universal class.

</details>

Consequently, a general class quotient cannot be treated as a set of
ordinary set members by repeating the power-set construction used
for a set carrier. The book returns to the handling of proper
class equivalence classes in its later development of Regularity.
Here the important point is to keep the valid class descriptions
separate from unjustified set-existence claims.

Replacement addresses a more limited and useful size question. If a
class relation is single-valued and we restrict its inputs to a set,
its outputs form a set. Its restricted graph is a set as well.
This is why a class function can be used to construct many ordinary
set functions without requiring its entire graph or entire domain
to be a set.
-/

/-- **Source:** Jech, Chapter 1, p. 12, class equivalence relations.
**Definition:** An equivalence relation on a class has only coordinates in that
class and is reflexive, symmetric, and transitive there.
**Rationale:** This extends the carrier-sensitive internal definition.
**Formalization notes:** No quotient set is asserted for a proper carrier. -/
def IsClassEquivalenceOn (R : ClassRelation V) (C : Class V) : Prop :=
  (∀ x y, R x y → C x ∧ C y) ∧
  (∀ x, C x → R x x) ∧
  (∀ x y, C x → C y → R x y → R y x) ∧
  (∀ x y z, C x → C y → C z → R x y → R y z → R x z)

/-- **Source:** Jech, Chapter 1, p. 12, class equivalence classes.
**Definition:** The class of `x` contains carrier members related to `x`.
**Rationale:** This is the same membership formula as for internal equivalence
classes. **Formalization notes:** The result is a predicate and may be proper. -/
def classEquivalenceClass (R : ClassRelation V) (C : Class V) (x : V) : Class V :=
  fun y => C y ∧ R y x

/-- **Source:** Jech, Chapter 1, p. 12, proper equivalence classes may occur.
**Statement:** There is a class equivalence relation having a proper equivalence
class. **Proof idea:** Relate every set to every other set; each equivalence class
is then the universal proper class.
**Formalization notes:** This verifies the warning preceding the Chapter 6 reference;
it does not implement the later Scott-trick construction. -/
theorem proper_class_equivalence_example :
    ∃ R : ClassRelation V, ∃ x : V,
      IsClassEquivalenceOn R universalClass ∧
        ProperClass (classEquivalenceClass R universalClass x) := by
  let R : ClassRelation V := fun _ _ => True
  refine ⟨R, empty, ?_, ?_⟩
  · exact ⟨fun _ _ _ => ⟨True.intro, True.intro⟩,
      fun _ _ => True.intro, fun _ _ _ _ _ => True.intro,
      fun _ _ _ _ _ _ _ _ => True.intro⟩
  · have he : classEquivalenceClass R universalClass (empty : V) =
        universalClass := by
      apply class_ext_iff.mpr
      intro x
      exact ⟨fun _ => True.intro, fun _ => ⟨True.intro, True.intro⟩⟩
    rw [he]
    exact universalClass_proper

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, class restriction domain.
**Statement:** The domain of a class restriction is the intersection of the
original domain with the restricting class.
**Proof idea:** Move the input condition outside the existential output witness.
**Formalization notes:** No set-sizedness assumption is used. -/
theorem classDomain_restriction (R : ClassRelation V) (C : Class V) :
    classDomain (classRestriction R C) = classInter (classDomain R) C := by
  apply class_ext_iff.mpr
  intro x
  exact ⟨fun ⟨y, hx, hxy⟩ => ⟨⟨y, hxy⟩, hx⟩,
    fun ⟨⟨y, hxy⟩, hx⟩ => ⟨y, hx, hxy⟩⟩

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, inverse class domain.
**Statement:** The domain of the inverse relation is the original range.
**Proof idea:** Both predicates assert existence of an input for an output.
**Formalization notes:** The equality holds by the definitions alone. -/
theorem classDomain_inverse (R : ClassRelation V) :
    classDomain (classInverse R) = classRange R := rfl

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 1, pp. 11–12, inverse class range.
**Statement:** The range of the inverse relation is the original domain.
**Proof idea:** Both predicates assert existence of an output for an input.
**Formalization notes:** This remains valid for proper class relations. -/
theorem classRange_inverse (R : ClassRelation V) :
    classRange (classInverse R) = classDomain R := rfl

/-- **Source:** Jech, Chapter 1, pp. 11–12, restriction compatibility.
**Statement:** Restricting a set graph and then passing to its class relation
agrees with restricting the associated class relation.
**Proof idea:** Both require graph membership and the input membership condition.
**Formalization notes:** The two conjuncts occur in opposite orders. -/
theorem classRestriction_setRelation (f A : V) :
    classRestriction (setRelation f) (classOf A) = setRelation (restrict f A) := by
  apply funext
  intro x
  apply funext
  intro y
  apply propext
  exact ⟨fun h => kpair_mem_restrict.mpr ⟨h.2, h.1⟩,
    fun h => ⟨(kpair_mem_restrict.mp h).2, (kpair_mem_restrict.mp h).1⟩⟩

end Jech.Chapter01
