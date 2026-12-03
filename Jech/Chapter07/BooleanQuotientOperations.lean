import Jech.Chapter07.BooleanIdeals

/-!
# Operations on an actual quotient carrier

## Well-defined operations without chosen representatives

The quotient construction in equations (7.16)–(7.18) uses the actual
equivalence classes introduced in Chapter 1. Before specializing to
an ideal, isolate the condition that makes the operations meaningful:
equivalent inputs must have equivalent joins, meets, and complements.
Such an equivalence is a **congruence**. To retain a nontrivial Boolean
algebra, the classes of zero and one must also be distinct.

One can describe the quotient join as $[x]+[y]=[x+y]$, but choosing a
representative for every class would be unnecessary. Instead, for
classes $U$ and $W$, form all classes $[x+y]$ with $x\in U$ and
$y\in W$, and take their union. Congruence makes every class in this
nonempty family equal, so its union is exactly the intended class.
The same construction works for meet, and a unary version works for
complement.

Every object in this construction is a set in the original universe:
the equivalence relation, its classes and quotient, the product of
two classes, and the Replacement images used by the operations.
No choice of a representative function is required.

<details class="proof" markdown="1">
<summary>Verifying the lifted operations and quotient algebra</summary>

Suppose $U=[x]$ and $W=[y]$. If $u\in U$ and $w\in W$, then
$u$ is equivalent to $x$ and $w$ is equivalent to $y$. Compatibility
of the binary operation gives $[u+w]=[x+y]$. Thus every constituent
in the defining union equals $[x+y]$. The pair $(x,y)$ itself occurs
because each representative lies in its own class, proving the
reverse inclusion. This verifies the displayed operation equation.

To verify any Boolean identity in the quotient, write each of its
finitely many inputs as a class, use these operation equations, and
apply the original identity to the representatives. The only possible
failure of the source's nontriviality requirement would be equality
of the zero and unit classes, which the proper-congruence condition
excludes explicitly.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, well-defined quotient operations
in (7.17), p.80. **Definition:** Lift a binary operation by taking the
union of its output classes over all pairs of input-class members.
**Rationale:** For compatible operations this is one common output
class. **Formalization:** Uses only internal products, Replacement and
union, without selecting representatives. -/
noncomputable def booleanQuotientBinary (R B : V) (op : V → V → V) (U W : V) : V :=
  sUnion (image (fun p => equivClass R B (op (pairFirst p) (pairSecond p))) (prod U W))

/-- **Source:** Jech, Chapter 7, quotient complementation in (7.17),
p.80. **Definition:** Lift a unary operation by the union of all
output classes of members of the input class.
**Rationale:** Compatibility makes these classes equal.
**Formalization:** This is an actual set operation, independent of a
representative-choice function. -/
noncomputable def booleanQuotientUnary (R B : V) (op : V → V) (U : V) : V :=
  sUnion (image (fun x => equivClass R B (op x)) U)

/-- **Source:** Jech, Chapter 7, binary class equations (7.17), p.80.
**Statement:** The constructed binary operation on two equivalence
classes equals the class of the operation on their representatives.
**Proof:** Compatibility makes every output class equal; the pair
of original representatives supplies the reverse inclusion.
**Formalization:** Well-definedness is proved from the explicit
equivalence and compatibility conditions. -/
theorem booleanQuotientBinary_class {R B : V} (hR : IsEquivalenceOn R B)
    {op : V → V → V} (hclosed : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → op x y ∈ˢ B)
    (hcongr : ∀ {x x' y y'}, x ∈ˢ B → x' ∈ˢ B → y ∈ˢ B → y' ∈ˢ B →
      kpair x x' ∈ˢ R → kpair y y' ∈ˢ R → kpair (op x y) (op x' y') ∈ˢ R)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanQuotientBinary R B op (equivClass R B x) (equivClass R B y) =
      equivClass R B (op x y) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨D, hD, hzD⟩ := mem_sUnion.mp hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hD
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair] at hzD
    have hu' := mem_equivClass.mp hu
    have hw' := mem_equivClass.mp hw
    have he := equivClass_eq_of_related hR (hclosed hu'.1 hw'.1) (hclosed hx hy)
      (hcongr hu'.1 hx hw'.1 hy hu'.2 hw'.2)
    exact he ▸ hzD
  · intro hz
    apply mem_sUnion.mpr
    refine ⟨equivClass R B (op x y), mem_image.mpr ⟨kpair x y,
      kpair_mem_prod.mpr ⟨mem_own_equivClass hR hx, mem_own_equivClass hR hy⟩, ?_⟩, hz⟩
    rw [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, complement class equation (7.17),
p.80. **Statement:** The constructed unary operation of a class is
the class of the operation on a representative.
**Proof:** All output classes agree by compatibility, and the
representative belongs to its own class.
**Formalization:** Explicitly verifies representative independence. -/
theorem booleanQuotientUnary_class {R B : V} (hR : IsEquivalenceOn R B)
    {op : V → V} (hclosed : ∀ {x}, x ∈ˢ B → op x ∈ˢ B)
    (hcongr : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → kpair x y ∈ˢ R → kpair (op x) (op y) ∈ˢ R)
    {x : V} (hx : x ∈ˢ B) :
    booleanQuotientUnary R B op (equivClass R B x) = equivClass R B (op x) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨D, hD, hzD⟩ := mem_sUnion.mp hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hD
    have hu' := mem_equivClass.mp hu
    exact (equivClass_eq_of_related hR (hclosed hu'.1) (hclosed hx)
      (hcongr hu'.1 hx hu'.2)) ▸ hzD
  · intro hz
    exact mem_sUnion.mpr ⟨equivClass R B (op x),
      mem_image.mpr ⟨x, mem_own_equivClass hR hx, rfl⟩, hz⟩

variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, requirements for the quotient
construction (7.16)–(7.17), p.80. **Definition:** A proper Boolean
congruence is an internal equivalence relation compatible with all
operations that does not identify zero and one.
**Rationale:** These are exactly the properties needed for a
nontrivial quotient algebra.
**Formalization:** The ideal-generated relation is proved to satisfy
these conditions in the subsequent construction; they are not new axioms. -/
structure IsBooleanCongruence (_hB : IsBooleanAlgebraOn B zero one join meet neg) (R : V) : Prop where
  equivalence : IsEquivalenceOn R B
  proper : ¬ kpair zero one ∈ˢ R
  join_congr : ∀ {x x' y y'}, x ∈ˢ B → x' ∈ˢ B → y ∈ˢ B → y' ∈ˢ B →
    kpair x x' ∈ˢ R → kpair y y' ∈ˢ R → kpair (join x y) (join x' y') ∈ˢ R
  meet_congr : ∀ {x x' y y'}, x ∈ˢ B → x' ∈ˢ B → y ∈ˢ B → y' ∈ˢ B →
    kpair x x' ∈ˢ R → kpair y y' ∈ˢ R → kpair (meet x y) (meet x' y') ∈ˢ R
  neg_congr : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → kpair x y ∈ˢ R → kpair (neg x) (neg y) ∈ˢ R

variable {hB : IsBooleanAlgebraOn B zero one join meet neg} {R : V}

/-- **Source:** Jech, Chapter 7, quotient join in (7.17), p.80.
**Statement:** Joining two classes gives the class of their join.
**Proof:** Apply the general binary lifting theorem to join compatibility.
**Formalization:** This evaluates the actual class-based operation. -/
theorem IsBooleanCongruence.join_class (hR : IsBooleanCongruence hB R)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanQuotientBinary R B join (equivClass R B x) (equivClass R B y) =
      equivClass R B (join x y) :=
  booleanQuotientBinary_class hR.equivalence hB.join_closed hR.join_congr hx hy

/-- **Source:** Jech, Chapter 7, quotient meet in (7.17), p.80.
**Statement:** Meeting two classes gives the class of their meet.
**Proof:** Apply the general binary lifting theorem to meet compatibility.
**Formalization:** No representative choice enters the operation. -/
theorem IsBooleanCongruence.meet_class (hR : IsBooleanCongruence hB R)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanQuotientBinary R B meet (equivClass R B x) (equivClass R B y) =
      equivClass R B (meet x y) :=
  booleanQuotientBinary_class hR.equivalence hB.meet_closed hR.meet_congr hx hy

/-- **Source:** Jech, Chapter 7, quotient complement in (7.17), p.80.
**Statement:** The complement of a class is the class of the complement.
**Proof:** Apply the unary lifting theorem to complement compatibility.
**Formalization:** This is equality of the actual equivalence classes. -/
theorem IsBooleanCongruence.neg_class (hR : IsBooleanCongruence hB R)
    {x : V} (hx : x ∈ˢ B) :
    booleanQuotientUnary R B neg (equivClass R B x) = equivClass R B (neg x) :=
  booleanQuotientUnary_class hR.equivalence hB.neg_closed hR.neg_congr hx

/-- **Source:** Jech, Chapter 7, the quotient is a Boolean algebra,
equation (7.17), p.80. **Statement:** The actual equivalence-class
carrier with the constructed operations is a nontrivial Boolean algebra.
**Proof:** Represent finitely many class inputs, evaluate each lifted
operation, and transport every source law to its class.
**Formalization:** All Boolean identities, closure and nontriviality
are checked for the actual internal quotient. -/
theorem IsBooleanCongruence.quotientAlgebra (hR : IsBooleanCongruence hB R) :
    IsBooleanAlgebraOn (quotient R B) (equivClass R B zero) (equivClass R B one)
      (booleanQuotientBinary R B join) (booleanQuotientBinary R B meet)
      (booleanQuotientUnary R B neg) := by
  have hclass : ∀ x, x ∈ˢ B → equivClass R B x ∈ˢ quotient R B :=
    fun x hx => mem_quotient.mpr ⟨x, hx, rfl⟩
  refine ⟨hclass zero hB.zero_mem, hclass one hB.one_mem, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hR.proper ((equivClass_eq_iff hR.equivalence hB.zero_mem hB.one_mem).mp he)
  · intro U W hU hW
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    rw [hR.join_class hx hy]
    exact hclass _ (hB.join_closed hx hy)
  · intro U W hU hW
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    rw [hR.meet_class hx hy]
    exact hclass _ (hB.meet_closed hx hy)
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    rw [hR.neg_class hx]
    exact hclass _ (hB.neg_closed hx)
  · intro U W hU hW
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    rw [hR.join_class hx hy, hR.join_class hy hx, hB.join_comm hx hy]
  · intro U W hU hW
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    rw [hR.meet_class hx hy, hR.meet_class hy hx, hB.meet_comm hx hy]
  · intro U W Z hU hW hZ
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    obtain ⟨z, hz, rfl⟩ := mem_quotient.mp hZ
    rw [hR.join_class hx hy, hR.join_class (hB.join_closed hx hy) hz,
      hR.join_class hy hz, hR.join_class hx (hB.join_closed hy hz), hB.join_assoc hx hy hz]
  · intro U W Z hU hW hZ
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    obtain ⟨z, hz, rfl⟩ := mem_quotient.mp hZ
    rw [hR.meet_class hx hy, hR.meet_class (hB.meet_closed hx hy) hz,
      hR.meet_class hy hz, hR.meet_class hx (hB.meet_closed hy hz), hB.meet_assoc hx hy hz]
  · intro U W Z hU hW hZ
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    obtain ⟨z, hz, rfl⟩ := mem_quotient.mp hZ
    rw [hR.join_class hy hz, hR.meet_class hx (hB.join_closed hy hz),
      hR.meet_class hx hy, hR.meet_class hx hz,
      hR.join_class (hB.meet_closed hx hy) (hB.meet_closed hx hz), hB.meet_join_distrib hx hy hz]
  · intro U W Z hU hW hZ
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    obtain ⟨z, hz, rfl⟩ := mem_quotient.mp hZ
    rw [hR.meet_class hy hz, hR.join_class hx (hB.meet_closed hy hz),
      hR.join_class hx hy, hR.join_class hx hz,
      hR.meet_class (hB.join_closed hx hy) (hB.join_closed hx hz), hB.join_meet_distrib hx hy hz]
  · intro U W hU hW
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    rw [hR.join_class hx hy, hR.meet_class hx (hB.join_closed hx hy), hB.meet_join_absorb hx hy]
  · intro U W hU hW
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    rw [hR.meet_class hx hy, hR.join_class hx (hB.meet_closed hx hy), hB.join_meet_absorb hx hy]
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    rw [hR.neg_class hx, hR.join_class hx (hB.neg_closed hx), hB.join_neg hx]
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    rw [hR.neg_class hx, hR.meet_class hx (hB.neg_closed hx), hB.meet_neg hx]

/-- **Source:** Jech, Chapter 7, quotient homomorphism (7.18), p.80.
**Definition:** Map each algebra member to its actual equivalence class.
**Rationale:** This is the canonical projection onto the quotient.
**Formalization:** The map is an internal graph on the exact source carrier. -/
noncomputable def booleanQuotientMap (R B : V) : V := graph B (equivClass R B)

/-- **Source:** Jech, Chapter 7, evaluation of (7.18), p.80.
**Statement:** The projection graph evaluates to the actual class
at every source member. **Proof:** Evaluate its defining graph.
**Formalization:** The original equivalence-class constructor is retained. -/
theorem booleanQuotientMap_value {x : V} (hx : x ∈ˢ B) :
    value (booleanQuotientMap R B) x = equivClass R B x := value_graph_on _ _ hx

/-- **Source:** Jech, Chapter 7, surjectivity of (7.18), p.80.
**Statement:** The canonical graph maps onto the actual quotient carrier.
**Proof:** Every quotient member is the class of a carrier member.
**Formalization:** Includes exact domain and range equalities. -/
theorem booleanQuotientMap_onto (R B : V) :
    IsFunctionOnto (booleanQuotientMap R B) B (quotient R B) := by
  refine ⟨graph_isFunctionFrom (fun x hx => mem_quotient.mpr ⟨x, hx, rfl⟩), ?_⟩
  rw [booleanQuotientMap, ran_graph_eq_image]
  apply ext
  intro U
  rw [mem_image, mem_quotient]

/-- **Source:** Jech, Chapter 7, quotient is a homomorphic image,
equation (7.18), p.80. **Statement:** The canonical quotient projection
is a Boolean homomorphism onto the constructed quotient algebra.
**Proof:** Evaluate the projection and use the three proved class
operation equations.
**Formalization:** Both the homomorphism and its target algebra are
constructed internal objects. -/
theorem IsBooleanCongruence.quotientMap_homomorphism (hR : IsBooleanCongruence hB R) :
    IsBooleanHomomorphism hB hR.quotientAlgebra (booleanQuotientMap R B) := by
  refine ⟨(booleanQuotientMap_onto R B).1, booleanQuotientMap_value hB.zero_mem,
    booleanQuotientMap_value hB.one_mem, ?_, ?_, ?_⟩
  · intro x y hx hy
    rw [booleanQuotientMap_value (hB.join_closed hx hy),
      booleanQuotientMap_value hx, booleanQuotientMap_value hy, hR.join_class hx hy]
  · intro x y hx hy
    rw [booleanQuotientMap_value (hB.meet_closed hx hy),
      booleanQuotientMap_value hx, booleanQuotientMap_value hy, hR.meet_class hx hy]
  · intro x hx
    rw [booleanQuotientMap_value (hB.neg_closed hx), booleanQuotientMap_value hx, hR.neg_class hx]

end Jech.Chapter07
