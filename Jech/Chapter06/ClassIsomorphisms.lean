import Jech.Chapter06.MembershipRecursion

/-!
# Rigidity of transitive classes

## Membership determines every object

**Theorem 6.7.** Suppose $T$ and $U$ are transitive classes and
$\pi:T\to U$ is a bijection preserving membership in both directions:

$$x\in y\quad\Longleftrightarrow\quad
\pi(x)\in\pi(y).\tag{6.8}$$

Then $\pi(x)=x$ for every $x\in T$, and $T=U$. Consequently,
a transitive class has no nonidentity membership automorphism.

The important feature is transitivity on both sides. It allows an
element of $\pi(x)$ to be regarded as an object of the target class,
where surjectivity supplies a preimage. Without that closure, an
isomorphism of the relation visible inside a class need not determine
all the members of its objects.

<details class="proof" markdown="1">
<summary>Proof by membership induction</summary>

Assume $\pi(y)=y$ for every $y\in x$. Each such $y$ belongs to $T$,
so preservation gives $y=\pi(y)\in\pi(x)$; thus $x\subseteq\pi(x)$.
Conversely, take $z\in\pi(x)$. Transitivity of $U$ puts $z$ in $U$,
so $z=\pi(y)$ for some $y\in T$. Reflection of membership gives
$y\in x$, and the induction hypothesis gives $z=\pi(y)=y\in x$.
Extensionality proves $\pi(x)=x$. Its image is then precisely $T$,
while surjectivity says that image is $U$.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, class isomorphisms in Theorems 6.7 and
6.15, pp. 67, 69. **Definition:** An isomorphism maps the source class
into the target, is injective there, is onto the target, and preserves
and reflects the two relations.
**Rationale:** These are the complete class-bijection and relation requirements.
**Formalization:** The assignment is external; every set-domain graph is
available by the existing Replacement constructor. -/
structure IsClassIsomorphism (E R : V → V → Prop) (P Q : V → Prop)
    (F : V → V) : Prop where
  map : ∀ x, P x → Q (F x)
  injective : ∀ x, P x → ∀ y, P y → F x = F y → x = y
  surjective : ∀ y, Q y → ∃ x, P x ∧ F x = y
  relation : ∀ x, P x → ∀ y, P y → (E x y ↔ R (F x) (F y))

/-- **Source:** Jech, Chapter 6, image classes in Theorems 6.7 and
6.15, pp. 67, 69. **Definition:** The image class consists of values
attained at points of the domain class.
**Rationale:** A proper-class domain need not have a set-sized image.
**Formalization:** This is a predicate on V; no universal image set is asserted. -/
def ClassImage (F : V → V) (P : V → Prop) (y : V) : Prop :=
  ∃ x, P x ∧ F x = y

omit [SetTheory V] in
/-- **Source:** Jech, Chapter 6, range of a class isomorphism,
pp. 67, 69. **Statement:** Its target class is exactly its image class.
**Proof:** Mapping and surjectivity give the two implications.
**Formalization:** Equality is equality of class predicates. -/
theorem IsClassIsomorphism.target_eq_image {E R : V → V → Prop}
    {P Q : V → Prop} {F : V → V} (h : IsClassIsomorphism E R P Q F) :
    Q = ClassImage F P := by
  funext y
  apply propext
  constructor
  · exact h.surjective y
  · rintro ⟨x, hx, rfl⟩
    exact h.map x hx

/-- **Source:** Jech, Chapter 6, Theorem 6.7, p. 67.
**Statement:** A membership isomorphism between transitive classes is
the identity at every source point.
**Proof:** Membership induction proves opposite inclusions between x and
its image, using target transitivity and surjectivity for the reverse one.
**Formalization:** The proof explicitly covers all members of the image set. -/
theorem transitive_class_isomorphism_identity {T U : V → Prop} {F : V → V}
    (hT : IsTransitiveClass T) (hU : IsTransitiveClass U)
    (hF : IsClassIsomorphism (fun a b : V => a ∈ˢ b)
      (fun a b : V => a ∈ˢ b) T U F) {x : V} (hx : T x) : F x = x := by
  apply membership_class_induction hT (fun a => F a = a) _ hx
  intro a ha ih
  apply ext
  intro z
  constructor
  · intro hz
    have hzU := hU (F a) (hF.map a ha) z hz
    obtain ⟨y, hy, he⟩ := hF.surjective z hzU
    have hya : y ∈ˢ a := (hF.relation y hy a ha).mpr (he.symm ▸ hz)
    have hyz : y = z := (ih y hya).symm.trans he
    exact hyz ▸ hya
  · intro hz
    have hzT := hT a ha z hz
    have hFz := (hF.relation z hzT a ha).mp hz
    exact ih z hz ▸ hFz

/-- **Source:** Jech, Chapter 6, Theorem 6.7, p. 67.
**Statement:** Two transitive classes related by a membership isomorphism
are equal. **Proof:** The isomorphism is pointwise the identity and onto.
**Formalization:** This is class equality, not a set-sizedness assertion. -/
theorem transitive_class_isomorphism_classes_eq {T U : V → Prop} {F : V → V}
    (hT : IsTransitiveClass T) (hU : IsTransitiveClass U)
    (hF : IsClassIsomorphism (fun a b : V => a ∈ˢ b)
      (fun a b : V => a ∈ˢ b) T U F) : T = U := by
  funext x
  apply propext
  constructor
  · intro hx
    exact transitive_class_isomorphism_identity hT hU hF hx ▸ hF.map x hx
  · intro hx
    obtain ⟨y, hy, he⟩ := hF.surjective x hx
    have hyx : y = x := (transitive_class_isomorphism_identity hT hU hF hy).symm.trans he
    exact hyx ▸ hy

/-- **Source:** Jech, Chapter 6, Theorem 6.7 and equation (6.8), p. 67.
**Statement:** Membership-isomorphic transitive classes coincide and the
isomorphism is the identity on their domain.
**Proof:** Package the pointwise and class-equality conclusions.
**Formalization:** This is the complete source statement. -/
theorem membership_isomorphism_rigidity {T U : V → Prop} {F : V → V}
    (hT : IsTransitiveClass T) (hU : IsTransitiveClass U)
    (hF : IsClassIsomorphism (fun a b : V => a ∈ˢ b)
      (fun a b : V => a ∈ˢ b) T U F) : T = U ∧ ∀ x, T x → F x = x :=
  ⟨transitive_class_isomorphism_classes_eq hT hU hF,
    fun _ hx => transitive_class_isomorphism_identity hT hU hF hx⟩

end Jech.Chapter06
