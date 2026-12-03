import Jech.Chapter06.ClassIsomorphisms

/-!
# The transitive collapse

## Replacing a point by the images of its predecessors

**Example 6.13.** On a well-founded class relation $(P,E)$, define
recursively

$$\pi(x)=\{\pi(y):y\in P\text{ and }yEx\}.\tag{6.12}$$

The predecessor collection is a set, and Replacement makes its image
a set. Equivalently, the recursion rule returns the range of the
earlier-value graph. The image class $M=\pi[P]$ is transitive: every
member of an output is itself the output at a predecessor. The relation
is always preserved forward, $xEy\Rightarrow\pi(x)\in\pi(y)$.

Different source points may nevertheless receive the same output. Two
distinct minimal points, for example, both have empty predecessor
sets and both collapse to the empty set. The additional condition
needed to rule this out is extensionality.

**Definition 6.14.** A relation is **extensional** on its carrier when
distinct carrier points have different predecessor extensions. Thus

$$x\ne y\quad\Longrightarrow\quad
\operatorname{ext}_E(x)\ne\operatorname{ext}_E(y).\tag{6.11}$$

For membership restricted to a class $P$, this says that distinct
$x,y\in P$ have different traces $x\cap P$ and $y\cap P$. It is
a property of the restricted class, not an automatic consequence of
Extensionality for unrestricted sets.
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, Definition 6.14 and equation (6.11),
p. 68. **Definition:** A class relation is extensional when equal
predecessor extensions force equal carrier points.
**Rationale:** This is the contrapositive of the source's distinct-extension
form. **Formalization:** Well-foundedness and set-likeness remain separate
hypotheses of the collapse theorem. -/
def IsExtensionalClassRelation (E : V → V → Prop) (P : V → Prop) : Prop :=
  ∀ x, P x → ∀ y, P y → classPredecessors E P x = classPredecessors E P y → x = y

/-- **Source:** Jech, Chapter 6, equation (6.11), p. 68.
**Statement:** Extensionality is equivalent to distinct predecessor sets
at distinct carrier points. **Proof:** Take contrapositives in classical
logic. **Formalization:** The inequality signs lost in some text extractions
are restored explicitly. -/
theorem extensionalClassRelation_iff {E : V → V → Prop} {P : V → Prop} :
    IsExtensionalClassRelation E P ↔
      ∀ x, P x → ∀ y, P y → x ≠ y →
        classPredecessors E P x ≠ classPredecessors E P y := by
  constructor
  · intro h x hx y hy hne he
    exact hne (h x hx y hy he)
  · intro h x hx y hy he
    apply Classical.byContradiction
    intro hne
    exact h x hx y hy hne he

/-- **Source:** Jech, Chapter 6, extensional classes after Definition
6.14, p. 68. **Definition:** A class is extensional when equal bounded
membership traces force equality of its objects.
**Rationale:** This is extensionality of membership as seen inside P.
**Formalization:** Each trace is the actual separated set `sep x P`. -/
def IsExtensionalClass (P : V → Prop) : Prop :=
  ∀ x, P x → ∀ y, P y → sep x P = sep y P → x = y

/-- **Source:** Jech, Chapter 6, membership specialization of Definition
6.14, p. 68. **Statement:** Extensionality of a class is extensionality
of its membership relation.
**Proof:** Its predecessor sets are exactly the separated traces.
**Formalization:** This identifies the two source definitions without
assuming that the class itself is a set. -/
theorem extensionalClass_iff_membership (P : V → Prop) :
    IsExtensionalClass P ↔
      IsExtensionalClassRelation (fun x y : V => x ∈ˢ y) P := by
  constructor
  · intro h x hx y hy he
    apply h x hx y hy
    rw [← membership_classPredecessors P hx, ← membership_classPredecessors P hy]
    exact he
  · intro h x hx y hy he
    apply h x hx y hy
    rw [membership_classPredecessors P hx, membership_classPredecessors P hy]
    exact he

/-- **Source:** Jech, Chapter 6, Example 6.13 and equation (6.12),
pp. 68–69. **Definition:** The collapse is class recursion with the rule
that takes the range of the predecessor history graph.
**Rationale:** Its value is the set of already collapsed predecessors.
**Formalization:** Ranges, predecessor sets, and each output are actual V-sets. -/
noncomputable def classCollapse (E : V → V → Prop) (P : V → Prop)
    (h : IsWellFoundedClassOn E P) (x : V) : V :=
  classRecursion E P h (fun _ s => ran s) x

/-- **Source:** Jech, Chapter 6, equation (6.12), p. 69.
**Statement:** The collapse value is the Replacement image of the
predecessor set under the collapse assignment.
**Proof:** The recursive rule returns the range of its graph, which is
the assignment's image on the graph domain.
**Formalization:** This is the exact internal-set equation. -/
theorem classCollapse_equation {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x : V} (hx : P x) :
    classCollapse E P h x = image (classCollapse E P h) (classPredecessors E P x) := by
  unfold classCollapse
  rw [classRecursion_equation h _ hx, ran_graph_eq_image]

/-- **Source:** Jech, Chapter 6, collapse membership in Example 6.13,
p. 68. **Statement:** A member of a collapsed point is exactly the
collapse value of one of its carrier predecessors.
**Proof:** Unpack the Replacement image and predecessor membership law.
**Formalization:** Both carrier membership and the original relation are retained. -/
theorem mem_classCollapse {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x z : V} (hx : P x) :
    z ∈ˢ classCollapse E P h x ↔
      ∃ y, P y ∧ E y x ∧ classCollapse E P h y = z := by
  rw [classCollapse_equation h hx]
  constructor
  · intro hz
    obtain ⟨y, hy, he⟩ := mem_image.mp hz
    obtain ⟨hyP, hyE⟩ := (mem_classPredecessors h.setLike hx).mp hy
    exact ⟨y, hyP, hyE, he.symm⟩
  · rintro ⟨y, hyP, hyE, he⟩
    exact mem_image.mpr ⟨y, (mem_classPredecessors h.setLike hx).mpr ⟨hyP, hyE⟩, he.symm⟩

/-- **Source:** Jech, Chapter 6, Example 6.13, p. 68.
**Statement:** The collapse image class is transitive.
**Proof:** Every member of an output is an earlier output.
**Formalization:** The image is a class predicate, without a set-sizedness claim. -/
theorem classCollapse_image_transitive {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) :
    IsTransitiveClass (ClassImage (classCollapse E P h) P) := by
  rintro z ⟨x, hx, rfl⟩ y hy
  obtain ⟨a, ha, _, he⟩ := (mem_classCollapse h hx).mp hy
  exact ⟨a, ha, he⟩

/-- **Source:** Jech, Chapter 6, Example 6.13, p. 68.
**Statement:** Collapse preserves the original relation as membership.
**Proof:** The source point itself witnesses membership in the target's
predecessor image. **Formalization:** This implication does not require
extensionality or injectivity. -/
theorem classCollapse_preserves {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) {x y : V} (hx : P x) (hy : P y) (hxy : E x y) :
    classCollapse E P h x ∈ˢ classCollapse E P h y :=
  (mem_classCollapse h hy).mpr ⟨x, hx, hxy, rfl⟩

/-!
## Mostowski's collapsing theorem

**Theorem 6.15(i).** A well-founded extensional class relation is
isomorphic to a unique transitive class, by a unique isomorphism.

<details class="proof" markdown="1">
<summary>Proof of injectivity and relation reflection</summary>

Suppose two points collapse to the same set $z$. Use membership
induction on $z$ to show that they must be equal. Every predecessor
$u$ of the first point has collapsed value in $z$. Since $z$ is also
the collapse of the second point, that value is the collapse of some
predecessor $v$ of the second. The induction hypothesis at this member
of $z$ gives $u=v$. Reversing the argument identifies the two predecessor
sets. Extensionality identifies the original points.

This is the same descending-collision argument as the source's
least-rank proof, expressed directly by membership induction on the
common image. It needs no new rank construction. Now if
$\pi(x)\in\pi(y)$, the collapse equation gives $zEy$ with
$\pi(z)=\pi(x)$. Injectivity gives $z=x$, proving

$$xEy\quad\Longleftrightarrow\quad\pi(x)\in\pi(y).\tag{6.14}$$

</details>

<details class="proof" markdown="1">
<summary>Proof of uniqueness</summary>

Any isomorphism from $(P,E)$ onto a transitive class must satisfy the
same collapse equation. Indeed, every member of the image of $x$ lies
in the transitive target, so it has a source preimage; reflection of
membership identifies that preimage as a predecessor of $x$.
Conversely every predecessor image belongs to the image of $x$.
Class-recursion uniqueness therefore identifies the assignments, and
their common image identifies the target classes. This proves the same
uniqueness conclusion obtained in the book from Theorem 6.7.

</details>
-/

/-- **Source:** Jech, Chapter 6, injectivity in Theorem 6.15(i), p. 69.
**Statement:** The collapse of a well-founded extensional class relation
is injective on its carrier.
**Proof:** Membership induction on a common image identifies colliding
predecessors and then invokes extensionality of the source relation.
**Formalization:** The argument is genuine class collapse, not a type-level
embedding theorem with an assumed set-theoretic conclusion. -/
theorem classCollapse_injective {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (hext : IsExtensionalClassRelation E P)
    {x y : V} (hx : P x) (hy : P y)
    (he : classCollapse E P h x = classCollapse E P h y) : x = y := by
  have unique : ∀ z : V, ∀ a, P a → ∀ b, P b →
      classCollapse E P h a = z → classCollapse E P h b = z → a = b := by
    apply membership_induction
    intro z ih a ha b hb haz hbz
    apply hext a ha b hb
    apply ext
    intro u
    constructor
    · intro hu
      obtain ⟨huP, hua⟩ := (mem_classPredecessors h.setLike ha).mp hu
      have huz : classCollapse E P h u ∈ˢ z :=
        haz ▸ classCollapse_preserves h huP ha hua
      have hub : classCollapse E P h u ∈ˢ classCollapse E P h b := hbz.symm ▸ huz
      obtain ⟨v, hvP, hvb, hvu⟩ := (mem_classCollapse h hb).mp hub
      have huv : u = v := ih _ huz u huP v hvP rfl hvu
      exact (mem_classPredecessors h.setLike hb).mpr ⟨huP, huv.symm ▸ hvb⟩
    · intro hu
      obtain ⟨huP, hub⟩ := (mem_classPredecessors h.setLike hb).mp hu
      have huz : classCollapse E P h u ∈ˢ z :=
        hbz ▸ classCollapse_preserves h huP hb hub
      have hua : classCollapse E P h u ∈ˢ classCollapse E P h a := haz.symm ▸ huz
      obtain ⟨v, hvP, hva, hvu⟩ := (mem_classCollapse h ha).mp hua
      have huv : u = v := ih _ huz u huP v hvP rfl hvu
      exact (mem_classPredecessors h.setLike ha).mpr ⟨huP, huv.symm ▸ hva⟩
  exact unique (classCollapse E P h y) x hx y hy he rfl

/-- **Source:** Jech, Chapter 6, equation (6.14), p. 69.
**Statement:** For an extensional well-founded relation, collapse both
preserves and reflects the relation as membership.
**Proof:** Forward preservation is already proved; injectivity identifies
the predecessor witness in the reverse direction.
**Formalization:** The carrier hypotheses are explicit on both points. -/
theorem classCollapse_relation_iff {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (hext : IsExtensionalClassRelation E P)
    {x y : V} (hx : P x) (hy : P y) :
    E x y ↔ classCollapse E P h x ∈ˢ classCollapse E P h y := by
  constructor
  · exact classCollapse_preserves h hx hy
  · intro hm
    obtain ⟨z, hz, hzy, he⟩ := (mem_classCollapse h hy).mp hm
    exact classCollapse_injective h hext hz hx he ▸ hzy

/-- **Source:** Jech, Chapter 6, isomorphism in Theorem 6.15(i), p. 69.
**Statement:** The collapse is an isomorphism onto its transitive image
class. **Proof:** Mapping and surjectivity follow from the image predicate;
injectivity and the relation equivalence were proved above.
**Formalization:** All class-bijection fields are verified. -/
theorem classCollapse_isomorphism {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (hext : IsExtensionalClassRelation E P) :
    IsClassIsomorphism E (fun a b : V => a ∈ˢ b) P
      (ClassImage (classCollapse E P h) P) (classCollapse E P h) := by
  constructor
  · intro x hx
    exact ⟨x, hx, rfl⟩
  · intro x hx y hy he
    exact classCollapse_injective h hext hx hy he
  · intro y hy
    exact hy
  · intro x hx y hy
    exact classCollapse_relation_iff h hext hx hy

/-- **Source:** Jech, Chapter 6, uniqueness in Theorem 6.15(i), p. 69.
**Statement:** Any isomorphism onto a transitive class equals the
collapse on the source carrier.
**Proof:** Target transitivity and surjectivity force the collapse
equation, and class-recursion uniqueness identifies the values.
**Formalization:** No inverse assignment or simultaneous choice of
preimages is needed; each membership argument uses one witness. -/
theorem classCollapse_unique {E : V → V → Prop} {P M : V → Prop}
    (h : IsWellFoundedClassOn E P) {F : V → V} (hM : IsTransitiveClass M)
    (hF : IsClassIsomorphism E (fun a b : V => a ∈ˢ b) P M F)
    {x : V} (hx : P x) : F x = classCollapse E P h x := by
  apply class_recursion_unique h (F := F)
    (H := classRecursion E P h (fun _ s => ran s)) _ (classRecursion_solution h _) hx
  intro a ha
  change F a = ran (graph (classPredecessors E P a) F)
  rw [ran_graph_eq_image]
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, he⟩ := hF.surjective z (hM (F a) (hF.map a ha) z hz)
    have hya : E y a := (hF.relation y hy a ha).mpr (he.symm ▸ hz)
    exact mem_image.mpr
      ⟨y, (mem_classPredecessors h.setLike ha).mpr ⟨hy, hya⟩, he.symm⟩
  · intro hz
    obtain ⟨y, hy, he⟩ := mem_image.mp hz
    obtain ⟨hyP, hya⟩ := (mem_classPredecessors h.setLike ha).mp hy
    exact he.symm ▸ (hF.relation y hyP a ha).mp hya

/-- **Source:** Jech, Chapter 6, uniqueness of the target in Theorem
6.15(i), p. 69. **Statement:** Any transitive target of an isomorphism
is exactly the collapse image class.
**Proof:** The isomorphism is pointwise the collapse and has that target
as its image. **Formalization:** This is equality of class predicates. -/
theorem classCollapse_target_unique {E : V → V → Prop} {P M : V → Prop}
    (h : IsWellFoundedClassOn E P) {F : V → V} (hM : IsTransitiveClass M)
    (hF : IsClassIsomorphism E (fun a b : V => a ∈ˢ b) P M F) :
    M = ClassImage (classCollapse E P h) P := by
  funext y
  apply propext
  constructor
  · intro hy
    obtain ⟨x, hx, he⟩ := hF.surjective y hy
    exact ⟨x, hx, (classCollapse_unique h hM hF hx).symm.trans he⟩
  · rintro ⟨x, hx, he⟩
    have hxy : F x = y := (classCollapse_unique h hM hF hx).trans he
    exact hxy ▸ hF.map x hx

/-- **Source:** Jech, Chapter 6, Theorem 6.15(i), p. 69.
**Statement:** Every well-founded extensional class relation has a
transitive target and isomorphism, unique as a class and pointwise on
the source. **Proof:** Use the collapse image, its transitivity, the
isomorphism theorem, and both uniqueness conclusions.
**Formalization:** The full existence and uniqueness assertion is explicit. -/
theorem mostowski_collapse {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (hext : IsExtensionalClassRelation E P) :
    ∃ M : V → Prop, IsTransitiveClass M ∧ ∃ F : V → V,
      IsClassIsomorphism E (fun a b : V => a ∈ˢ b) P M F ∧
      ∀ N : V → Prop, ∀ G : V → V, IsTransitiveClass N →
        IsClassIsomorphism E (fun a b : V => a ∈ˢ b) P N G →
        N = M ∧ ∀ x, P x → G x = F x :=
  ⟨ClassImage (classCollapse E P h) P, classCollapse_image_transitive h,
    classCollapse E P h, classCollapse_isomorphism h hext,
    fun _ _ hN hG => ⟨classCollapse_target_unique h hN hG,
      fun _ hx => classCollapse_unique h hN hG hx⟩⟩

/-!
## Collapsing membership and fixing transitive parts

**Theorem 6.15(ii).** Every extensional class $P$, with membership
as its relation, has a unique transitive collapse. Its recursive formula
is

$$\pi(x)=\{\pi(y):y\in x\cap P\}.\tag{6.13}$$

**Theorem 6.15(iii).** If a transitive class $T$ is contained in $P$,
the collapse fixes every member of $T$. On such an $x$, the trace
$x\cap P$ is all of $x$. Assuming its members already are fixed, the
collapse formula then gives $\pi(x)=\{y:y\in x\}=x$.

Thus the collapse does not rename a part of the structure already
represented by genuine transitive membership; it only supplies that
representation where it was missing.
-/

/-- **Source:** Jech, Chapter 6, Theorem 6.15(ii), p. 69.
**Definition:** The membership collapse is the general collapse for the
membership relation restricted to the given class.
**Rationale:** Regularity proves the needed class well-foundedness.
**Formalization:** Extensionality is required only for its isomorphism theorem. -/
noncomputable def membershipCollapse (P : V → Prop) (x : V) : V :=
  classCollapse (fun a b : V => a ∈ˢ b) P (membership_isWellFoundedClass P) x

/-- **Source:** Jech, Chapter 6, equation (6.13), p. 69.
**Statement:** Membership collapse takes the image of the bounded trace
of x in the source class.
**Proof:** Specialize the general collapse equation and its predecessor set.
**Formalization:** The trace is Separation inside x. -/
theorem membershipCollapse_equation {P : V → Prop} {x : V} (hx : P x) :
    membershipCollapse P x = image (membershipCollapse P) (sep x P) := by
  unfold membershipCollapse
  rw [classCollapse_equation _ hx, membership_classPredecessors P hx]

/-- **Source:** Jech, Chapter 6, Theorem 6.15(ii), p. 69.
**Statement:** Every extensional class has a unique transitive
membership-isomorphic target and unique isomorphism.
**Proof:** Apply Mostowski's theorem to membership, whose class
well-foundedness follows from Regularity.
**Formalization:** Every requirement of the specialized theorem is retained. -/
theorem mostowski_membership_collapse {P : V → Prop} (hext : IsExtensionalClass P) :
    ∃ M : V → Prop, IsTransitiveClass M ∧ ∃ F : V → V,
      IsClassIsomorphism (fun a b : V => a ∈ˢ b) (fun a b : V => a ∈ˢ b) P M F ∧
      ∀ N : V → Prop, ∀ G : V → V, IsTransitiveClass N →
        IsClassIsomorphism (fun a b : V => a ∈ˢ b) (fun a b : V => a ∈ˢ b) P N G →
        N = M ∧ ∀ x, P x → G x = F x :=
  mostowski_collapse (membership_isWellFoundedClass P)
    ((extensionalClass_iff_membership P).mp hext)

/-- **Source:** Jech, Chapter 6, Theorem 6.15(iii), p. 69.
**Statement:** Membership collapse fixes every point of any transitive
subclass of its original carrier.
**Proof:** Membership induction identifies every predecessor image with
the predecessor itself, so Extensionality identifies the current output.
**Formalization:** The fixation conclusion actually does not need
extensionality of the larger carrier. -/
theorem membershipCollapse_fixes_transitive {P T : V → Prop}
    (hT : IsTransitiveClass T) (hTP : ∀ x, T x → P x) {x : V} (hx : T x) :
    membershipCollapse P x = x := by
  apply membership_class_induction hT (fun a => membershipCollapse P a = a) _ hx
  intro a ha ih
  rw [membershipCollapse_equation (hTP a ha)]
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, he⟩ := mem_image.mp hz
    have hya := (mem_sep.mp hy).1
    exact (he.trans (ih y hya)).symm ▸ hya
  · intro hz
    exact mem_image.mpr
      ⟨z, mem_sep.mpr ⟨hz, hTP z (hT a ha z hz)⟩, (ih z hz).symm⟩

end Jech.Chapter06
