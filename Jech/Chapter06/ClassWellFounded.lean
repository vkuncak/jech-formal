import Jech.Chapter06.Regularity

/-!
# Well-founded relations on classes

## A predecessor collection must be a set

Chapter 2 treated a relation on a set. Chapter 6 allows its carrier $P$
to be a proper class. For $x\in P$, write

$$\operatorname{ext}_E(x)=\{y\in P:yEx\}.$$

**Definition 6.8.** A relation $E$ on $P$ is **well-founded** when both
of the following conditions hold:

1. Every nonempty **set** $X\subseteq P$ has an $E$-minimal member.
2. For each $x\in P$, the predecessor collection
   $\operatorname{ext}_E(x)$ is a **set**. \(6.9\)

The second condition is often called **set-likeness**. It is automatic
for a relation on a set, by Separation, but is a real requirement for a
class relation. A recursive rule must receive all earlier values at the
predecessors of its current input as one internal function graph. Without
a set of predecessors, that graph need not be a set either.

Membership restricted to any class satisfies both requirements:
Regularity supplies minimal members of internal subsets, and the
predecessors of $x$ are the separated subset $\{y\in x:y\in P\}$.
For an arbitrary relation, the two requirements remain explicit
hypotheses; Regularity alone does not establish them.
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, Definition 6.8(ii), p. 67.
**Definition:** A class relation is set-like if every carrier point has
an actual set whose members are exactly its predecessors in the class.
**Rationale:** This permits bounded histories for class recursion.
**Formalization:** Existence is in the original set universe, not merely
the existence of a subtype or an external collection. -/
def IsSetLikeOn (E : V → V → Prop) (P : V → Prop) : Prop :=
  ∀ x, P x → ∃ A : V, ∀ y, y ∈ˢ A ↔ P y ∧ E y x

/-- **Source:** Jech, Chapter 6, Definition 6.8 and equation (6.9), p. 67.
**Definition:** A class relation is well-founded when nonempty internal
subsets have minimal members and each predecessor collection is a set.
**Rationale:** Both source conditions are necessary for class recursion.
**Formalization:** The structure keeps bounded minimality and set-likeness
as separate documented fields; generated projections add no axioms. -/
structure IsWellFoundedClassOn (E : V → V → Prop) (P : V → Prop) : Prop where
  minimal : ∀ X : V, (∀ x, x ∈ˢ X → P x) → (∃ x, x ∈ˢ X) →
    ∃ a, a ∈ˢ X ∧ ∀ y, y ∈ˢ X → ¬ E y a
  setLike : IsSetLikeOn E P

/-- **Source:** Jech, Chapter 6, predecessor extension before Definition
6.8, p. 67. **Definition:** The predecessor set is the unique set with
the required extension, or empty if no such set exists.
**Rationale:** Totalizing the operation keeps its graph available on any
bounded domain; the membership theorem supplies the intended case.
**Formalization:** Classical description selects a uniquely determined
set by Extensionality, not an arbitrary member of each predecessor set. -/
noncomputable def classPredecessors (E : V → V → Prop) (P : V → Prop)
    (x : V) : V := by
  classical
  exact if h : ∃ A : V, ∀ y, y ∈ˢ A ↔ P y ∧ E y x then
    Classical.choose h else empty

/-- **Source:** Jech, Chapter 6, predecessor extension, p. 67.
**Statement:** Under set-likeness, membership in the chosen predecessor
set is exactly carrier membership together with the relation.
**Proof:** The defining description has a witness at each carrier point.
**Formalization:** The result certifies the exact internal set. -/
theorem mem_classPredecessors {E : V → V → Prop} {P : V → Prop}
    (hE : IsSetLikeOn E P) {x y : V} (hx : P x) :
    y ∈ˢ classPredecessors E P x ↔ P y ∧ E y x := by
  classical
  unfold classPredecessors
  rw [dite_eq_left (hE x hx)]
  exact Classical.choose_spec (hE x hx) y

/-- **Source:** Jech, Chapter 6, uniqueness of a predecessor extension,
p. 67. **Statement:** Any set with the prescribed predecessor members
equals the constructed predecessor set. **Proof:** Both have exactly the
same members. **Formalization:** This records the unique-description
boundary used by semantic Replacement. -/
theorem classPredecessors_eq {E : V → V → Prop} {P : V → Prop}
    (hE : IsSetLikeOn E P) {x A : V} (hx : P x)
    (hA : ∀ y, y ∈ˢ A ↔ P y ∧ E y x) : classPredecessors E P x = A :=
  ext (fun y => (mem_classPredecessors hE hx).trans (hA y).symm)

/-- **Source:** Jech, Chapter 6, observation after Definition 6.8, p. 67.
**Statement:** Membership restricted to any class is well-founded in
the source's two-part sense. **Proof:** Regularity handles nonempty
internal subsets, and Separation inside x forms its class predecessors.
**Formalization:** No set containing the entire class is required. -/
theorem membership_isWellFoundedClass (P : V → Prop) :
    IsWellFoundedClassOn (fun x y : V => x ∈ˢ y) P := by
  constructor
  · intro X _ hne
    obtain ⟨a, ha, hmin⟩ := Jech.Foundations.regularity_jech X hne
    exact ⟨a, ha, fun y hy hya => hmin y hya hy⟩
  · intro x _
    refine ⟨sep x P, ?_⟩
    intro y
    exact mem_sep.trans and_comm

/-- **Source:** Jech, Chapter 6, membership specialization of extensions,
pp. 67, 69. **Statement:** Membership predecessors in a class are its
bounded trace on the current set. **Proof:** Both membership conditions
are y in x and y in the class. **Formalization:** This is the actual
separated set used in equation (6.13). -/
theorem membership_classPredecessors (P : V → Prop) {x : V} (hx : P x) :
    classPredecessors (fun a b : V => a ∈ˢ b) P x = sep x P := by
  apply classPredecessors_eq (membership_isWellFoundedClass P).setLike hx
  intro y
  exact mem_sep.trans and_comm

/-- **Source:** Jech, Chapter 6, set-carrier boundary of Definition 6.8,
p. 67. **Statement:** A Chapter 2 well-founded relation on an internal
set is well-founded as a class relation on its membership predicate.
**Proof:** Its minimality hypothesis is unchanged; Separation constructs
each predecessor set. **Formalization:** Set-likeness is proved rather
than silently discarded. -/
theorem IsWellFoundedOn.toClass {E : V → V → Prop} {A : V}
    (h : IsWellFoundedOn E A) :
    IsWellFoundedClassOn E (fun x => x ∈ˢ A) := by
  constructor
  · exact h
  · intro x _
    exact ⟨initialSegment E A x, fun _ => mem_initialSegment⟩

/-- **Source:** Jech, Chapter 6, relation with Chapter 2, p. 67.
**Statement:** On an internal set, the class and set definitions of
well-foundedness agree. **Proof:** Read bounded minimality in one direction
and prove set-likeness by Separation in the other.
**Formalization:** This prevents a change of meaning between chapters. -/
theorem isWellFoundedClassOn_set_iff {E : V → V → Prop} {A : V} :
    IsWellFoundedClassOn E (fun x => x ∈ˢ A) ↔ IsWellFoundedOn E A :=
  ⟨fun h => h.minimal, fun h => IsWellFoundedOn.toClass h⟩

/-- **Source:** Jech, Chapter 6, restriction of well-founded class
relations, p. 67. **Statement:** Restricting the carrier to a subclass
preserves both well-foundedness conditions.
**Proof:** Apply the original minimality property and separate the new
predicate inside each original predecessor set.
**Formalization:** The subclass need not itself be a set. -/
theorem IsWellFoundedClassOn.mono {E : V → V → Prop} {P Q : V → Prop}
    (h : IsWellFoundedClassOn E P) (hQP : ∀ x, Q x → P x) :
    IsWellFoundedClassOn E Q := by
  constructor
  · intro X hX hne
    exact h.minimal X (fun x hx => hQP x (hX x hx)) hne
  · intro x hx
    refine ⟨sep (classPredecessors E P x) Q, ?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨hyPred, hyQ⟩ := mem_sep.mp hy
      exact ⟨hyQ, ((mem_classPredecessors h.setLike (hQP x hx)).mp hyPred).2⟩
    · rintro ⟨hyQ, hyE⟩
      exact mem_sep.mpr
        ⟨(mem_classPredecessors h.setLike (hQP x hx)).mpr ⟨hQP y hyQ, hyE⟩, hyQ⟩

/-!
## Closing one predecessor set downward

**Lemma 6.9.** Every nonempty subclass of a well-founded class relation
has an $E$-minimal member. Again, the definition only grants minimality
for internal sets, so a bounded closure is needed.

For $s\in P$, define the layers

$$S_0=\operatorname{ext}_E(s),\qquad
S_{n+1}=\bigcup\{\operatorname{ext}_E(z):z\in S_n\},
\qquad T=\bigcup_{n\in\omega}S_n.$$

Every layer is a set: Replacement collects the uniquely determined
predecessor sets, Union forms the next layer, and omega recursion
collects the layers into one sequence. Every layer lies in $P$.
Moreover, if $y\in T$ and $zEy$ with $z\in P$, then $z\in T$:
it appears one layer after $y$.

<details class="proof" markdown="1">
<summary>Proof of class minimality</summary>

Choose $s$ in the nonempty subclass $C$. If no predecessor of $s$
belongs to $C$, it is already minimal. Otherwise $C$ meets the initial
layer, so $X=T\cap C$ is a nonempty set. Apply bounded minimality to
$X$. Any predecessor in $C$ of the resulting minimal member would lie
in $T$ by downward closure, and hence in $X$, a contradiction.

</details>
-/

/-- **Source:** Jech, Chapter 6, proof of Lemma 6.9, p. 67.
**Definition:** The predecessor closure is the union of all finite
layers of predecessor sets, starting with the predecessors of x.
**Rationale:** It bounds all finite predecessor descents from x.
**Formalization:** The layers and their omega sequence are actual internal
sets, using unique predecessor-set descriptions and Replacement. -/
noncomputable def predecessorClosure (E : V → V → Prop) (P : V → Prop)
    (x : V) : V :=
  sequenceSup (omegaIteration (fun A => sUnion (image (classPredecessors E P) A))
    (classPredecessors E P x))

/-- **Source:** Jech, Chapter 6, proof of Lemma 6.9, p. 67.
**Statement:** A member of the predecessor closure lies in some finite
layer. **Proof:** Apply the union-of-range membership formula.
**Formalization:** Each layer index belongs to internal omega. -/
theorem mem_predecessorClosure {E : V → V → Prop} {P : V → Prop} {x y : V} :
    y ∈ˢ predecessorClosure E P x ↔ ∃ n, n ∈ˢ (omega : V) ∧
      y ∈ˢ value (omegaIteration
        (fun A => sUnion (image (classPredecessors E P) A))
        (classPredecessors E P x)) n := by
  have hs := omegaIteration_sequence
    (fun A => sUnion (image (classPredecessors E P) A)) (classPredecessors E P x)
  unfold predecessorClosure
  rw [mem_sequenceSup hs.2.1, hs.2.2]

/-- **Source:** Jech, Chapter 6, initial layer in Lemma 6.9, p. 67.
**Statement:** The predecessor set is contained in its predecessor
closure. **Proof:** It is the zero layer.
**Formalization:** No transitivity of the relation is required. -/
theorem classPredecessors_subset_closure (E : V → V → Prop) (P : V → Prop)
    (x : V) : classPredecessors E P x ⊆ˢ predecessorClosure E P x := by
  intro y hy
  apply mem_predecessorClosure.mpr
  refine ⟨empty, empty_mem_omega, ?_⟩
  rw [omegaIteration_zero]
  exact hy

/-- **Source:** Jech, Chapter 6, bounded closure in Lemma 6.9, p. 67.
**Statement:** Every member of the predecessor closure belongs to the
original carrier class. **Proof:** Natural induction proves this for
each layer, using the exact predecessor membership law.
**Formalization:** Only set-likeness is needed for this containment. -/
theorem predecessorClosure_subset_class {E : V → V → Prop} {P : V → Prop}
    (hE : IsSetLikeOn E P) {x : V} (hx : P x) :
    ∀ y, y ∈ˢ predecessorClosure E P x → P y := by
  let H : V → V := fun A => sUnion (image (classPredecessors E P) A)
  have hlayers : ∀ n, n ∈ˢ (omega : V) →
      ∀ y, y ∈ˢ value (omegaIteration H (classPredecessors E P x)) n → P y := by
    intro n hn
    apply natural_induction (fun n => ∀ y,
      y ∈ˢ value (omegaIteration H (classPredecessors E P x)) n → P y) _ _ hn
    · intro y hy
      rw [omegaIteration_zero] at hy
      exact ((mem_classPredecessors hE hx).mp hy).1
    · intro m hm ih y hy
      rw [omegaIteration_succ H _ hm] at hy
      obtain ⟨A, hA, hyA⟩ := mem_sUnion.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hA
      exact ((mem_classPredecessors hE (ih z hz)).mp hyA).1
  intro y hy
  obtain ⟨n, hn, hyn⟩ := mem_predecessorClosure.mp hy
  exact hlayers n hn y hyn

/-- **Source:** Jech, Chapter 6, closure property in Lemma 6.9, p. 67.
**Statement:** A carrier predecessor of a closure member also belongs
to the closure. **Proof:** It occurs in the next layer.
**Formalization:** This replaces transitivity of a membership closure
for a relation that need not itself be transitive. -/
theorem predecessorClosure_closed {E : V → V → Prop} {P : V → Prop}
    (hE : IsSetLikeOn E P) {x y z : V} (hx : P x)
    (hy : y ∈ˢ predecessorClosure E P x) (hz : P z) (hzy : E z y) :
    z ∈ˢ predecessorClosure E P x := by
  have hyP := predecessorClosure_subset_class hE hx y hy
  obtain ⟨n, hn, hyn⟩ := mem_predecessorClosure.mp hy
  apply mem_predecessorClosure.mpr
  refine ⟨vsucc n, vsucc_mem_omega hn, ?_⟩
  rw [omegaIteration_succ _ _ hn]
  exact mem_sUnion.mpr ⟨classPredecessors E P y,
    mem_image.mpr ⟨y, hyn, rfl⟩, (mem_classPredecessors hE hyP).mpr ⟨hz, hzy⟩⟩

/-- **Source:** Jech, Chapter 6, Lemma 6.9, p. 67.
**Statement:** Every inhabited subclass of a well-founded class
relation has a minimal member. **Proof:** If an initial witness is not
minimal, intersect its predecessor closure with the subclass and use
bounded minimality there. **Formalization:** The proof constructs its
bounded domain explicitly and uses both conditions of Definition 6.8. -/
theorem IsWellFoundedClassOn.class_minimal {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (C : V → Prop)
    (hCP : ∀ x, C x → P x) (hne : ∃ x, C x) :
    ∃ a, C a ∧ ∀ y, C y → ¬ E y a := by
  classical
  obtain ⟨s, hs⟩ := hne
  by_cases hmin : ∀ y, C y → ¬ E y s
  · exact ⟨s, hs, hmin⟩
  · have hex : ∃ y, C y ∧ E y s := by
      apply Classical.byContradiction
      intro hnone
      exact hmin (fun y hy hys => hnone ⟨y, hy, hys⟩)
    obtain ⟨y, hy, hys⟩ := hex
    let T := predecessorClosure E P s
    have hyT : y ∈ˢ T := classPredecessors_subset_closure E P s y
      ((mem_classPredecessors h.setLike (hCP s hs)).mpr ⟨hCP y hy, hys⟩)
    obtain ⟨a, ha, haMin⟩ := h.minimal (sep T C)
      (fun z hz => hCP z (mem_sep.mp hz).2) ⟨y, mem_sep.mpr ⟨hyT, hy⟩⟩
    obtain ⟨haT, haC⟩ := mem_sep.mp ha
    refine ⟨a, haC, ?_⟩
    intro z hz hza
    exact haMin z (mem_sep.mpr
      ⟨predecessorClosure_closed h.setLike (hCP s hs) haT (hCP z hz) hza, hz⟩) hza

/-!
## Induction on a class relation

**Theorem 6.10.** Suppose $E$ is well-founded on $P$. A property that
holds at a point whenever it holds at all its predecessors holds
throughout $P$. As in membership induction, the source's separate base
case for minimal points is already included in this general step.

The proof uses a minimal counterexample from Lemma 6.9. This is where
the new class-minimality theorem earns its role: the counterexamples
need not form a set, while the proof of that theorem showed exactly
how a suitable set of counterexamples can be bounded.
-/

/-- **Source:** Jech, Chapter 6, Theorem 6.10, p. 68.
**Statement:** A property inherited from all carrier predecessors holds
throughout a well-founded class relation. **Proof:** Apply class minimality
to the counterexamples and contradict the induction step.
**Formalization:** This is the stronger step-only form of the source theorem. -/
theorem IsWellFoundedClassOn.induction {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) (C : V → Prop)
    (step : ∀ x, P x → (∀ y, P y → E y x → C y) → C x)
    {x : V} (hx : P x) : C x := by
  apply Classical.byContradiction
  intro hbad
  obtain ⟨a, ⟨haP, haBad⟩, hmin⟩ :=
    h.class_minimal (fun y => P y ∧ ¬ C y) (fun _ hy => hy.1) ⟨x, hx, hbad⟩
  apply haBad
  apply step a haP
  intro y hyP hya
  apply Classical.byContradiction
  intro hyBad
  exact hmin y ⟨hyP, hyBad⟩ hya

/-- **Source:** Jech, Chapter 6, Theorem 6.10(i),(ii), p. 68.
**Statement:** The displayed minimal-element base and predecessor step
imply the property on the class carrier. **Proof:** Apply the base at
minimal points and the proved induction step elsewhere.
**Formalization:** Both source hypotheses are retained explicitly. -/
theorem IsWellFoundedClassOn.induction_with_minimal_base
    {E : V → V → Prop} {P : V → Prop} (h : IsWellFoundedClassOn E P)
    (C : V → Prop)
    (hbase : ∀ x, P x → (∀ y, P y → ¬ E y x) → C x)
    (step : ∀ x, P x → (∀ y, P y → E y x → C y) → C x)
    {x : V} (hx : P x) : C x := by
  apply h.induction C _ hx
  intro a ha ih
  by_cases hmin : ∀ y, P y → ¬ E y a
  · exact hbase a ha hmin
  · exact step a ha ih

/-- **Source:** Jech, Chapter 6, recursion bridge after Theorem 6.10,
p. 68. **Statement:** The relation on the subtype of class members is
well-founded in Lean's accessibility sense.
**Proof:** The proved class-induction theorem constructs accessibility.
**Formalization:** The subtype is proof machinery; predecessor sets and
the original internal-subset argument remain explicit. -/
theorem IsWellFoundedClassOn.wellFounded {E : V → V → Prop} {P : V → Prop}
    (h : IsWellFoundedClassOn E P) :
    WellFounded (fun a b : {x : V // P x} => E a.val b.val) := by
  constructor
  intro x
  have ha : ∀ hx : P x.val,
      Acc (fun a b : {y : V // P y} => E a.val b.val) ⟨x.val, hx⟩ := by
    apply h.induction (fun y => ∀ hy : P y,
      Acc (fun a b : {z : V // P z} => E a.val b.val) ⟨y, hy⟩)
    · intro y hy ih hy'
      constructor
      intro z hzy
      exact ih z.val z.property hzy z.property
    · exact x.property
  exact ha x.property

end Jech.Chapter06
