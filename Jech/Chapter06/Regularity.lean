import Jech.Chapter06.TransitiveClosure
import Jech.Chapter02.WellFounded
import Jech.Foundations.ZFBridge

/-!
## Regularity and minimal members

The **Axiom of Regularity** says that every nonempty set $S$ has a
member $x$ sharing no member with $S$:

$$x\in S,\qquad S\cap x=\varnothing.$$

Such an $x$ is **membership-minimal** in $S$. Minimality says that no
member of $x$ belongs to $S$; it does not assert that $x$ belongs to
every other member of $S$. Membership need not compare two arbitrary
sets at all.

Regularity rules out $x\in x$, finite membership cycles, and an
infinite descending sequence $x_{n+1}\in x_n$. For the last assertion,
the range of the proposed sequence is a nonempty set. A minimal member
of that range would have its next term as a member in the same range,
a contradiction. This direction needs no choice principle: the alleged
sequence is already supplied as a function graph.

These are substantive uses of the existing Regularity axiom. The
dependency audit records them separately from the inherited empty-set
and Infinity bootstrap. No stronger universe-chain property is invoked.
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, Axiom of Regularity, p. 63.
**Statement:** A nonempty set has a member disjoint from it.
**Proof:** The existing axiom supplies a member with no common element;
extensionality identifies the intersection with the empty set.
**Formalization:** This is the source's exact intersection formulation.
**Axiom note:** Regularity is explicitly used beyond the bootstrap boundary. -/
theorem regularity_minimal (S : V) (hne : S ≠ empty) :
    ∃ x, x ∈ˢ S ∧ inter S x = empty := by
  have hex : ∃ x, x ∈ˢ S := by
    apply Classical.byContradiction
    intro h
    exact hne (eq_empty (fun x hx => h ⟨x, hx⟩))
  obtain ⟨x, hx, hmin⟩ := Jech.Foundations.regularity_jech S hex
  refine ⟨x, hx, eq_empty ?_⟩
  intro y hy
  obtain ⟨hyS, hyx⟩ := mem_inter.mp hy
  exact hmin y hyx hyS

/-- **Source:** Jech, Chapter 6, opening well-foundedness statement,
p. 63. **Statement:** Membership is well-founded on every actual set.
**Proof:** Apply Regularity to each nonempty subset of the carrier.
**Formalization:** This matches the Chapter 2 internal-subset definition. -/
theorem membership_wellFoundedOn (A : V) :
    IsWellFoundedOn (fun x y : V => x ∈ˢ y) A := by
  intro X _ hne
  obtain ⟨a, ha, hmin⟩ := Jech.Foundations.regularity_jech X hne
  exact ⟨a, ha, fun x hx hxa => hmin x hxa hx⟩

/-- **Source:** Jech, Chapter 6, first consequence of Regularity, p. 63.
**Statement:** No internal omega sequence descends strictly by membership.
**Proof:** Its nonempty range would have a minimal member followed by a
predecessor in the same range. **Formalization:** No codomain bound is
assumed in advance; the graph's own range supplies it. -/
theorem no_infinite_membership_descent :
    ¬ ∃ f : V, IsFunctionOn f omega ∧
      ∀ n, n ∈ˢ omega → value f (vsucc n) ∈ˢ value f n := by
  rintro ⟨f, hf, hdesc⟩
  exact (membership_wellFoundedOn (ran f)).no_descending_sequence
    ⟨f, ⟨hf.1, hf.2, Subset.refl _⟩, hdesc⟩

/-- **Source:** Jech, Chapter 6, self-membership prohibition, p. 63.
**Statement:** No set is a member of itself.
**Proof:** Regularity applied to its singleton rules out that membership.
**Formalization:** Reuses the upstream proof of precisely this consequence. -/
theorem membership_irrefl (x : V) : ¬ x ∈ˢ x := not_mem_self x

/-- **Source:** Jech, Chapter 6, finite-cycle prohibition, p. 63.
**Statement:** No finite internal sequence can satisfy all edges of a
membership cycle, including its last-to-first edge.
**Proof:** A minimal range member has a predecessor: the last term if its
index is zero, and the preceding term otherwise.
**Formalization:** The length is the successor of an internal natural;
the zero-index boundary includes the one-point cycle. -/
theorem no_finite_membership_cycle {n f : V} (hn : n ∈ˢ (omega : V))
    (hf : IsFunctionOn f (vsucc n))
    (hedges : ∀ i, i ∈ˢ n → value f i ∈ˢ value f (vsucc i)) :
    ¬ value f n ∈ˢ value f empty := by
  intro hlast
  have hnD : n ∈ˢ dom f := hf.2.symm ▸ mem_vsucc.mpr (Or.inr rfl)
  obtain ⟨a, ha, hmin⟩ := Jech.Foundations.regularity_jech (ran f)
    ⟨value f n, value_mem_ran hf.1 hnD⟩
  obtain ⟨i, hia⟩ := mem_ran.mp ha
  have hiD : i ∈ˢ dom f := mem_dom.mpr ⟨a, hia⟩
  have hi : i ∈ˢ vsucc n := hf.2 ▸ hiD
  have he : value f i = a := value_eq_of_pair hf.1 hia
  by_cases hiz : i = empty
  · subst i
    exact hmin (value f n) (he ▸ hlast) (value_mem_ran hf.1 hnD)
  · have hiω : i ∈ˢ (omega : V) :=
      omega_transitive (vsucc n) i (vsucc_mem_omega hn) hi
    obtain ⟨j, hjω, hij⟩ := natural_is_successor hiω hiz
    have hjn : j ∈ˢ n := by
      rcases mem_vsucc.mp hi with hin | hin
      · exact (ordinal_natural hn).transitive i j hin
          (hij.symm ▸ mem_vsucc.mpr (Or.inr rfl))
      · exact hin ▸ (hij.symm ▸ mem_vsucc.mpr (Or.inr rfl))
    have hjD : j ∈ˢ dom f := hf.2.symm ▸ mem_vsucc.mpr (Or.inl hjn)
    have hji : value f j ∈ˢ value f i := hij.symm ▸ hedges j hjn
    exact hmin (value f j) (he ▸ hji) (value_mem_ran hf.1 hjD)

/-!
## From sets to classes

**Lemma 6.2.** Every nonempty class $C$ has a membership-minimal
member. Regularity itself quantifies over sets, so this conclusion
requires a bounded reduction; we cannot apply the axiom directly to a
proper class.

<details class="proof" markdown="1">
<summary>Proof by a bounded transitive closure</summary>

Take one $s\in C$ and form the transitive set
$T=\operatorname{TC}(\{s\})$. It contains $s$. Separation makes
$X=\{x\in T:x\in C\}$ a nonempty set. Choose a membership-minimal
$a\in X$ by Regularity. If $y\in a$ also belonged to $C$, transitivity
of $T$ would put $y$ in $T$ and hence in $X$, contradicting minimality.
Thus $a$ is minimal in the entire class.

Using the singleton closure combines the two cases in the book's proof:
the source first asks whether the chosen $s$ already is minimal, and
otherwise uses $\operatorname{TC}(s)$. Both arguments construct only
bounded sets before applying Regularity.

</details>
-/

/-- **Source:** Jech, Chapter 6, Lemma 6.2, p. 64.
**Statement:** Every inhabited class predicate has a membership-minimal
witness. **Proof:** Separate the predicate inside the transitive closure
of one witness's singleton, and apply Regularity there.
**Formalization:** The class is a semantic predicate; only its bounded
trace is a set, and no set of all witnesses is postulated. -/
theorem membership_class_minimal (C : V → Prop) (hne : ∃ x, C x) :
    ∃ a, C a ∧ ∀ x, C x → ¬ x ∈ˢ a := by
  obtain ⟨s, hs⟩ := hne
  let T := transitiveClosure (sing s)
  have hT : TransitiveSet T := transitive_transitiveClosure (sing s)
  have hsT : s ∈ˢ T := subset_transitiveClosure (sing s) s (mem_sing.mpr rfl)
  obtain ⟨a, ha, hmin⟩ := Jech.Foundations.regularity_jech (sep T C)
    ⟨s, mem_sep.mpr ⟨hsT, hs⟩⟩
  obtain ⟨haT, haC⟩ := mem_sep.mp ha
  refine ⟨a, haC, ?_⟩
  intro x hxC hxa
  exact hmin x hxa (mem_sep.mpr ⟨hT a x haT hxa, hxC⟩)

/-- **Source:** Jech, Chapter 6, transitive classes in Theorem 6.4,
p. 66. **Definition:** A class is transitive if it contains every member
of each of its objects. **Rationale:** This is the same closure condition
as for a transitive set, without an assertion of set-sizedness.
**Formalization:** The class is an external predicate on the original V. -/
def IsTransitiveClass (T : V → Prop) : Prop :=
  ∀ x, T x → ∀ y, y ∈ˢ x → T y

/-- **Source:** Jech, Chapter 6, transition from transitive sets to
classes, pp. 64, 66. **Statement:** The membership class of a transitive
set is transitive. **Proof:** Unpack the identical membership condition.
**Formalization:** This supplies the bridge for bounded recursion domains. -/
theorem TransitiveSet.isTransitiveClass {T : V} (hT : TransitiveSet T) :
    IsTransitiveClass (fun x => x ∈ˢ T) :=
  fun x hx y hy => hT x y hx hy

/-!
## Membership induction

**Theorem 6.4.** Let $T$ be a transitive class. If a property holds at
an object whenever it holds at every member of that object, then it
holds throughout $T$.

This is the minimal-counterexample principle in its working form. To
prove something about $x$, assume it for all $y\in x$ and then prove
it for $x$. No ordinal rank is needed to justify this induction; ranks
will themselves be constructed using the well-founded structure.

The source also displays a separate hypothesis for the empty set. The
general predecessor step already applies there, because the empty set
has no members. We provide both the step-only theorem and the version
with the source's two displayed hypotheses.

<details class="proof" markdown="1">
<summary>Proof by a minimal counterexample</summary>

If the property failed, its counterexamples in $T$ would form a
nonempty class. Take a membership-minimal counterexample $a$. Every
member of $a$ lies in $T$ by transitivity, and none is a counterexample
by minimality. The induction step proves the property at $a$, which
contradicts its choice.

</details>
-/

/-- **Source:** Jech, Chapter 6, Theorem 6.4, p. 66.
**Statement:** A property inherited from all members holds throughout a
transitive class. **Proof:** A minimal counterexample contradicts the
induction step. **Formalization:** This stronger form omits the redundant
empty-set base while keeping transitivity explicit. -/
theorem membership_class_induction {T : V → Prop} (hT : IsTransitiveClass T)
    (P : V → Prop)
    (step : ∀ x, T x → (∀ y, y ∈ˢ x → P y) → P x)
    {x : V} (hx : T x) : P x := by
  apply Classical.byContradiction
  intro hbad
  obtain ⟨a, ⟨haT, haBad⟩, hmin⟩ :=
    membership_class_minimal (fun y => T y ∧ ¬ P y) ⟨x, hx, hbad⟩
  apply haBad
  apply step a haT
  intro y hya
  apply Classical.byContradiction
  intro hyBad
  exact hmin y ⟨hT a haT y hya, hyBad⟩ hya

/-- **Source:** Jech, Chapter 6, Theorem 6.4(i),(ii), p. 66.
**Statement:** The source's empty-set base and membership step imply the
property on a transitive class. **Proof:** Use the base at the empty set
and the proved class-induction theorem elsewhere.
**Formalization:** Both displayed source hypotheses occur explicitly. -/
theorem membership_induction_on_transitive_class {T : V → Prop}
    (hT : IsTransitiveClass T) (P : V → Prop) (hzero : P empty)
    (step : ∀ x, T x → (∀ y, y ∈ˢ x → P y) → P x)
    {x : V} (hx : T x) : P x := by
  apply membership_class_induction hT P _ hx
  intro a ha ih
  by_cases he : a = empty
  · exact he.symm ▸ hzero
  · exact step a ha ih

/-- **Source:** Jech, Chapter 6, Theorem 6.4, p. 66.
**Statement:** Membership induction applies to the entire universe of
sets. **Proof:** The universal class is transitive.
**Formalization:** This quantifies over V without constructing a universal set. -/
theorem membership_induction (P : V → Prop)
    (step : ∀ x, (∀ y, y ∈ˢ x → P y) → P x) (x : V) : P x :=
  membership_class_induction (T := fun _ => True) (fun _ _ _ _ => True.intro)
    P (fun a _ ih => step a ih) True.intro

/-- **Source:** Jech, Chapter 6, induction underlying membership recursion,
p. 66. **Statement:** Membership is well-founded in Lean's accessibility
sense. **Proof:** Apply the proved membership-induction theorem to
accessibility and use its constructor.
**Formalization:** This is a bridge derived from the actual bounded-set
minimality argument, not a replacement for that argument. -/
theorem membership_wellFounded : WellFounded (fun x y : V => x ∈ˢ y) := by
  constructor
  intro x
  apply membership_induction (fun a => Acc (fun b c : V => b ∈ˢ c) a) _ x
  intro a ih
  exact Acc.intro a (fun b hb => ih b hb)

end Jech.Chapter06
