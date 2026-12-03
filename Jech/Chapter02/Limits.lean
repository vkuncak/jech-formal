import Jech.Chapter02.Ordinals

/-!
# Successors, limits, and induction

A successor has a last predecessor: the greatest member of $\beta^+$ is
$\beta$. A **limit ordinal** is an ordinal that is not a successor of an
ordinal. Following the book, zero counts as a limit. When a statement needs
an infinite ascending supply of predecessors, the additional condition
that the limit is nonzero will therefore be written explicitly.

**Proposition.** An ordinal $\alpha$ is a limit precisely when
$\bigcup\alpha=\alpha$. An equivalent condition is that whenever
$\beta\in\alpha$, its successor $\beta^+$ also belongs to $\alpha$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Let $u=\bigcup\alpha$. Transitivity gives $u\subseteq\alpha$, and
$u$ is an ordinal. If $u\ne\alpha$, ordinal comparison gives
$u\in\alpha$. Every $x\in\alpha$ is a subset of $u$, hence is either
$u$ or a member of $u$. It follows that $\alpha=u^+$. Thus an ordinal
unequal to its own union must be a successor. Conversely,
$\bigcup\beta^+=\beta$: the newly adjoined member $\beta$ supplies
all of $\beta$, while transitivity prevents any extra element.

Now suppose $\alpha$ is a limit and $\beta\in\alpha$. The successor
$\beta^+$ is included in $\alpha$, and equality would contradict the
limit condition. It is consequently a member of $\alpha$. In the other
direction, if a successor $\alpha=\beta^+$ had this closure property,
applying it to $\beta\in\alpha$ would give $\alpha\in\alpha$.

</details>
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, p.20, successor/limit distinction.
**Definition:** A limit ordinal is an ordinal unequal to the successor of
any ordinal. **Rationale:** It has no final predecessor; zero is included.
**Formalization:** The explicit ordinal premise on a proposed predecessor
matches the chapter's restricted use of ordinal terminology. -/
def IsLimitOrdinal (a : V) : Prop :=
  IsOrdinal a ∧ ∀ b, IsOrdinal b → a ≠ vsucc b

/-- **Source:** Jech, Chapter 2, p.20, limit discussion.
**Statement:** The union of an ordinal is a subset of that ordinal.
**Proof:** A member of a member belongs to the transitive ordinal.
**Formalization:** This is the set-theoretic union, not an external supremum. -/
theorem IsOrdinal.union_subset {a : V} (ha : IsOrdinal a) : sUnion a ⊆ˢ a := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_sUnion.mp hx
  exact ha.1 b x hb hxb

/-- **Source:** Jech, Chapter 2, p.20, successor facts.
**Statement:** Taking the union of an ordinal successor recovers its predecessor.
**Proof:** The adjoined predecessor supplies its elements, and its transitivity
absorbs the elements of its other members.
**Formalization:** Includes the zero predecessor. -/
theorem IsOrdinal.union_succ {a : V} (ha : IsOrdinal a) : sUnion (vsucc a) = a := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := mem_sUnion.mp hx
    rcases mem_vsucc.mp hb with hb | rfl
    · exact ha.1 b x hb hxb
    · exact hxb
  · intro hx
    exact mem_sUnion.mpr ⟨a, self_mem_vsucc a, hx⟩

/-- **Source:** Jech, Chapter 2, p.20, justification of the limit criterion.
**Statement:** An ordinal either equals its union or is the successor of its union.
**Proof:** If the union is smaller, it belongs to the ordinal; every other
member is included in that union and hence lies below or equals it.
**Formalization:** The alternatives are obtained from proved ordinal comparison. -/
theorem IsOrdinal.eq_union_or_succ_union {a : V} (ha : IsOrdinal a) :
    a = sUnion a ∨ a = vsucc (sUnion a) := by
  classical
  have hu : IsOrdinal (sUnion a) := ordinal_union (fun _ hx => ha.mem hx)
  by_cases he : a = sUnion a
  · exact Or.inl he
  have hua : sUnion a ∈ˢ a :=
    hu.mem_of_subset_of_ne ha ha.union_subset (Ne.symm he)
  apply Or.inr
  apply ext
  intro x
  constructor
  · intro hx
    have hxu := ((ha.mem hx).subset_iff hu).mp (subset_union_of_mem hx)
    exact mem_vsucc.mpr (hxu.elim Or.inr Or.inl)
  · exact (ha.succ_subset_iff.mpr hua) x

/-- **Source:** Jech, Chapter 2, p.20, limit ordinal characterization.
**Statement:** An ordinal is a limit exactly when it equals its union.
**Proof:** The preceding dichotomy supplies a successor when equality fails;
a successor cannot equal its union because that would identify an ordinal
with a set containing it.
**Formalization:** Zero is included without a special exception. -/
theorem IsOrdinal.limit_iff_union_eq {a : V} (ha : IsOrdinal a) :
    IsLimitOrdinal a ↔ sUnion a = a := by
  constructor
  · intro hlim
    rcases ha.eq_union_or_succ_union with he | he
    · exact he.symm
    · exact (hlim.2 (sUnion a) (ordinal_union (fun _ hx => ha.mem hx)) he).elim
  · intro he
    refine ⟨ha, ?_⟩
    intro b hb hab
    have he' : b = vsucc b := by rw [hab, hb.union_succ] at he; exact he
    have hbb := self_mem_vsucc b
    rw [← he'] at hbb
    exact hb.not_mem_self hbb

/-- **Source:** Jech, Chapter 2, p.20, zero convention.
**Statement:** Zero is a limit ordinal under the book's convention.
**Proof:** A successor contains its predecessor and hence cannot be empty.
**Formalization:** This does not assert that zero is a nonzero limit. -/
theorem limit_empty : IsLimitOrdinal (empty : V) := by
  refine ⟨ordinal_empty, ?_⟩
  intro b _ he
  exact vsucc_ne_empty b he.symm

/-!
## Exercise 2.2: recognizing a limit by successor closure

**Statement.** For an ordinal $\alpha$, prove that $\alpha$ is a limit
if and only if every $\beta<\alpha$ satisfies $\beta+1<\alpha$.

<details class="proof" markdown="1">
<summary>Solution</summary>

For a limit, $\beta+1\subseteq\alpha$ follows from $\beta<\alpha$.
The inclusion is strict because $\alpha$ is not a successor, so it gives
$\beta+1\in\alpha$. Conversely, if $\alpha=\beta+1$, closure at its
member $\beta$ would force $\alpha\in\alpha$. The argument also treats
zero correctly: its closure condition is vacuous.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.2, p.25.
**Statement:** The successor of a member of a limit ordinal remains a member.
**Proof:** Its successor is included in the limit and cannot equal it.
**Formalization:** Uses set-coded successor and membership. -/
theorem IsLimitOrdinal.succ_mem {a b : V} (ha : IsLimitOrdinal a) (hb : b ∈ˢ a) :
    vsucc b ∈ˢ a := by
  have hbO := ha.1.mem hb
  exact hbO.succ.mem_of_subset_of_ne ha.1 (ha.1.succ_subset_iff.mpr hb)
    (Ne.symm (ha.2 b hbO))

/-- **Source:** Jech, Chapter 2, Exercise 2.2, p.25.
**Statement:** An ordinal is a limit exactly when it is closed under successor
on its own members.
**Proof:** Use successor minimality in one direction; a successor carrier
would contain itself in the other.
**Formalization:** Includes zero and requires the ordinal hypothesis. -/
theorem IsOrdinal.limit_iff_succ_closed {a : V} (ha : IsOrdinal a) :
    IsLimitOrdinal a ↔ ∀ b, b ∈ˢ a → vsucc b ∈ˢ a := by
  constructor
  · exact fun h _ hb => h.succ_mem hb
  · intro h
    refine ⟨ha, ?_⟩
    intro b _ he
    have hb : b ∈ˢ a := he.symm ▸ self_mem_vsucc b
    exact ha.not_mem_self (he.symm ▸ h b hb)

/-!
## The first nonzero limit

The natural numbers already constructed in Chapter 1 are finite ordinals.
Zero is an ordinal, successor preserves ordinals, and every member of
$\omega$ is obtained by finitely many successors. Since $\omega$ is
transitive, it too is an ordinal. Its successor closure makes it a limit,
and it is nonzero because it contains zero.

**Definition 2.13.** The least nonzero limit ordinal is denoted by
$\omega$. Its members are the finite ordinals, or natural numbers.
The following identification proves that this definition agrees with the
least-inductive-set construction used earlier; a second natural-number
universe is not introduced.

## Exercise 2.3: inductive sets and the first limit

**Statement.** If $X$ is inductive, prove that the ordinals belonging to
$X$ form an inductive set. Prove that the intersection of all inductive
sets is the least nonzero limit ordinal.

<details class="proof" markdown="1">
<summary>Solution</summary>

Separation forms $\{x\in X:x\text{ is an ordinal}\}$. It contains
zero, and if it contains $x$, then inductiveness puts $x+1$ in $X$ while
the ordinal successor theorem makes $x+1$ an ordinal. Thus it is
inductive. The least inductive set $\omega$ therefore consists of
ordinals and is itself a nonzero limit.

Conversely, every nonzero limit ordinal contains zero. Its successor
closure, just proved, makes it inductive. Leastness of the Chapter 1
construction then gives $\omega\subseteq\alpha$ for every nonzero
limit ordinal $\alpha$. This proves both the identification and the
claimed leastness.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.3, pp.25–26.
**Statement:** The ordinal members of any inductive set form an inductive set.
**Proof:** Zero is an ordinal, and successor preserves both membership in
the inductive set and ordinalhood.
**Formalization:** Uses Separation in the original set universe. -/
theorem ordinal_members_inductive {X : V} (hX : Inductive X) :
    Inductive (sep X IsOrdinal) := by
  constructor
  · exact mem_sep.mpr ⟨hX.1, ordinal_empty⟩
  · intro x hx
    obtain ⟨hxX, hxO⟩ := mem_sep.mp hx
    exact mem_sep.mpr ⟨hX.2 x hxX, hxO.succ⟩

/-- **Source:** Jech, Chapter 2, Definition 2.13 and Exercise 2.3, pp.20,25–26.
**Statement:** Every natural number from Chapter 1 is an ordinal.
**Proof:** Its membership in the least inductive set puts it in the inductive
subset consisting of ordinals.
**Formalization:** Reuses omega and its leastness rather than an external
natural-number type as the textbook object. -/
theorem ordinal_natural {n : V} (hn : n ∈ˢ (omega : V)) : IsOrdinal n :=
  (mem_sep.mp (omega_subset_inductive
    (ordinal_members_inductive omega_inductive) n hn)).2

/-- **Source:** Jech, Chapter 2, Definition 2.13 and Exercise 2.3, pp.20,25–26.
**Statement:** The Chapter 1 natural-number set is an ordinal.
**Proof:** It is transitive and all its members are ordinals.
**Formalization:** Connects the two chapter definitions of natural numbers.
**Axiom note:** Inherits the explicit Infinity bootstrap already audited. -/
theorem ordinal_omega : IsOrdinal (omega : V) :=
  ordinal_of_transitive_of_members omega_transitive (fun _ hn => ordinal_natural hn)

/-- **Source:** Jech, Chapter 2, Definition 2.13 and Exercise 2.3, pp.20,25–26.
**Statement:** Omega is a limit ordinal.
**Proof:** It is an ordinal closed under successor on its members.
**Formalization:** The nonzero assertion is recorded separately. -/
theorem limit_omega : IsLimitOrdinal (omega : V) :=
  ordinal_omega.limit_iff_succ_closed.mpr (fun _ hn => vsucc_mem_omega hn)

/-- **Source:** Jech, Chapter 2, Definition 2.13, p.20.
**Statement:** Omega is not zero.
**Proof:** It contains the empty set.
**Formalization:** An inequality of the existing set-coded objects. -/
theorem omega_ne_zero : (omega : V) ≠ empty := ne_empty_of_mem empty_mem_omega

/-- **Source:** Jech, Chapter 2, equation (2.1) and Definition 2.13, p.20.
**Statement:** An ordinal contains zero exactly when it is nonzero.
**Proof:** The empty ordinal is a subset of every ordinal, so strict
inclusion is membership; the converse follows from emptiness.
**Formalization:** Nonzero means inequality with the set empty. -/
theorem IsOrdinal.zero_mem_iff {a : V} (ha : IsOrdinal a) :
    (empty : V) ∈ˢ a ↔ a ≠ empty := by
  constructor
  · exact ne_empty_of_mem
  · intro h
    exact ordinal_empty.mem_of_subset_of_ne ha (empty_subset a) (Ne.symm h)

/-- **Source:** Jech, Chapter 2, Definition 2.13 and Exercise 2.3, pp.20,25–26.
**Statement:** Omega is included in every nonzero limit ordinal.
**Proof:** Such an ordinal contains zero and is closed under successor, so
it is inductive; apply leastness of omega.
**Formalization:** Together with limit_omega and omega_ne_zero, this proves
the least-nonzero-limit characterization. -/
theorem omega_subset_nonzero_limit {a : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) : (omega : V) ⊆ˢ a := by
  apply omega_subset_inductive
  exact ⟨ha.1.zero_mem_iff.mpr hne, fun _ hx => ha.succ_mem hx⟩

/-!
## Transfinite induction

Ordinary induction moves from zero to successive natural numbers.
Transfinite induction retains that idea but also handles limit stages.
At a nonzero limit there is no immediately preceding ordinal; the
induction hypothesis instead supplies the property at every earlier one.

**Theorem 2.14.** Suppose a class of ordinals contains zero, is closed
under ordinal successor, and contains every nonzero limit ordinal whose
predecessors it contains. Then it contains every ordinal.

A convenient equivalent proof principle assumes directly that, for each
ordinal $\alpha$, the property at every $\beta\in\alpha$ implies the
property at $\alpha$. The three-case version follows by distinguishing
zero, successors, and nonzero limits.

<details class="proof" markdown="1">
<summary>Proof</summary>

If a counterexample exists, the class of counterexample ordinals has a
least member $\alpha$. Every predecessor of $\alpha$ satisfies the
property. The induction premise therefore proves the property at
$\alpha$, a contradiction. For the three-case statement, use the zero
premise when $\alpha=0$, the successor premise when $\alpha=\beta+1$,
and the limit premise otherwise.

</details>
-/

/-- **Source:** Jech, Chapter 2, Theorem 2.14, p.21, least-counterexample form.
**Statement:** A property inherited from all ordinal predecessors holds of
every ordinal.
**Proof:** A least counterexample contradicts the inheritance premise.
**Formalization:** An external predicate represents the class, with no need
for a set containing all ordinals. -/
theorem ordinal_induction (P : V → Prop)
    (step : ∀ a, IsOrdinal a → (∀ b, b ∈ˢ a → P b) → P a) :
    ∀ a, IsOrdinal a → P a := by
  classical
  intro a ha
  apply Classical.byContradiction
  intro hna
  obtain ⟨m, hm, hmin⟩ := ordinal_class_least
    (fun x => IsOrdinal x ∧ ¬ P x) (fun _ h => h.1) ⟨a, ha, hna⟩
  apply hm.2
  apply step m hm.1
  intro b hb
  apply Classical.byContradiction
  intro hnb
  rcases hmin b ⟨hm.1.mem hb, hnb⟩ with he | hmb
  · subst b
    exact hm.1.not_mem_self hb
  · exact hm.1.mem_asymm hb hmb

/-- **Source:** Jech, Chapter 2, Theorem 2.14, p.21.
**Statement:** Zero, successor, and nonzero-limit closure imply a property
for all ordinals.
**Proof:** Apply ordinal induction and split an ordinal into these three cases.
**Formalization:** Preserves the book's separate nonzero-limit hypothesis. -/
theorem transfinite_induction (P : V → Prop) (zero : P empty)
    (succ : ∀ a, IsOrdinal a → P a → P (vsucc a))
    (limit : ∀ a, IsLimitOrdinal a → a ≠ empty →
      (∀ b, b ∈ˢ a → P b) → P a) : ∀ a, IsOrdinal a → P a := by
  classical
  apply ordinal_induction P
  intro a ha ih
  by_cases he : a = empty
  · exact he.symm ▸ zero
  by_cases hs : ∃ b, IsOrdinal b ∧ a = vsucc b
  · obtain ⟨b, hb, rfl⟩ := hs
    exact succ b hb (ih b (self_mem_vsucc b))
  · apply limit a ⟨ha, ?_⟩ he ih
    intro b hb hab
    exact hs ⟨b, hb, hab⟩

/-- **Source:** Jech, Chapter 2, Theorem 2.14, p.21, class equality formulation.
**Statement:** A class consisting of ordinals and satisfying the zero,
successor, and nonzero-limit induction premises is exactly the ordinal class.
**Proof:** Transfinite induction gives containment of all ordinals, while
the supplied class restriction gives the converse.
**Formalization:** Retains the book's hypothesis that the class contains
only ordinals; the preceding property form needs no such restriction. -/
theorem transfinite_induction_class (C : V → Prop)
    (hC : ∀ a, C a → IsOrdinal a) (zero : C empty)
    (succ : ∀ a, IsOrdinal a → C a → C (vsucc a))
    (limit : ∀ a, IsLimitOrdinal a → a ≠ empty →
      (∀ b, b ∈ˢ a → C b) → C a) : ∀ a, C a ↔ IsOrdinal a :=
  fun a => ⟨hC a, transfinite_induction C zero succ limit a⟩

end Jech.Chapter02
