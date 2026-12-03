import Jech.Chapter03.Hartogs
import Jech.Chapter03.FiniteCardinals
import Jech.Chapter02.NormalFunctions

/-!
# Enumerating the infinite cardinals

## The aleph sequence

The finite cardinals are the natural-number ordinals, and $\omega$ is
the least infinite cardinal. Lemma 3.4 gives both operations needed to
continue beyond it: take the least cardinal strictly above a given
ordinal, or take the supremum of a set of cardinals. Transfinite recursion
therefore defines the **aleph sequence** by

$$\aleph_0=\omega,\qquad
\aleph_{\alpha+1}=(\aleph_\alpha)^+,\qquad
\aleph_\lambda=\bigcup_{\xi<\lambda}\aleph_\xi
\quad(\lambda\text{ a nonzero limit}).$$

The superscript $+$ in the successor clause denotes **cardinal
successor**. It is generally very different from the ordinal successor
$\aleph_\alpha+1$. Indeed, every infinite cardinal is a limit ordinal.

The book writes $\aleph_\alpha$ when emphasizing cardinal size and
$\omega_\alpha$ when emphasizing the initial ordinal's order type.
Both notations name the same set here. The Lean assignment `aleph`
therefore serves both roles. Its graph on each ordinal domain is an
actual internal function; the complete assignment is a class, represented
by a Lean function on the surrounding set universe.

<details class="proof" markdown="1">
<summary>Why the recursion exists and stays among cardinals</summary>

At a stage with empty earlier domain, the rule returns $\omega$. At a
successor stage, the union of the earlier domain recovers its predecessor;
the rule takes the cardinal successor of the value there. At a nonzero
limit, it takes the union of the range of the earlier graph. Theorem 2.15
supplies the assignment satisfying this rule.

Transfinite induction proves that each value is a cardinal: the starting
value is the cardinal $\omega$, a cardinal successor is a cardinal, and
Lemma 3.4(ii) says that the supremum of any set of cardinals is a cardinal.
The same three cases prove uniqueness of the displayed specification.

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def alephRule (f : V) : V := by
  classical
  exact if dom f = empty then omega else
    if IsLimitOrdinal (dom f) then sUnion (ran f)
    else cardinalSuccessor (value f (sUnion (dom f)))

/-- **Source:** Jech, Chapter 3, aleph recursion following Lemma 3.4, p.30.
**Definition:** Aleph starts at omega, takes cardinal successors at successor
indices, and unions earlier values at nonzero limits.
**Rationale:** These are the successor and supremum operations furnished
by Lemma 3.4. **Formalization:** The class assignment uses the proved
ordinal recursion theorem over the original universe of internal sets. -/
noncomputable def aleph (a : V) : V := ordinalRecursion alephRule a

/-- **Source:** Jech, Chapter 3, first aleph recursion clause, p.30.
**Statement:** The zeroth aleph is omega. **Proof:** Evaluate the empty
history branch. **Formalization:** Zero is the internal empty ordinal. -/
theorem aleph_zero : aleph (empty : V) = omega := by
  rw [aleph, ordinalRecursion_equation _ ordinal_empty]
  unfold alephRule
  rw [dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 3, successor aleph recursion clause, p.30.
**Statement:** The aleph at a successor index is the cardinal successor
of the preceding aleph. **Proof:** A successor domain is nonempty and
not a limit; its union recovers the predecessor.
**Formalization:** Distinguishes cardinalSuccessor from ordinal vsucc. -/
theorem aleph_succ {a : V} (ha : IsOrdinal a) :
    aleph (vsucc a) = cardinalSuccessor (aleph a) := by
  rw [aleph, ordinalRecursion_equation _ ha.succ]
  unfold alephRule
  rw [dom_graph, ite_eq_right (vsucc_ne_empty a)]
  have hnlim : ¬ IsLimitOrdinal (vsucc a) := fun h => h.2 a ha rfl
  rw [ite_eq_right hnlim, ha.union_succ, value_graph_on _ _ (self_mem_vsucc a)]
  rfl

/-- **Source:** Jech, Chapter 3, limit aleph recursion clause, p.30.
**Statement:** At a nonzero limit index, the aleph is the union of the
earlier alephs. **Proof:** Evaluate the limit-history branch and identify
the range of its graph with the replacement image.
**Formalization:** The nonzero premise preserves the separate initial value. -/
theorem aleph_limit {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    aleph a = sUnion (image aleph a) := by
  rw [aleph, ordinalRecursion_equation _ ha.1]
  unfold alephRule
  rw [dom_graph, ite_eq_right hne, ite_eq_left ha, ran_graph_eq_image]
  rfl

/-- **Source:** Jech, Chapter 3, cardinal-valued aleph enumeration, p.30.
**Statement:** Every aleph at an ordinal index is a cardinal ordinal.
**Proof:** Transfinite induction uses the cardinality of omega, cardinal
successor existence, and closure of cardinals under suprema.
**Formalization:** Does not assume arbitrary sets have cardinal representatives. -/
theorem aleph_cardinal {a : V} (ha : IsOrdinal a) : IsCardinal (aleph a) := by
  apply transfinite_induction (fun a => IsCardinal (aleph a)) _ _ _ a ha
  · rw [aleph_zero]
    exact omega_isCardinal
  · intro b hb _
    rw [aleph_succ hb]
    exact cardinalSuccessor_isCardinal _
  · intro b hb hne ih
    rw [aleph_limit hb hne]
    apply cardinal_sup
    intro k hk
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hk
    exact ih c hc

/-- **Source:** Jech, Chapter 3, initial-ordinal interpretation of alephs,
p.30. **Statement:** Every aleph at an ordinal index is an ordinal.
**Proof:** It is a cardinal ordinal. **Formalization:** This also supplies
the order-type reading denoted omega-subscript in the book. -/
theorem aleph_ordinal {a : V} (ha : IsOrdinal a) : IsOrdinal (aleph a) :=
  (aleph_cardinal ha).ordinal

/-- **Source:** Jech, Chapter 3, uniqueness of the aleph recursion, p.30.
**Statement:** The three recursion clauses determine the aleph assignment
on all ordinal inputs. **Proof:** Transfinite induction identifies initial
values, successor values, and the earlier images at limits.
**Formalization:** Off-ordinal inputs are outside the specification. -/
theorem aleph_unique (F : V → V) (hzero : F empty = omega)
    (hsucc : ∀ a, IsOrdinal a → F (vsucc a) = cardinalSuccessor (F a))
    (hlimit : ∀ a, IsLimitOrdinal a → a ≠ empty → F a = sUnion (image F a)) :
    ∀ a, IsOrdinal a → F a = aleph a := by
  apply transfinite_induction
  · rw [hzero, aleph_zero]
  · intro a ha ih
    rw [hsucc a ha, aleph_succ ha, ih]
  · intro a ha hne ih
    rw [hlimit a ha hne, aleph_limit ha hne]
    exact congrArg sUnion (image_congr ih)

/-!
## Strict increase and continuity

The aleph sequence never repeats a cardinal. At successors the cardinal
successor is strictly larger. At a limit, every earlier value is below
the next value after it, and that next value is among the values being
united. These observations prove strict increase through all ordinal
indices. Together with the limit equation, they say precisely that the
aleph assignment is a **normal ordinal function**.

In particular, $\alpha\leq\aleph_\alpha$ for every ordinal $\alpha$,
and $\omega\leq\aleph_\alpha$. The former is a general consequence of
normality; the latter follows by comparison with the initial value.

<details class="proof" markdown="1">
<summary>Proof of strict increase</summary>

Induct on the upper index $\beta$. There is no smaller index when
$\beta=0$. At $\beta=\gamma+1$, a smaller index is either $\gamma$
itself or is smaller than $\gamma$; the successor inequality and the
induction hypothesis give the result. At a nonzero limit $\beta$, an
index $\alpha<\beta$ has $\alpha+1<\beta$. The value
$\aleph_\alpha$ lies in $\aleph_{\alpha+1}$, which is one of the sets
whose union is $\aleph_\beta$.

</details>
-/

/-- **Source:** Jech, Chapter 3, increasing aleph enumeration, p.30.
**Statement:** The aleph assignment is strictly increasing on ordinals.
**Proof:** Transfinite induction on the upper index uses cardinal-successor
strictness and the inclusion of a next-stage value in a limit supremum.
**Formalization:** Both strict comparisons are internal membership. -/
theorem aleph_strict {a b : V} (_ha : IsOrdinal a) (hb : IsOrdinal b)
    (hab : a ∈ˢ b) : aleph a ∈ˢ aleph b := by
  have main : ∀ b : V, IsOrdinal b → ∀ a, a ∈ˢ b → aleph a ∈ˢ aleph b := by
    apply transfinite_induction
    · intro a ha0
      exact False.elim (not_mem_empty a ha0)
    · intro b hb ih a hab
      rw [aleph_succ hb]
      rcases mem_vsucc.mp hab with hab | rfl
      · exact (cardinalSuccessor_isCardinal (aleph b)).ordinal.transitive _ _
          (cardinalSuccessor_gt (aleph_ordinal hb)) (ih a hab)
      · exact cardinalSuccessor_gt (aleph_ordinal hb)
    · intro b hb hne _ a hab
      rw [aleph_limit hb hne]
      refine mem_sUnion.mpr ⟨aleph (vsucc a), mem_image.mpr ⟨vsucc a, hb.succ_mem hab, rfl⟩, ?_⟩
      rw [aleph_succ (hb.1.mem hab)]
      exact cardinalSuccessor_gt (aleph_ordinal (hb.1.mem hab))
  exact main b hb a hab

/-- **Source:** Jech, Chapter 3, normal aleph sequence, pp.30,33.
**Statement:** Aleph is a normal ordinal function.
**Proof:** Combine ordinal-valuedness, strict increase, and the nonzero
limit equation. **Formalization:** Reuses the checked Chapter 2 normality API. -/
theorem aleph_normal : IsNormalOrdinalFunction (aleph : V → V) :=
  ⟨fun _ h => aleph_ordinal h, fun ha hb hab => aleph_strict ha hb hab,
    fun _ h hn => aleph_limit h hn⟩

/-- **Source:** Jech, Chapter 3, increasing enumeration, p.30.
**Statement:** Weak inclusion of ordinal indices gives weak inclusion
of alephs. **Proof:** Normal functions are monotone.
**Formalization:** Equality of indices is included. -/
theorem aleph_mono {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hab : a ⊆ˢ b) : aleph a ⊆ˢ aleph b := aleph_normal.monotone ha hb hab

/-- **Source:** Jech, Chapter 3, comparison of index and aleph, pp.30,33.
**Statement:** Every ordinal is at most its indexed aleph.
**Proof:** Every normal ordinal function is extensive.
**Formalization:** This bound also supplies a set-sized index in the
coverage argument for any given infinite cardinal. -/
theorem aleph_extensive {a : V} (ha : IsOrdinal a) : a ⊆ˢ aleph a :=
  aleph_normal.extensive ha

/-- **Source:** Jech, Chapter 3, alephs are infinite, p.30.
**Statement:** Omega is included in every aleph at an ordinal index.
**Proof:** Compare the zero index to the given ordinal and use the initial
equation. **Formalization:** Includes equality at the first index. -/
theorem omega_subset_aleph {a : V} (ha : IsOrdinal a) : (omega : V) ⊆ˢ aleph a := by
  have h := aleph_mono ordinal_empty ha (empty_subset a)
  rw [aleph_zero] at h
  exact h

/-- **Source:** Jech, Chapter 3, infinite aleph enumeration, p.30.
**Statement:** Every aleph at an ordinal index is an infinite set.
**Proof:** Its ordinal carrier contains omega.
**Formalization:** Uses the previously proved finite/infinite characterization
for ordinals. -/
theorem aleph_infinite {a : V} (ha : IsOrdinal a) : InfiniteSet (aleph a) :=
  (ordinal_infinite_iff_omega_subset (aleph_ordinal ha)).mpr (omega_subset_aleph ha)

/-- **Source:** Jech, Chapter 3, infinite-cardinal ordinal behavior, pp.29–30.
**Statement:** Every aleph is a limit ordinal.
**Proof:** Infinite cardinal ordinals cannot be ordinal successors.
**Formalization:** A successor cardinal is still a limit as an ordinal. -/
theorem aleph_isLimit {a : V} (ha : IsOrdinal a) : IsLimitOrdinal (aleph a) :=
  infinite_cardinal_isLimit (aleph_cardinal ha) (aleph_infinite ha)

/-- **Source:** Jech, Chapter 3, distinctness of the aleph enumeration, p.30.
**Statement:** Equal alephs at ordinal indices have equal indices.
**Proof:** Either strict index comparison would give membership of an
ordinal in itself. **Formalization:** Injectivity is restricted to ordinals. -/
theorem aleph_injective {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (he : aleph a = aleph b) : a = b := by
  rcases ha.trichotomy hb with hab | hab | hba
  · have h := aleph_strict ha hb hab
    rw [he] at h
    exact False.elim ((aleph_ordinal hb).not_mem_self h)
  · exact hab
  · have h := aleph_strict hb ha hba
    rw [he] at h
    exact False.elim ((aleph_ordinal hb).not_mem_self h)

/-!
## Every infinite cardinal appears

Calling the sequence an enumeration requires more than strict increase.
We must prove that it skips no infinite initial ordinal. The successor
rule leaves no cardinal between two consecutive values, and the limit
rule leaves no gap at a limit stage. Together they imply that each
infinite cardinal has a unique aleph index.

<details class="proof" markdown="1">
<summary>Proof that the enumeration covers every infinite cardinal</summary>

Let $\kappa$ be an infinite cardinal. There is some index with
$\kappa\leq\aleph_\alpha$: the index $\kappa$ itself works by
extensivity. Choose the least such index $\alpha$. Every earlier aleph
is strictly below $\kappa$.

If $\alpha=0$, the inequalities $\omega\leq\kappa\leq\aleph_0=\omega$
give equality. If $\alpha=\beta+1$, then $\aleph_\beta<\kappa$,
and minimality of cardinal successor gives
$\aleph_\alpha=(\aleph_\beta)^+\leq\kappa$. At a nonzero limit,
every earlier aleph is a subset of $\kappa$, so their union is also a
subset of $\kappa$. In all cases the opposite inequality defining
$\alpha$ gives $\aleph_\alpha=\kappa$. Strict increase makes the
index unique.

</details>
-/

/-- **Source:** Jech, Chapter 3, enumeration of all alephs, p.30.
**Statement:** Every infinite cardinal is an aleph at an ordinal index.
**Proof:** Take the least index whose value bounds the cardinal; the zero,
successor, and limit cases all force equality.
**Formalization:** The index exists by normal-function extensivity, and
leastness uses ordinal class leastness rather than an arbitrary selection. -/
theorem infinite_cardinal_is_aleph {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : ∃ a, IsOrdinal a ∧ aleph a = k := by
  classical
  obtain ⟨a, ⟨ha, hka⟩, hmin⟩ := ordinal_class_least
    (fun a => IsOrdinal a ∧ k ⊆ˢ aleph a) (fun _ h => h.1)
    ⟨k, hk.ordinal, aleph_extensive hk.ordinal⟩
  have hprev : ∀ b, b ∈ˢ a → aleph b ∈ˢ k := by
    intro b hb
    have hnot : ¬ k ⊆ˢ aleph b := by
      intro hkb
      rcases hmin b ⟨ha.mem hb, hkb⟩ with he | hab
      · exact ha.not_mem_self (he ▸ hb)
      · exact ha.not_mem_self (ha.transitive b a hb hab)
    rcases (aleph_ordinal (ha.mem hb)).trichotomy hk.ordinal with h | he | h
    · exact h
    · exact False.elim (hnot (he.symm ▸ Subset.refl k))
    · exact False.elim (hnot ((aleph_ordinal (ha.mem hb)).subset_of_mem h))
  have hak : aleph a ⊆ˢ k := by
    by_cases he : a = empty
    · rw [he, aleph_zero]
      exact hω
    by_cases hs : ∃ b, IsOrdinal b ∧ a = vsucc b
    · obtain ⟨b, hb, rfl⟩ := hs
      rw [aleph_succ hb]
      exact cardinalSuccessor_minimal hk (hprev b (self_mem_vsucc b))
    · have hlim : IsLimitOrdinal a := ⟨ha, fun b hb hab => hs ⟨b, hb, hab⟩⟩
      rw [aleph_limit hlim he]
      intro x hx
      obtain ⟨c, hc, hxc⟩ := mem_sUnion.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
      exact hk.ordinal.transitive _ _ (hprev b hb) hxc
  refine ⟨a, ha, ?_⟩
  apply ext
  intro x
  exact ⟨hak x, hka x⟩

/-- **Source:** Jech, Chapter 3, exact range of the aleph sequence, p.30.
**Statement:** A set is an infinite cardinal exactly when it is an aleph
at some ordinal index. **Proof:** Aleph values are infinite cardinals and
the coverage theorem supplies the converse.
**Formalization:** Infinitude is expressed by inclusion of omega in the
cardinal carrier. -/
theorem aleph_range_iff {k : V} :
    (∃ a, IsOrdinal a ∧ aleph a = k) ↔ IsCardinal k ∧ (omega : V) ⊆ˢ k := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨aleph_cardinal ha, omega_subset_aleph ha⟩
  · rintro ⟨hk, hω⟩
    exact infinite_cardinal_is_aleph hk hω

/-- **Source:** Jech, Chapter 3, unique aleph indices, p.30.
**Statement:** Each infinite cardinal has exactly one ordinal aleph index.
**Proof:** Combine coverage with injectivity of the normal enumeration.
**Formalization:** Uniqueness quantifies only over ordinal indices. -/
theorem infinite_cardinal_aleph_index_unique {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    ∃ a, IsOrdinal a ∧ aleph a = k ∧ ∀ b, IsOrdinal b → aleph b = k → b = a := by
  obtain ⟨a, ha, he⟩ := infinite_cardinal_is_aleph hk hω
  exact ⟨a, ha, he, fun b hb hbe => aleph_injective hb ha (hbe.trans he.symm)⟩

/-- **Source:** Jech, Chapter 3, order correspondence of aleph indices,
p.30. **Statement:** Strict comparison of alephs is equivalent to strict
comparison of their ordinal indices.
**Proof:** Strict increase proves one direction; trichotomy rules out the
other two possibilities for the converse.
**Formalization:** Both orderings are ordinal membership. -/
theorem aleph_mem_iff {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    aleph a ∈ˢ aleph b ↔ a ∈ˢ b := by
  constructor
  · intro h
    rcases ha.trichotomy hb with hab | he | hba
    · exact hab
    · subst b
      exact False.elim ((aleph_ordinal ha).not_mem_self h)
    · exact False.elim ((aleph_ordinal hb).not_mem_self
        ((aleph_ordinal hb).transitive _ _ h (aleph_strict hb ha hba)))
  · exact aleph_strict ha hb

/-- **Source:** Jech, Chapter 3, nonzero aleph values, p.30.
**Statement:** Every aleph at an ordinal index is nonempty.
**Proof:** It contains omega, which contains zero.
**Formalization:** Supplies the positivity premise in later cofinality results. -/
theorem aleph_ne_zero {a : V} (ha : IsOrdinal a) : aleph a ≠ empty :=
  ne_empty_of_mem (omega_subset_aleph ha empty empty_mem_omega)

/-- **Source:** Jech, Chapter 3, limit aleph suprema, p.30.
**Statement:** An ordinal lies below a nonzero limit-index aleph exactly
when it lies below one of the earlier alephs.
**Proof:** Unpack membership in the union of the replacement image.
**Formalization:** Records cofinality of the earlier aleph values. -/
theorem mem_aleph_limit_iff {a x : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    x ∈ˢ aleph a ↔ ∃ b, b ∈ˢ a ∧ x ∈ˢ aleph b := by
  rw [aleph_limit ha hne]
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_sUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
    exact ⟨b, hb, hxc⟩
  · rintro ⟨b, hb, hx⟩
    exact mem_sUnion.mpr ⟨aleph b, mem_image.mpr ⟨b, hb, rfl⟩, hx⟩

/-!
## Successor and limit cardinals

A **successor cardinal** is a value $\aleph_{\alpha+1}$: it is the
next cardinal after an earlier infinite cardinal. A **limit cardinal**
has a limit aleph index. These terms describe the place in the cardinal
enumeration, not the ordinal's final-element behavior.

Our Chapter 2 convention includes zero among limit ordinals. Accordingly,
$\aleph_0=\omega$ is included among limit cardinals here. Statements
about an uncountable limit cardinal, or about a nonzero limit aleph index,
explicitly exclude this first case. Every infinite cardinal belongs to
exactly one of the successor and limit classes.

<details class="proof" markdown="1">
<summary>Proof of the distinction</summary>

Use the unique aleph index. An ordinal index either is a successor or
is a limit, and these cases are disjoint. The definitions transfer this
partition of indices to the infinite cardinals. A successor-index aleph
cannot also have a limit index because injectivity would identify the
two indices.

</details>
-/

/-- **Source:** Jech, Chapter 3, successor-cardinal terminology, p.30.
**Definition:** A successor cardinal is an aleph at a successor ordinal
index. **Rationale:** It is the least cardinal above the preceding aleph.
**Formalization:** The predecessor index is explicitly an ordinal. -/
def IsSuccessorCardinal (k : V) : Prop :=
  ∃ a, IsOrdinal a ∧ k = aleph (vsucc a)

/-- **Source:** Jech, Chapter 3, limit-cardinal terminology, p.30.
**Definition:** A limit cardinal is an aleph at a limit ordinal index.
**Rationale:** This is the index distinction in the source enumeration.
**Formalization:** Zero counts as a limit index, so omega is included. -/
def IsLimitCardinal (k : V) : Prop :=
  ∃ a, IsLimitOrdinal a ∧ k = aleph a

/-- **Source:** Jech, Chapter 3, first infinite cardinal convention, p.30.
**Statement:** Omega is a limit cardinal under the convention that zero
is a limit index. **Proof:** Its index is zero.
**Formalization:** Makes the boundary convention explicit. -/
theorem omega_isLimitCardinal : IsLimitCardinal (omega : V) :=
  ⟨empty, limit_empty, aleph_zero.symm⟩

/-- **Source:** Jech, Chapter 3, successor/limit cardinal distinction, p.30.
**Statement:** An infinite cardinal is either a successor cardinal or a
limit cardinal. **Proof:** Its aleph index is either a successor or not,
and a nonsuccessor ordinal is a limit.
**Formalization:** Coverage of the enumeration supplies the index. -/
theorem infinite_cardinal_successor_or_limit {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : IsSuccessorCardinal k ∨ IsLimitCardinal k := by
  classical
  obtain ⟨a, ha, rfl⟩ := infinite_cardinal_is_aleph hk hω
  by_cases hs : ∃ b, IsOrdinal b ∧ a = vsucc b
  · obtain ⟨b, hb, rfl⟩ := hs
    exact Or.inl ⟨b, hb, rfl⟩
  · exact Or.inr ⟨a, ⟨ha, fun b hb hab => hs ⟨b, hb, hab⟩⟩, rfl⟩

/-- **Source:** Jech, Chapter 3, disjoint successor/limit cardinal cases,
p.30. **Statement:** No cardinal is both a successor cardinal and a limit
cardinal. **Proof:** Injectivity would make a limit index a successor.
**Formalization:** This distinction is independent of the fact that every
infinite cardinal is a limit as an ordinal. -/
theorem successorCardinal_not_limit {k : V} (hs : IsSuccessorCardinal k) :
    ¬ IsLimitCardinal k := by
  rintro ⟨b, hb, he⟩
  obtain ⟨a, ha, he'⟩ := hs
  exact hb.2 a ha (aleph_injective hb.1 ha.succ (he.symm.trans he'))

end Jech.Chapter03
