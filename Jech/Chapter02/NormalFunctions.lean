import Jech.Chapter02.Sequences

/-!
# Limits and normal ordinal functions

## When a supremum is a sequence limit

**Definition 2.17.** Suppose $\lambda$ is a nonzero limit ordinal and
$\langle\gamma_\xi:\xi<\lambda\rangle$ is a nondecreasing sequence
of ordinals. Its **limit** is the supremum of its terms:

$$\lim_{\xi\to\lambda}\gamma_\xi
   =\sup_{\xi<\lambda}\gamma_\xi
   =\bigcup\{\gamma_\xi:\xi<\lambda\}.$$

Nondecreasing means that later values contain earlier values as subsets.
The limit can equal a term: a constant sequence is allowed. A strictly
increasing sequence behaves differently, since every term is followed
by a larger one when the length is a limit.

A class function $F$ on the ordinals is **normal** when its values are
ordinals, it is strictly increasing, and it is continuous at every
nonzero limit:

$$F(\lambda)=\sup_{\xi<\lambda}F(\xi).$$

The qualification “nonzero” matters even though zero counts as a limit
ordinal elsewhere in the chapter. There is no continuity requirement at
zero. Normality will describe addition in its second argument, positive
left multiplication, and exponentiation with base greater than one.
Their proofs will use the arithmetic recursion laws.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, Definition 2.17, p. 23.
**Definition:** A nondecreasing ordinal sequence has ordinal values and
preserves comparison weakly on its ordinal domain.
**Rationale:** Equality of distinct-position values is allowed.
**Formalization:** The sequence is an actual internal graph. -/
def IsNondecreasingOrdinalSequence (s a : V) : Prop :=
  IsSequence s a ∧ (∀ i, i ∈ˢ a → IsOrdinal (value s i)) ∧
    ∀ i, i ∈ˢ a → ∀ j, j ∈ˢ a → i ∈ˢ j → value s i ⊆ˢ value s j

/-- **Source:** Jech, Chapter 2, Definition 2.17, p. 23.
**Definition:** A sequence has limit `b` in the book's sense when its length
is a nonzero limit, it is nondecreasing and ordinal-valued, and `b` is the
union of its range. **Rationale:** The hypotheses distinguish the named
sequence limit from the more general supremum operation.
**Formalization:** All three sets remain in the original universe. -/
def IsOrdinalSequenceLimit (s a b : V) : Prop :=
  IsNondecreasingOrdinalSequence s a ∧ IsLimitOrdinal a ∧ a ≠ empty ∧
    b = sequenceSup s

/-- **Source:** Jech, Chapter 2, Definition 2.17, p. 23.
**Statement:** The supremum of a nondecreasing ordinal sequence is an
ordinal. **Proof:** Every range member is a value and hence an ordinal.
**Formalization:** The ordinal-union theorem supplies ordinalhood. -/
theorem IsNondecreasingOrdinalSequence.ordinal_sup {s a : V}
    (hs : IsNondecreasingOrdinalSequence s a) : IsOrdinal (sequenceSup s) := by
  apply ordinal_sequenceSup
  intro y hy
  obtain ⟨i, hi, rfl⟩ := (sequence_enumerates_range hs.1).mp hy
  exact hs.2.1 i hi

/-- **Source:** Jech, Chapter 2, normal class sequences in Definition 2.17,
p. 23. **Definition:** A normal ordinal function is ordinal-valued, strictly
increasing, and continuous at nonzero limits.
**Rationale:** These are precisely the source's two order/continuity
conditions with the ordinal-valued domain and range made explicit.
**Formalization:** An external assignment represents a class function;
its graph on each ordinal is a set by the existing Replacement bridge. -/
structure IsNormalOrdinalFunction (F : V → V) : Prop where
  ordinal : ∀ a, IsOrdinal a → IsOrdinal (F a)
  strict : ∀ {a b}, IsOrdinal a → IsOrdinal b → a ∈ˢ b → F a ∈ˢ F b
  continuous : ∀ a, IsLimitOrdinal a → a ≠ empty →
    F a = sUnion (image F a)

/-!
## Normal functions never decrease an ordinal

Every normal function satisfies $\alpha\leq F(\alpha)$. This does
not say that all values are strictly larger; equality is exactly what
we call a **fixed point**. The assertion follows already from strict
increase, without using continuity.

<details class="proof" markdown="1">
<summary>Proof</summary>

Use transfinite induction. For each $\beta<\alpha$, the induction
hypothesis gives $\beta\leq F(\beta)$, and strict increase gives
$F(\beta)<F(\alpha)$. Thus $\beta<F(\alpha)$. Since $\alpha$ is
the set of all these $\beta$, we have $\alpha\subseteq F(\alpha)$.
Also, strict increase implies weak increase: if $\alpha\leq\beta$,
either they are equal or their images are strictly ordered.

</details>
-/

/-- **Source:** Jech, Chapter 2, normal functions and Exercise 2.7,
pp. 23, 26. **Statement:** A normal function is weakly increasing for
ordinal inclusion. **Proof:** Ordinal inclusion is equality or membership;
apply strict increase in the latter case.
**Formalization:** Only ordinal-valuedness and strictness are used. -/
theorem IsNormalOrdinalFunction.monotone {F : V → V}
    (hF : IsNormalOrdinalFunction F) {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hab : a ⊆ˢ b) : F a ⊆ˢ F b := by
  rcases (ha.subset_iff hb).mp hab with rfl | hab
  · exact Subset.refl _
  · exact (hF.ordinal b hb).subset_of_mem (hF.strict ha hb hab)

/-- **Source:** Jech, Chapter 2, normal functions and Exercise 2.7,
pp. 23, 26. **Statement:** Every ordinal is a subset of its image under a
normal function. **Proof:** By transfinite induction, each predecessor is
at most its image, which strictly precedes the image of the current ordinal.
**Formalization:** The proof does not use the continuity field. -/
theorem IsNormalOrdinalFunction.extensive {F : V → V}
    (hF : IsNormalOrdinalFunction F) {a : V} (ha : IsOrdinal a) : a ⊆ˢ F a := by
  apply ordinal_induction (fun a => a ⊆ˢ F a) _ a ha
  intro b hb ih c hcb
  have hc := hb.mem hcb
  have hFc := hF.ordinal c hc
  have hFb := hF.ordinal b hb
  have hcmp := (hc.subset_iff hFc).mp (ih c hcb)
  rcases hcmp with he | h
  · rw [he]
    exact hF.strict hc hb hcb
  · exact hFb.transitive (F c) c (hF.strict hc hb hcb) h

/-!
## Iterating a rule through the natural numbers

To construct limit ordinals and fixed points, we need the same simple
process: choose a starting set $a_0$, repeatedly apply a rule $H$, and
collect the values into one sequence:

$$a_0=a,\qquad a_{n+1}=H(a_n)\quad(n\in\omega).$$

This is a special case of the transfinite recursion theorem. The rule
receives an earlier history. If that history is empty it returns the
starting value. At a positive finite stage the history has successor
length $n+1$, whose union is $n$; its value at $n$ is the last earlier
term. The rule applies $H$ to that term.

<details class="proof" markdown="1">
<summary>Proof of existence and the iteration equations</summary>

Apply bounded recursion on $\omega$ to the history rule just described.
The result is an internal function with domain $\omega$. At position
zero the restricted domain is empty, so the initial clause applies. At
position $n+1$ the earlier domain is $n+1$, which is nonempty and has
union $n$. Evaluation of the restricted history at $n$ agrees with
evaluation of the whole sequence. These are exactly the two displayed
equations. If the starting value is an ordinal and $H$ sends ordinals
to ordinals, ordinary induction shows that every term is an ordinal.

</details>
-/

private noncomputable def iterationRule (H : V → V) (a : V) (s : V) : V := by
  classical
  exact if dom s = empty then a else H (value s (sUnion (dom s)))

/-- **Source:** Jech, Chapter 2, Exercises 2.6–2.7, p. 26.
**Definition:** The omega iteration of `H` from `a` is the bounded recursive
sequence with the initial/last-value history rule.
**Rationale:** It is the sequence of successive iterates used in both
exercises. **Formalization:** The result is an internal function graph,
constructed by the proved transfinite recursion theorem. -/
noncomputable def omegaIteration (H : V → V) (a : V) : V :=
  recursionSequence (iterationRule H a) ordinal_omega

/-- **Source:** Jech, Chapter 2, Exercises 2.6–2.7, p. 26.
**Statement:** The constructed iteration is a sequence with domain omega.
**Proof:** Apply the domain and functionality theorems for bounded recursion.
**Formalization:** The ordinary sequence is not replaced by an external list. -/
theorem omegaIteration_sequence (H : V → V) (a : V) :
    IsSequence (omegaIteration H a) omega :=
  ⟨ordinal_omega, recursionSequence_isFunction _ _, dom_recursionSequence _ _⟩

/-- **Source:** Jech, Chapter 2, Exercises 2.6–2.7, p. 26.
**Statement:** The initial value of the iteration is its prescribed start.
**Proof:** The earlier history at zero has empty domain.
**Formalization:** This is an evaluation equation for the internal graph. -/
theorem omegaIteration_zero (H : V → V) (a : V) :
    value (omegaIteration H a) empty = a := by
  classical
  unfold omegaIteration
  rw [recursionSequence_equation _ ordinal_omega empty_mem_omega]
  have hd : dom (restrict (recursionSequence (iterationRule H a) ordinal_omega) empty) = empty :=
    dom_restrict_eq_of_subset (empty_subset _)
  change (if dom (restrict (recursionSequence (iterationRule H a) ordinal_omega) empty) = empty
    then a else H (value (restrict (recursionSequence (iterationRule H a) ordinal_omega) empty)
      (sUnion (dom (restrict (recursionSequence (iterationRule H a) ordinal_omega) empty))))) = a
  rw [ite_eq_left hd]

/-- **Source:** Jech, Chapter 2, Exercises 2.6–2.7, p. 26.
**Statement:** The next iterate is obtained by applying the rule to the
current iterate. **Proof:** The preceding domain is a nonempty successor
and its union is the last earlier index.
**Formalization:** Both indices belong to omega. -/
theorem omegaIteration_succ (H : V → V) (a : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    value (omegaIteration H a) (vsucc n) = H (value (omegaIteration H a) n) := by
  classical
  let s := omegaIteration H a
  have hs := omegaIteration_sequence H a
  have hsn := vsucc_mem_omega hn
  have hd : dom (restrict s (vsucc n)) = vsucc n := by
    apply dom_restrict_eq_of_subset
    rw [hs.2.2]
    exact ordinal_omega.subset_of_mem hsn
  have he := recursionSequence_equation (iterationRule H a) ordinal_omega hsn
  change value s (vsucc n) = iterationRule H a (restrict s (vsucc n)) at he
  rw [he]
  unfold iterationRule
  rw [hd, ite_eq_right (ne_empty_of_mem (self_mem_vsucc n)), (ordinal_natural hn).union_succ]
  rw [value_restrict hs.2.1 (hs.2.2.symm ▸ hn) (self_mem_vsucc n)]

/-- **Source:** Jech, Chapter 2, Exercises 2.6–2.7, p. 26.
**Statement:** Iterating an ordinal-preserving rule from an ordinal gives
ordinal terms. **Proof:** Natural-number induction uses the initial and
successor equations. **Formalization:** Induction is over internal omega. -/
theorem omegaIteration_ordinal (H : V → V) {a : V} (ha : IsOrdinal a)
    (hH : ∀ b, IsOrdinal b → IsOrdinal (H b)) {n : V}
    (hn : n ∈ˢ (omega : V)) : IsOrdinal (value (omegaIteration H a) n) := by
  apply natural_induction (fun n => IsOrdinal (value (omegaIteration H a) n)) _ _ hn
  · rw [omegaIteration_zero]
    exact ha
  · intro n hn ih
    rw [omegaIteration_succ H a hn]
    exact hH _ ih

/-- **Source:** Jech, Chapter 2, Exercises 2.6–2.7, p. 26.
**Statement:** The supremum of ordinal-preserving omega iteration is an
ordinal. **Proof:** Every range member is an ordinal iterate.
**Formalization:** Replacement has already formed the entire range as a set. -/
theorem omegaIteration_sup_ordinal (H : V → V) {a : V} (ha : IsOrdinal a)
    (hH : ∀ b, IsOrdinal b → IsOrdinal (H b)) :
    IsOrdinal (sequenceSup (omegaIteration H a)) := by
  apply ordinal_sequenceSup
  intro y hy
  obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range (omegaIteration_sequence H a)).mp hy
  exact omegaIteration_ordinal H ha hH hn

private theorem ordinal_mem_of_subset_of_mem {a b c : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hc : IsOrdinal c)
    (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with rfl | hab
  · exact hbc
  · exact hc.transitive b a hbc hab

/-!
### A supremum with no last term is a limit

Suppose a sequence has ordinal values and each value is strictly below
its supremum $\lambda$. Then $\lambda$ is a limit ordinal. The useful
criterion is successor closure: each $\beta<\lambda$ must also satisfy
$\beta+1<\lambda$. This is the characterization of limits proved earlier.
For an empty sequence the supremum is zero, also a limit under our
convention.

<details class="proof" markdown="1">
<summary>Formal justification of successor closure</summary>

Union membership supplies a term containing $\beta$. The ordinal
successor property gives $\beta+1\subseteq\gamma$. Because
$\gamma\in\lambda$ and all these sets are ordinals, comparison and
transitivity give $\beta+1\in\lambda$. Apply Exercise 2.2.

</details>
-/

/-- **Source:** Jech, Chapter 2, limit reasoning for Exercises 2.6–2.7,
p. 26. **Statement:** A supremum of ordinal terms is a limit when every term
is strictly below it. **Proof:** Every member lies below a term; its successor
is at most that term and hence still below the supremum.
**Formalization:** Includes the empty-range case, whose supremum is zero. -/
theorem sequenceSup_limit_of_terms_below {s : V} (hs : IsFunction s)
    (ho : ∀ i, i ∈ˢ dom s → IsOrdinal (value s i))
    (hb : ∀ i, i ∈ˢ dom s → value s i ∈ˢ sequenceSup s) :
    IsLimitOrdinal (sequenceSup s) := by
  have hl : IsOrdinal (sequenceSup s) := by
    apply ordinal_sequenceSup
    intro y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    rw [← value_eq_of_pair hs hi]
    exact ho i (mem_dom.mpr ⟨y, hi⟩)
  apply hl.limit_iff_succ_closed.mpr
  intro b hbl
  obtain ⟨i, hi, hbi⟩ := (mem_sequenceSup hs).mp hbl
  have hterm := ho i hi
  exact ordinal_mem_of_subset_of_mem (hterm.mem hbi).succ hterm hl
    (hterm.succ_subset_iff.mpr hbi) (hb i hi)

/-!
## Exercise 2.6: there are arbitrarily large limit ordinals

**Statement.** For every ordinal $\alpha$, there is a limit ordinal
$\beta$ with $\alpha<\beta$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Start at $a_0=\alpha+1$ and put $a_{n+1}=a_n+1$. Let
$\beta=\sup_{n<\omega}a_n$. Every term is an ordinal. Moreover,
$a_n\in a_{n+1}\subseteq\beta$, so each term lies strictly below
$\beta$. The preceding supremum argument makes $\beta$ a limit.
Finally $\alpha\in a_0\subseteq\beta$, giving the required strict
inequality. The construction uses only successor and omega iteration;
it does not presuppose ordinal addition.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.6, p. 26.
**Statement:** Every ordinal is strictly below some limit ordinal.
**Proof:** Take the supremum of successive successors starting above the
given ordinal; every term is below a later term.
**Formalization:** Uses a set-coded omega iteration and its internal range. -/
theorem arbitrarily_large_limit_ordinals {a : V} (ha : IsOrdinal a) :
    ∃ b, IsLimitOrdinal b ∧ a ∈ˢ b := by
  let s := omegaIteration (fun x : V => vsucc x) (vsucc a)
  have hs : IsSequence s omega := omegaIteration_sequence _ _
  have ho : ∀ n, n ∈ˢ (omega : V) → IsOrdinal (value s n) :=
    fun _ hn => omegaIteration_ordinal _ ha.succ (fun _ h => h.succ) hn
  have hlt : ∀ n, n ∈ˢ omega → value s n ∈ˢ sequenceSup s := by
    intro n hn
    apply (mem_sequenceSup hs.2.1).mpr
    refine ⟨vsucc n, hs.2.2.symm ▸ vsucc_mem_omega hn, ?_⟩
    rw [omegaIteration_succ _ _ hn]
    exact self_mem_vsucc _
  refine ⟨sequenceSup s, sequenceSup_limit_of_terms_below hs.2.1
    (fun n hn => ho n (hs.2.2 ▸ hn)) (fun n hn => hlt n (hs.2.2 ▸ hn)), ?_⟩
  apply (mem_sequenceSup hs.2.1).mpr
  refine ⟨empty, hs.2.2.symm ▸ empty_mem_omega, ?_⟩
  rw [omegaIteration_zero]
  exact self_mem_vsucc _

/-!
## Exercise 2.7: normal functions have arbitrarily large fixed points

**Statement.** Every normal class function on the ordinals has arbitrarily
large fixed points: for each ordinal $\alpha$ there is an ordinal
$\beta>\alpha$ with $F(\beta)=\beta$.

The key construction works from any starting ordinal $a$. Iterate $F$
through $\omega$ and take the supremum $\lambda$ of the iterates.
The iterates are nondecreasing because $x\leq F(x)$ for every ordinal
$x$. Their supremum is a fixed point. Starting at $a=\alpha+1$ then
ensures that the fixed point is strictly above $\alpha$.

<details class="proof" markdown="1">
<summary>Solution, including the case of a stationary iteration</summary>

Write $a_{n+1}=F(a_n)$ and $\lambda=\sup_n a_n$. We already know
$\lambda\leq F(\lambda)$. To prove the reverse inequality, consider
two cases.

If some $a_n=\lambda$, its next value is $F(\lambda)$, and every
value is at most the supremum. Hence $F(\lambda)\leq\lambda$.
This case includes a sequence that was constant from its first term.

Otherwise every $a_n<\lambda$. The supremum is then a nonzero limit.
For any $\xi<\lambda$, some $a_n$ satisfies $\xi<a_n$, by the
definition of the union. Strict increase gives
$F(\xi)<F(a_n)=a_{n+1}\leq\lambda$. Thus all terms in the continuity
formula $F(\lambda)=\sup_{\xi<\lambda}F(\xi)$ are bounded by
$\lambda$, proving the reverse inequality here as well.

There is also a useful leastness property. If $\delta$ is any fixed
point with $a\leq\delta$, induction shows $a_n\leq\delta$ at every
stage: applying $F$ preserves this bound and $F(\delta)=\delta$.
Therefore $\lambda\leq\delta$. The construction yields the least
fixed point at or above its starting value, although the exercise only
asks for arbitrarily large fixed points.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.7, p. 26.
**Statement:** The supremum of omega iteration of a normal function from
any ordinal is a fixed point. **Proof:** If a term attains the supremum,
the next term gives the bound; otherwise use continuity at the nonzero
limit and cofinality of the iterates.
**Formalization:** The stationary case is included explicitly. -/
theorem IsNormalOrdinalFunction.iteration_sup_fixed {F : V → V}
    (hF : IsNormalOrdinalFunction F) {a : V} (ha : IsOrdinal a) :
    F (sequenceSup (omegaIteration F a)) = sequenceSup (omegaIteration F a) := by
  classical
  let s := omegaIteration F a
  let l := sequenceSup s
  have hs : IsSequence s omega := omegaIteration_sequence F a
  have ho : ∀ n, n ∈ˢ (omega : V) → IsOrdinal (value s n) :=
    fun _ hn => omegaIteration_ordinal F ha hF.ordinal hn
  have hl : IsOrdinal l := omegaIteration_sup_ordinal F ha hF.ordinal
  have hbound : ∀ n, n ∈ˢ omega → value s n ⊆ˢ l :=
    fun _ hn => value_subset_sequenceSup hs.2.1 (hs.2.2.symm ▸ hn)
  apply Subset.antisymm _ (hF.extensive hl)
  by_cases hatt : ∃ n, n ∈ˢ omega ∧ value s n = l
  · obtain ⟨n, hn, he⟩ := hatt
    have hnext := hbound (vsucc n) (vsucc_mem_omega hn)
    rw [omegaIteration_succ F a hn, he] at hnext
    exact hnext
  · have hbelow : ∀ n, n ∈ˢ omega → value s n ∈ˢ l := by
      intro n hn
      exact (ho n hn).mem_of_subset_of_ne hl (hbound n hn)
        (fun he => hatt ⟨n, hn, he⟩)
    have hlim : IsLimitOrdinal l := sequenceSup_limit_of_terms_below hs.2.1
      (fun n hn => ho n (hs.2.2 ▸ hn))
      (fun n hn => hbelow n (hs.2.2 ▸ hn))
    have hne : l ≠ empty := ne_empty_of_mem (hbelow empty empty_mem_omega)
    rw [hF.continuous l hlim hne]
    intro z hz
    obtain ⟨b, hb, hzb⟩ := mem_sUnion.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    obtain ⟨n, hnD, hin⟩ := (mem_sequenceSup hs.2.1).mp hi
    have hn : n ∈ˢ omega := hs.2.2 ▸ hnD
    have hFn := hF.ordinal (value s n) (ho n hn)
    have hsmall := hFn.subset_of_mem (hF.strict (hl.mem hi) (ho n hn) hin)
    have hnext := hbound (vsucc n) (vsucc_mem_omega hn)
    rw [omegaIteration_succ F a hn] at hnext
    exact hnext z (hsmall z hzb)

/-- **Source:** Jech, Chapter 2, Exercise 2.7 and the least-fixed-point
argument used in Exercise 2.12, p. 26.
**Statement:** Iteration from `a` stays below any fixed point at least `a`.
**Proof:** Natural induction preserves the bound under the normal function;
then take the supremum. **Formalization:** The conclusion is internal
ordinal inclusion, so it permits equality with the bound. -/
theorem IsNormalOrdinalFunction.iteration_sup_le_fixed {F : V → V}
    (hF : IsNormalOrdinalFunction F) {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hab : a ⊆ˢ b) (hfix : F b = b) :
    sequenceSup (omegaIteration F a) ⊆ˢ b := by
  have hs := omegaIteration_sequence F a
  apply (sequenceSup_subset_iff hs.2.1).mpr
  intro n hnD
  have hn : n ∈ˢ omega := hs.2.2 ▸ hnD
  apply natural_induction (fun n => value (omegaIteration F a) n ⊆ˢ b) _ _ hn
  · rw [omegaIteration_zero]
    exact hab
  · intro n hn ih
    rw [omegaIteration_succ F a hn]
    rw [← hfix]
    exact hF.monotone (omegaIteration_ordinal F ha hF.ordinal hn) hb ih

/-- **Source:** Jech, Chapter 2, Exercise 2.7, p. 26.
**Statement:** A normal ordinal function has a fixed point strictly above
every given ordinal. **Proof:** Iterate from the successor of the bound,
and take the supremum. **Formalization:** The witness is an internal
ordinal; no set of all fixed points is formed. -/
theorem IsNormalOrdinalFunction.arbitrarily_large_fixed_points {F : V → V}
    (hF : IsNormalOrdinalFunction F) {a : V} (ha : IsOrdinal a) :
    ∃ b, IsOrdinal b ∧ a ∈ˢ b ∧ F b = b := by
  let s := omegaIteration F (vsucc a)
  have hs := omegaIteration_sequence F (vsucc a)
  refine ⟨sequenceSup s, omegaIteration_sup_ordinal F ha.succ hF.ordinal, ?_,
    hF.iteration_sup_fixed ha.succ⟩
  apply (mem_sequenceSup hs.2.1).mpr
  refine ⟨empty, hs.2.2.symm ▸ empty_mem_omega, ?_⟩
  rw [omegaIteration_zero]
  exact self_mem_vsucc _

end Jech.Chapter02
