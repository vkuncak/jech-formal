import Jech.Chapter04.Topology
import Jech.Chapter03.Hartogs

/-!
# Descending transfinite constructions

## Repeated removal, including limit stages

The Cantor–Bendixson argument repeatedly removes isolated points. Its
tree version repeatedly removes nodes that cannot support two
incomparable continuations. Both constructions have the same transfinite
shape. Starting with a subset $A$ of a fixed carrier $X$, apply a rule
$G$ that only removes elements, and retain at a limit exactly those
elements present at every earlier stage:

$$D_0=A,\qquad D_{\alpha+1}=G(D_\alpha),\qquad
D_\lambda=\bigcap_{\xi<\lambda}D_\xi
\quad(\lambda\ne0\text{ a limit}).$$

The intersection is taken within $X$. Each history is the actual
internal graph of the earlier values, and its range is a set by
Replacement. Thus the limit clause includes **all** earlier stages,
even when the index is an uncountable ordinal. No enumeration of the
earlier stages is built into the definition.

A rule is **contracting on $X$** if $G(B)\subseteq B$ for every
$B\subseteq X$. This condition suffices for the stages to decrease.
It does not say that $G$ preserves inclusions between different inputs;
some applications have that stronger property, but the basic recursion
and its stabilization principle do not require it.

<details class="proof" markdown="1">
<summary>Existence, uniqueness, and decreasingness</summary>

The ordinal recursion theorem supplies the assignment. The empty
history returns $A$; a successor history reads its last value and applies
$G$; a nonzero limit history takes the intersection of its range.
Transfinite induction shows that every value is contained in $X$.

For decreasingness, induct on the later index. At a successor the new
set lies in its immediate predecessor, and the induction hypothesis
compares that predecessor with every earlier stage. At a limit the
desired containment is one of the defining intersection conditions.
The same three cases show that any assignment satisfying the displayed
recursion agrees with this one.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, derivative iterations in Theorem 4.6 and
the sequential-tree discussion, pp. 40–44.
**Definition:** A rule is contracting on a carrier when it maps each
subset to one of its own subsets. **Rationale:** Every successor step
removes elements. **Formalization:** No monotonicity assumption is hidden
in this predicate. -/
def IsContractingOn (G : V → V) (X : V) : Prop :=
  ∀ B, B ⊆ˢ X → G B ⊆ˢ B

private noncomputable def descendingRule (X A : V) (G : V → V) (f : V) : V := by
  classical
  exact if dom f = empty then A else
    if IsLimitOrdinal (dom f) then familyInter X (ran f)
    else G (value f (sUnion (dom f)))

/-- **Source:** Jech, Chapter 4, transfinite derivative construction,
pp. 40–41 and 43–44. **Definition:** The descending iteration starts at A,
applies G at successors, and intersects earlier stages at positive limits.
**Rationale:** Isolates the common transfinite construction used for
closed sets and trees. **Formalization:** Uses the proved internal ordinal
recursion theorem; every bounded history is an internal set graph. -/
noncomputable def descendingIterate (X A : V) (G : V → V) (a : V) : V :=
  ordinalRecursion (descendingRule X A G) a

/-- **Source:** Jech, Chapter 4, initial derivative stage, p. 40.
**Statement:** The zeroth stage is the initial set.
**Proof:** Evaluate the empty-history branch.
**Formalization:** Zero is the internal empty ordinal. -/
theorem descendingIterate_zero (X A : V) (G : V → V) :
    descendingIterate X A G empty = A := by
  rw [descendingIterate, ordinalRecursion_equation _ ordinal_empty]
  unfold descendingRule
  rw [dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 4, successor derivative stage, p. 40.
**Statement:** A successor stage applies the removal rule to its predecessor.
**Proof:** The successor history is nonempty and not a limit, and its
domain union recovers the predecessor. **Formalization:** Evaluation is
inside the actual earlier graph. -/
theorem descendingIterate_succ (X A : V) (G : V → V) {a : V}
    (ha : IsOrdinal a) :
    descendingIterate X A G (vsucc a) = G (descendingIterate X A G a) := by
  rw [descendingIterate, ordinalRecursion_equation _ ha.succ]
  unfold descendingRule
  rw [dom_graph, ite_eq_right (vsucc_ne_empty a)]
  have hnlim : ¬ IsLimitOrdinal (vsucc a) := fun h => h.2 a ha rfl
  rw [ite_eq_right hnlim, ha.union_succ, value_graph_on _ _ (self_mem_vsucc a)]
  rfl

/-- **Source:** Jech, Chapter 4, limit derivative stage, p. 40.
**Statement:** At a nonzero limit the stage is the intersection of all
earlier stages. **Proof:** Evaluate the limit branch and identify the
graph range with the replacement image. **Formalization:** The nonzero
premise keeps the initial condition separate from the empty intersection. -/
theorem descendingIterate_limit (X A : V) (G : V → V) {a : V}
    (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    descendingIterate X A G a = familyInter X (image (descendingIterate X A G) a) := by
  rw [descendingIterate, ordinalRecursion_equation _ ha.1]
  unfold descendingRule
  rw [dom_graph, ite_eq_right hne, ite_eq_left ha, ran_graph_eq_image]
  rfl

/-- **Source:** Jech, Chapter 4, uniqueness of the transfinite derivative
sequence, pp. 40–41. **Statement:** The initial, successor, and positive
limit equations determine all ordinal stages.
**Proof:** Transfinite induction identifies equal predecessor values and
equal limit images. **Formalization:** The conclusion concerns ordinal
inputs only; totalization elsewhere has no mathematical role. -/
theorem descendingIterate_unique (X A : V) (G F : V → V)
    (hzero : F empty = A)
    (hsucc : ∀ a, IsOrdinal a → F (vsucc a) = G (F a))
    (hlimit : ∀ a, IsLimitOrdinal a → a ≠ empty →
      F a = familyInter X (image F a)) :
    ∀ a, IsOrdinal a → F a = descendingIterate X A G a := by
  apply transfinite_induction
  · rw [hzero, descendingIterate_zero]
  · intro a ha ih
    rw [hsucc a ha, descendingIterate_succ X A G ha, ih]
  · intro a ha hne ih
    rw [hlimit a ha hne, descendingIterate_limit X A G ha hne]
    exact congrArg (familyInter X) (image_congr ih)

/-- **Source:** Jech, Chapter 4, boundedness of derivative stages,
pp. 40–41. **Statement:** Every ordinal stage remains inside the carrier.
**Proof:** Transfinite induction uses contraction and relative intersections.
**Formalization:** Requires the initial set to be a carrier subset. -/
theorem descendingIterate_subset {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) {a : V} (ha : IsOrdinal a) :
    descendingIterate X A G a ⊆ˢ X := by
  apply transfinite_induction (fun a => descendingIterate X A G a ⊆ˢ X) _ _ _ a ha
  · rw [descendingIterate_zero]
    exact hA
  · intro b hb ih
    rw [descendingIterate_succ X A G hb]
    exact Subset.trans (hG _ ih) ih
  · intro b hb hne _
    rw [descendingIterate_limit X A G hb hne]
    exact familyInter_subset _ _

/-- **Source:** Jech, Chapter 4, decreasing derivative stages, p. 40.
**Statement:** A strictly later stage is contained in each earlier stage.
**Proof:** Induction on the later ordinal uses contraction at successors
and the defining intersection at limits. **Formalization:** Works for
every ordinal pair, with no countability restriction on the indices. -/
theorem descendingIterate_mem_antitone {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) {b : V} (hb : IsOrdinal b) :
    ∀ a, a ∈ˢ b → descendingIterate X A G b ⊆ˢ descendingIterate X A G a := by
  apply transfinite_induction (fun b => ∀ a, a ∈ˢ b →
    descendingIterate X A G b ⊆ˢ descendingIterate X A G a) _ _ _ b hb
  · intro a ha
    exact (not_mem_empty a ha).elim
  · intro c hc ih a ha
    rw [descendingIterate_succ X A G hc]
    have hs := hG _ (descendingIterate_subset hA hG hc)
    rcases mem_vsucc.mp ha with ha | rfl
    · exact Subset.trans hs (ih a ha)
    · exact hs
  · intro c hc hne _ a ha
    rw [descendingIterate_limit X A G hc hne]
    intro x hx
    exact (mem_familyInter.mp hx).2 _ (mem_image.mpr ⟨a, ha, rfl⟩)

/-- **Source:** Jech, Chapter 4, monotonicity of derivative iteration,
p. 40. **Statement:** Increasing the ordinal index can only shrink the set.
**Proof:** Split non-strict ordinal comparison into equality or membership.
**Formalization:** The order on internal ordinals is set inclusion. -/
theorem descendingIterate_antitone {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) {a b : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hab : a ⊆ˢ b) :
    descendingIterate X A G b ⊆ˢ descendingIterate X A G a := by
  rcases (ha.subset_iff hb).mp hab with rfl | hab
  · exact Subset.refl _
  · exact descendingIterate_mem_antitone hA hG hb a hab

/-- **Source:** Jech, Chapter 4, derivative iteration remains in the
original closed set, p. 40. **Statement:** Every stage is contained in A.
**Proof:** Compare its index with the zero ordinal.
**Formalization:** This holds for arbitrary contracting rules. -/
theorem descendingIterate_subset_initial {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) {a : V} (ha : IsOrdinal a) :
    descendingIterate X A G a ⊆ˢ A := by
  have h := descendingIterate_antitone hA hG ordinal_empty ha (empty_subset a)
  rw [descendingIterate_zero] at h
  exact h

/-!
## Equality at one step is permanent

If two consecutive stages agree, the earlier one is fixed by $G$.
Every later successor therefore leaves it unchanged. At a later limit,
all stages after the fixed stage equal it and all earlier stages contain
it, so the intersection equals it too. A **stabilizing stage** is thus
not merely a repeated value: it begins a constant tail of the entire
ordinal construction.

<details class="proof" markdown="1">
<summary>Proof that stabilization persists</summary>

Induct on the later index. The successor case uses the fixed-point
equation. At a limit, decreasingness gives containment in the proposed
fixed set. For the reverse containment, compare each earlier index with
the fixed stage. Before that stage, decreasingness supplies the required
containment; from that stage onward, the induction hypothesis supplies
equality.

</details>
-/

/-- **Source:** Jech, Chapter 4, permanence of stabilization in Theorem 4.6,
p. 40. **Statement:** Equality of consecutive stages makes every later
ordinal stage equal to them. **Proof:** Transfinite induction handles
successors by the fixed-point equation and limits by index comparison.
**Formalization:** No monotonicity of the removal operator is assumed. -/
theorem descendingIterate_stable {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) {a : V} (ha : IsOrdinal a)
    (hfix : descendingIterate X A G a = descendingIterate X A G (vsucc a)) :
    ∀ b, IsOrdinal b → a ⊆ˢ b →
      descendingIterate X A G b = descendingIterate X A G a := by
  classical
  apply transfinite_induction
  · intro hsub
    have he : a = empty := Subset.antisymm hsub (empty_subset a)
    rw [he]
  · intro b hb ih hsub
    by_cases he : a = vsucc b
    · rw [he]
    have ham := ha.mem_of_subset_of_ne hb.succ hsub he
    have hab : a ⊆ˢ b := by
      rcases mem_vsucc.mp ham with hab | hab
      · exact hb.subset_of_mem hab
      · exact hab ▸ Subset.refl b
    rw [descendingIterate_succ X A G hb, ih hab,
      ← descendingIterate_succ X A G ha, ← hfix]
  · intro b hb hne ih hsub
    apply Subset.antisymm (descendingIterate_antitone hA hG ha hb.1 hsub)
    rw [descendingIterate_limit X A G hb hne]
    intro x hx
    refine mem_familyInter.mpr ⟨descendingIterate_subset hA hG ha x hx, ?_⟩
    intro C hC
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
    rcases ha.subset_total (hb.1.mem hc) with hac | hca
    · exact (ih c hc hac).symm ▸ hx
    · exact descendingIterate_antitone hA hG (hb.1.mem hc) ha hca x hx

/-- **Source:** Jech, Chapter 4, set-sized portions of the transfinite
derivative sequence, pp. 40–41. **Definition:** The history through an
ordinal bound is the graph of the earlier descending stages.
**Rationale:** Makes the class-assignment notation into an actual internal
sequence whenever a set domain is specified. **Formalization:** Uses the
original graph construction by Replacement. -/
noncomputable def descendingSequence (X A : V) (G : V → V) (a : V) : V :=
  graph a (descendingIterate X A G)

/-- **Source:** Jech, Chapter 4, internal derivative histories, p. 40.
**Statement:** Every ordinal-bounded history is a function into the power
set of the carrier. **Proof:** Every earlier stage is a carrier subset.
**Formalization:** Exhibits an internal function with the exact ordinal
domain, rather than only an external assignment. -/
theorem descendingSequence_isFunctionFrom {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) {a : V} (ha : IsOrdinal a) :
    IsFunctionFrom (descendingSequence X A G a) a (power X) := by
  apply graph_isFunctionFrom
  intro b hb
  exact mem_power.mpr (descendingIterate_subset hA hG (ha.mem hb))

/-- **Source:** Jech, Chapter 4, evaluation of the derivative sequence,
p. 40. **Statement:** Evaluating the internal history gives its indicated
stage. **Proof:** Apply graph evaluation on the domain.
**Formalization:** Domain membership is explicit. -/
theorem descendingSequence_value (X A : V) (G : V → V) {a b : V}
    (hb : b ∈ˢ a) :
    value (descendingSequence X A G a) b = descendingIterate X A G b :=
  value_graph_on _ _ hb

/-- **Source:** Jech, Chapter 4, internal limit-stage intersection,
p. 40. **Statement:** A positive limit stage is the intersection of the
range of its actual earlier history. **Proof:** Rewrite the history range
as the replacement image. **Formalization:** This is the set-coded version
of the class-assignment limit equation. -/
theorem descendingIterate_limit_sequence (X A : V) (G : V → V) {a : V}
    (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    descendingIterate X A G a = familyInter X (ran (descendingSequence X A G a)) := by
  rw [descendingSequence, ran_graph_eq_image, descendingIterate_limit X A G ha hne]

/-!
## Why countably many labels force a countable stopping stage

A useful form of the stabilization argument concerns **labels for
strict steps**. Suppose every unequal consecutive pair has an available
label from an at most countable set, and the same label cannot serve two
different steps. Fix one injection of the label set into $\omega$.
At each strict step choose the least natural-number code of an available
label. This is a canonical choice from a well-order, not an appeal to a
choice function on an arbitrary family.

If every step below $\operatorname{Hartogs}(\omega)$ were strict,
these least codes would give an internal injection of
$\operatorname{Hartogs}(\omega)$ into $\omega$, contradicting its
definition. Consequently some stage below this ordinal is fixed. Every
such stage is itself at most countable, because the members of
$\operatorname{Hartogs}(\omega)$ are exactly the ordinals admitting
injections into $\omega$.

For a contracting iteration on an at most countable carrier, labels
are simply removed elements. An element removed at one step cannot
reappear later. The closed-set application will instead use members of
a countable open basis, so the carrier itself need not be countable.

<details class="proof" markdown="1">
<summary>Proof of the countable-label principle</summary>

Assume there is no fixed stage below the Hartogs ordinal. For each index
let its code be the least natural number assigned to one of that step's
available labels. Existence follows from the assumed strictness.
If two codes agree, the chosen labels agree because the fixed coding
map is injective. Ordinal comparison then contradicts the hypothesis
that an earlier and a later step cannot share a label. Replacement
forms the graph of the code assignment, so this is an actual forbidden
injection, not merely an informal cardinal comparison.

For removed-element labels, a point removed after stage $\alpha$ is
absent from every stage at or after $\alpha+1$. Thus it cannot also
label any later removal. Contractivity makes an unequal consecutive
pair have an inhabited difference, completing the specialization.

</details>
-/

/-- **Source:** Jech, Chapter 4, countable stabilization argument in
Theorem 4.6 and its tree analogue, pp. 40–44.
**Statement:** If strict consecutive stages have labels in an at most
countable set and distinct stages cannot share a label, some stage below
Hartogs of omega is fixed. **Proof:** Least label codes would otherwise
inject the Hartogs ordinal into omega. **Formalization:** The injection
is an internal graph and all selections are least ordinal witnesses. -/
theorem countable_labels_stabilize (F : V → V) {L : V}
    (hL : AtMostCountable L) (Q : V → V → Prop)
    (hlabel : ∀ a, IsOrdinal a → F a ≠ F (vsucc a) →
      ∃ l, l ∈ˢ L ∧ Q a l)
    (hseparate : ∀ a b, IsOrdinal a → IsOrdinal b → a ∈ˢ b →
      ∀ l, l ∈ˢ L → Q a l → ¬ Q b l) :
    ∃ a, a ∈ˢ hartogs (omega : V) ∧ F a = F (vsucc a) := by
  classical
  apply Classical.byContradiction
  intro hnone
  obtain ⟨q, hq⟩ := hL.cardinalLE
  let P := fun a n => ∃ l, l ∈ˢ L ∧ Q a l ∧ value q l = n
  let code := fun a => ordinalLeast omega (P a)
  have hspec : ∀ a, a ∈ˢ hartogs (omega : V) →
      code a ∈ˢ omega ∧ ∃ l, l ∈ˢ L ∧ Q a l ∧ value q l = code a := by
    intro a ha
    have hne : F a ≠ F (vsucc a) := fun he => hnone ⟨a, ha, he⟩
    obtain ⟨l, hl, hQl⟩ := hlabel a ((hartogs_ordinal omega).mem ha) hne
    have hs := ordinalLeast_spec ordinal_omega (P a)
      ⟨value q l, function_value_mem hq.1 hl, l, hl, hQl, rfl⟩
    exact ⟨hs.1, hs.2.1⟩
  apply hartogs_not_cardinalLE (omega : V)
  refine ⟨graph (hartogs omega) code, graph_isInjectionFrom (fun a ha => (hspec a ha).1) ?_⟩
  intro a b ha hb he
  obtain ⟨l, hl, hQa, hcl⟩ := (hspec a ha).2
  obtain ⟨m, hm, hQb, hcm⟩ := (hspec b hb).2
  have hlm : l = m := hq.value_injective hl hm (hcl.trans (he.trans hcm.symm))
  subst m
  have hoa := (hartogs_ordinal omega).mem ha
  have hob := (hartogs_ordinal omega).mem hb
  rcases hoa.trichotomy hob with hab | heq | hba
  · exact (hseparate a b hoa hob hab l hl hQa hQb).elim
  · exact heq
  · exact (hseparate b a hob hoa hba l hl hQb hQa).elim

/-- **Source:** Jech, Chapter 4, countable tree-derivative stabilization,
pp. 43–44. **Statement:** A contracting iteration on an at most countable
carrier reaches a fixed stage below Hartogs of omega.
**Proof:** Label each strict step by one of its removed elements and apply
the least-code principle. **Formalization:** Avoids countable Choice and
does not assume the initial subset itself is enumerated. -/
theorem descendingIterate_countable_stabilizes {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) (hX : AtMostCountable X) :
    ∃ a, a ∈ˢ hartogs (omega : V) ∧
      descendingIterate X A G a = descendingIterate X A G (vsucc a) := by
  classical
  let F := descendingIterate X A G
  apply countable_labels_stabilize F hX
    (fun a x => x ∈ˢ F a ∧ ¬ x ∈ˢ F (vsucc a))
  · intro a ha hne
    have hs : F (vsucc a) ⊆ˢ F a :=
      descendingIterate_mem_antitone hA hG ha.succ a (self_mem_vsucc a)
    have hex : ∃ x, x ∈ˢ F a ∧ ¬ x ∈ˢ F (vsucc a) := by
      apply Classical.byContradiction
      intro hn
      apply hne
      apply Subset.antisymm _ hs
      intro x hx
      exact Classical.byContradiction (fun hnx => hn ⟨x, hx, hnx⟩)
    obtain ⟨x, hx, hnx⟩ := hex
    exact ⟨x, descendingIterate_subset hA hG ha x hx, hx, hnx⟩
  · intro a b ha hb hab x _ hx hy
    have hsub := descendingIterate_antitone hA hG ha.succ hb (hb.succ_subset_iff.mpr hab)
    exact hx.2 (hsub x hy.1)

/-- **Source:** Jech, Chapter 4, countability of the stabilization index,
pp. 40–44. **Statement:** The fixed stage can be chosen to be an at most
countable ordinal, and every later stage then equals it.
**Proof:** Combine Hartogs membership with permanent stabilization.
**Formalization:** This gives an ordinal witness and its entire constant
tail, rather than a mere cardinal bound on the number of changes. -/
theorem descendingIterate_countable_stable_tail {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) (hX : AtMostCountable X) :
    ∃ a, IsOrdinal a ∧ AtMostCountable a ∧
      descendingIterate X A G a = descendingIterate X A G (vsucc a) ∧
      ∀ b, IsOrdinal b → a ⊆ˢ b →
        descendingIterate X A G b = descendingIterate X A G a := by
  obtain ⟨a, ha, hfix⟩ := descendingIterate_countable_stabilizes hA hG hX
  have hs := mem_hartogs_iff.mp ha
  exact ⟨a, hs.1, atMostCountable_iff_cardinalLE_omega.mpr hs.2, hfix,
    descendingIterate_stable hA hG hs.1 hfix⟩

/-!
## Each lost element disappears at a successor step

An element present at the start but absent at a later stage is removed
at one and only one successor step before that stage. It cannot first
disappear at a limit: absence from the intersection already means
absence at an earlier stage. Uniqueness follows because later stages
are contained in every earlier successor. This observation is useful
when labeling all removed points, rather than labeling only the stages
at which some removal occurs.

<details class="proof" markdown="1">
<summary>Proof of existence and uniqueness of the removal step</summary>

Induct on the stage at which the element is known to be absent. At a
successor, either the element was still present immediately before it,
or it was already absent and the induction hypothesis applies. At a
limit, failure of intersection membership supplies an earlier absent
stage, to which the induction hypothesis applies. For uniqueness,
compare two alleged removal indices. If one is smaller, the set at
the larger index is contained in the successor of the smaller one,
contradicting the claimed removal there.

</details>
-/

/-- **Source:** Jech, Chapter 4, unique isolated-point removal stage in
the Cantor–Bendixson proof, p. 41. **Statement:** Every element lost before
an ordinal stage is removed at some earlier successor step.
**Proof:** Transfinite induction rules out a first disappearance at a
limit intersection. **Formalization:** Proved for the general contracting
iteration so it also applies to tree-node removal. -/
theorem descendingIterate_removed_at {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) {b : V} (hb : IsOrdinal b) :
    ∀ x, x ∈ˢ A → ¬ x ∈ˢ descendingIterate X A G b →
      ∃ a, a ∈ˢ b ∧ x ∈ˢ descendingIterate X A G a ∧
        ¬ x ∈ˢ descendingIterate X A G (vsucc a) := by
  classical
  apply transfinite_induction (fun b =>
    ∀ x, x ∈ˢ A → ¬ x ∈ˢ descendingIterate X A G b →
      ∃ a, a ∈ˢ b ∧ x ∈ˢ descendingIterate X A G a ∧
        ¬ x ∈ˢ descendingIterate X A G (vsucc a)) _ _ _ b hb
  · intro x hx hn
    exact (hn ((descendingIterate_zero X A G).symm ▸ hx)).elim
  · intro c _ ih x hx hn
    by_cases hxc : x ∈ˢ descendingIterate X A G c
    · exact ⟨c, self_mem_vsucc c, hxc, hn⟩
    · obtain ⟨a, ha, hxa, hna⟩ := ih x hx hxc
      exact ⟨a, mem_vsucc.mpr (Or.inl ha), hxa, hna⟩
  · intro c hc hne ih x hx hn
    have hex : ∃ d, d ∈ˢ c ∧ ¬ x ∈ˢ descendingIterate X A G d := by
      apply Classical.byContradiction
      intro hnone
      apply hn
      rw [descendingIterate_limit X A G hc hne]
      refine mem_familyInter.mpr ⟨hA x hx, ?_⟩
      intro B hB
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hB
      exact Classical.byContradiction (fun hnd => hnone ⟨d, hd, hnd⟩)
    obtain ⟨d, hd, hnd⟩ := hex
    obtain ⟨a, ha, hxa, hna⟩ := ih d hd x hx hnd
    exact ⟨a, hc.1.transitive d a hd ha, hxa, hna⟩

/-- **Source:** Jech, Chapter 4, uniqueness of a point's removal stage,
p. 41. **Statement:** An element cannot be removed at two different
ordinal steps. **Proof:** Compare the indices and use decreasingness
past the earlier successor. **Formalization:** This excludes any hidden
choice of a removal stage in the later point-coding argument. -/
theorem descendingIterate_removal_unique {X A : V} {G : V → V}
    (hA : A ⊆ˢ X) (hG : IsContractingOn G X) {a b x : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hxa : x ∈ˢ descendingIterate X A G a)
    (hna : ¬ x ∈ˢ descendingIterate X A G (vsucc a))
    (hxb : x ∈ˢ descendingIterate X A G b)
    (hnb : ¬ x ∈ˢ descendingIterate X A G (vsucc b)) : a = b := by
  rcases ha.trichotomy hb with hab | he | hba
  · exact (hna (descendingIterate_antitone hA hG ha.succ hb
      (hb.succ_subset_iff.mpr hab) x hxb)).elim
  · exact he
  · exact (hnb (descendingIterate_antitone hA hG hb.succ ha
      (ha.succ_subset_iff.mpr hba) x hxa)).elim

end Jech.Chapter04
