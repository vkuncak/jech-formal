import Jech.Chapter08.Stationary

/-!
# Closure points and escaping bounded fibres

## Exercise 8.2: closure under a function

**Statement.** If $f:\kappa\to\kappa$ and $\kappa$ is
regular and uncountable, then

$$\{\alpha<\kappa:(\forall\xi<\alpha)\ f(\xi)<\alpha\}$$

is closed unbounded.

A closure point need not be a fixed point. It says that inputs
already below a boundary have outputs below that same boundary.
The function itself need not be increasing or continuous.

<details class="proof" markdown="1">
<summary>Solution</summary>

From $x<\kappa$, take the supremum of the values at all inputs
through $x$, and move above both that supremum and $x$.
Regularity bounds this step below $\kappa$. Repeat countably
many times. If an input is below the final supremum, it is below
some iteration term, so its output is bounded by the next step
and is still below the final supremum. This gives a closure point
above any initial bound.

For closedness, let $\alpha$ be a positive limit point of
closure points and fix $i<\alpha$. Find a closure point
$\beta$ with $i<\beta<\alpha$. Then
$f(i)<\beta<\alpha$, which is the required closure test.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, Exercise 8.2, p.103.
**Definition:** The closure-point set consists of positions below which all earlier function values remain.
**Rationale:** Records closure of the initial segment rather than equality with its endpoint.
**Formalization:** Uses bounded Separation over the existing internal function's values. -/
noncomputable def closurePoints (k f : V) : V :=
  sep k (fun a => ∀ i, i ∈ˢ a → value f i ∈ˢ a)

/-- **Source:** Jech, Chapter 8, Exercise 8.2, p.103.
**Statement:** Closure-point membership is the ambient bound and closure of every earlier input's value.
**Proof:** Expand Separation.
**Formalization:** Zero is a vacuous closure point when it lies below the ambient bound. -/
theorem mem_closurePoints {k f a : V} :
    a ∈ˢ closurePoints k f ↔ a ∈ˢ k ∧ ∀ i, i ∈ˢ a → value f i ∈ˢ a := mem_sep

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | h
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc h

/-- **Source:** Jech, Chapter 8, closedness in Exercise 8.2, p.103.
**Statement:** The closure-point set of any assignment of graph values is closed in an ordinal.
**Proof:** A higher closure point below a limit point bounds any prescribed earlier value.
**Formalization:** This part does not require regularity, uncountability, or a function-domain hypothesis. -/
theorem closurePoints_closed {k f : V} (hk : IsOrdinal k) :
    IsClosedIn k (closurePoints k f) := by
  refine ⟨sep_subset, ?_⟩
  intro a ha hp
  refine mem_closurePoints.mpr ⟨ha, ?_⟩
  intro i hi
  obtain ⟨b, hb, hba, hib⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp i hi
  exact (hk.mem ha).transitive _ _ hba ((mem_closurePoints.mp hb).2 i hib)

/-- **Source:** Jech, Chapter 8, Exercise 8.2, p.103.
**Statement:** The closure points of an internal self-function on a regular uncountable cardinal form a club.
**Proof:** Repeatedly bound the image of the current successor segment; the bounded omega-iteration supremum is closed under every earlier value.
**Formalization:** All initial images and the iteration are actual internal graphs, with no Choice premise. -/
theorem closurePoints_isClub {k f : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hf : IsFunctionFrom f k k) : IsClub k (closurePoints k f) := by
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  refine ⟨closurePoints_closed hk.1.ordinal,
    (cofinalSubset_iff_above hk.1.ordinal sep_subset).mpr ?_⟩
  intro a ha
  let t := fun x => graph (vsucc x) (value f)
  have ht : ∀ x, x ∈ˢ k → IsFunctionFrom (t x) (vsucc x) k := by
    intro x hx
    exact graph_isFunctionFrom (fun i hi => function_value_mem hf
      (hk.1.ordinal.transitive _ _ (hkl.succ_mem hx) hi))
  have hb : ∀ x, x ∈ˢ k → sequenceSup (t x) ∈ˢ k := by
    intro x hx
    exact (small_domain_bounded hkl (ne_empty_of_mem hu)
      (hk.2.2.symm ▸ hkl.succ_mem hx) (ht x hx)).2
  let H := fun x => vsucc (ordinalMax x (sequenceSup (t x)))
  have hH : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ x ∈ˢ H x := by
    intro x hx
    have hxO := hk.1.ordinal.mem hx
    have hbO := hk.1.ordinal.mem (hb x hx)
    have hm := ordinal_max hxO hbO
    have hmk := (ordinalMax_mem_iff hxO hbO hk.1.ordinal).mpr ⟨hx, hb x hx⟩
    refine ⟨hkl.succ_mem hmk, ?_⟩
    rcases (hxO.subset_iff hm).mp (subset_binUnion_left x (sequenceSup (t x))) with he | h
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl h)
  have hs := omegaIteration_bounded_limit hk hu ha H hH
  have hseq := omegaIteration_sequence H a
  refine ⟨sequenceSup (omegaIteration H a), mem_closurePoints.mpr ⟨hs.2.2.1, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨n, hn, hin⟩ := (mem_sequenceSup hseq.2.1).mp hi
    have hnω := hseq.2.2 ▸ hn
    have hnk := function_value_mem hs.1 hnω
    have hik := hk.1.ordinal.transitive _ _ hnk hin
    have hiSucc := mem_vsucc.mpr (Or.inl hin)
    have hsub := value_subset_sequenceSup (ht _ hnk).1 ((ht _ hnk).2.1.symm ▸ hiSucc)
    change value (graph (vsucc (value (omegaIteration H a) n)) (value f)) i ⊆ˢ
      sequenceSup (t (value (omegaIteration H a) n)) at hsub
    rw [value_graph_on _ _ hiSucc] at hsub
    have hnext : H (value (omegaIteration H a) n) ∈ˢ sequenceSup (omegaIteration H a) := by
      have h := hs.2.2.2 (vsucc n) (vsucc_mem_omega hnω)
      rwa [omegaIteration_succ H a hnω] at h
    apply ordinal_le_lt_mem (hk.1.ordinal.mem (function_value_mem hf hik))
      (hk.1.ordinal.mem (hH _ hnk).1) hs.2.1.1.1 ?_ hnext
    exact Subset.trans hsub (Subset.trans (subset_binUnion_right _ _)
      (fun z hz => mem_vsucc.mpr (Or.inl hz)))
  · have h := hs.2.2.2 empty empty_mem_omega
    rwa [omegaIteration_zero] at h

/-!
## Exercise 8.4: a regressive witness to nonstationarity

**Statement.** If $X\subseteq\kappa$ is nonstationary, there
is a regressive function $f$ on $X$ such that

$$\{\alpha\in X:f(\alpha)\leq\gamma\}$$

is bounded for every $\gamma<\kappa$.

The conclusion describes an especially strong failure of the
stationary pressing-down property. Not only does no one fibre
remain stationary; even all fibres with values up to any fixed
bound together form a bounded set.

<details class="proof" markdown="1">
<summary>Solution</summary>

Take a club $C$ avoiding $X$ and put
$f(\alpha)=\sup(C\cap\alpha)$. This supremum is at most
$\alpha$. If it equalled a positive $\alpha\in X$, then
$\alpha$ would be a limit point of $C$ and would belong to
$C$, a contradiction. Thus the function is regressive, with the
usual exception at zero.

Fix $\gamma<\kappa$ and take $c\in C$ above $\gamma$.
If $c<\alpha$, then $c\leq\sup(C\cap\alpha)=f(\alpha)$,
so $f(\alpha)\leq\gamma$ is impossible. All the indicated
arguments are therefore at most $c$. This gives a bound below
$\kappa$. The proof uses one avoiding club and its canonical
next points; it needs no simultaneous choice.

</details>
-/

/-- **Source:** Jech, Chapter 8, hint for Exercise 8.4, p.103.
**Definition:** The predecessor value of a set C at a is the supremum of C below a.
**Rationale:** A point outside a closed set cannot be its own positive accumulation supremum.
**Formalization:** Uses the actual internal intersection and union. -/
noncomputable def clubPredecessor (C a : V) : V := sUnion (inter C a)

/-- **Source:** Jech, Chapter 8, regressive construction in Exercise 8.4, p.103.
**Statement:** The predecessor value at an ordinal is an ordinal contained in that ordinal.
**Proof:** It is a union of smaller ordinals, each included in the target.
**Formalization:** This preliminary fact does not require closedness of C. -/
theorem clubPredecessor_ordinal_subset {C a : V} (ha : IsOrdinal a) :
    IsOrdinal (clubPredecessor C a) ∧ clubPredecessor C a ⊆ˢ a := by
  exact ⟨ordinal_union (fun x hx => ha.mem (mem_inter.mp hx).2),
    union_subset_iff.mpr (fun x hx => ha.subset_of_mem (mem_inter.mp hx).2)⟩

/-- **Source:** Jech, Chapter 8, strictness in Exercise 8.4, p.103.
**Statement:** At a positive point outside a closed subset, the predecessor supremum is strictly smaller than the point.
**Proof:** Equality would make every predecessor lie below a member of the closed set still below the point, making it a positive limit point and forcing membership.
**Formalization:** Proves the limit-ordinal condition rather than assuming it from the displayed supremum equation. -/
theorem IsClosedIn.clubPredecessor_lt {k C a : V} (hC : IsClosedIn k C)
    (hk : IsOrdinal k) (ha : a ∈ˢ k) (han : a ≠ empty) (haC : ¬ a ∈ˢ C) :
    clubPredecessor C a ∈ˢ a := by
  have hao := hk.mem ha
  have hp := clubPredecessor_ordinal_subset (C := C) hao
  apply hp.1.mem_of_subset_of_ne hao hp.2
  intro he
  have hb : ∀ i, i ∈ˢ a → ∃ y, y ∈ˢ C ∧ y ∈ˢ a ∧ i ∈ˢ y := by
    intro i hi
    obtain ⟨y, hy, hiy⟩ := mem_sUnion.mp (he.symm ▸ hi)
    exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2, hiy⟩
  have hl : IsLimitOrdinal a := hao.limit_iff_succ_closed.mpr (by
    intro i hi
    obtain ⟨y, _, hya, hiy⟩ := hb i hi
    have hiO := hao.mem hi
    have hyO := hao.mem hya
    exact ordinal_le_lt_mem hiO.succ hyO hao (hyO.succ_subset_iff.mpr hiy) hya)
  exact haC (hC.mem_of_limitPoint a ha ((isLimitPoint_iff_above hl han).mpr hb))

/-- **Source:** Jech, Chapter 8, Exercise 8.4, p.103.
**Statement:** A nonstationary subset of a regular uncountable cardinal has an internal regressive function whose inverse images of all bounded initial value segments are bounded.
**Proof:** Use the supremum of an avoiding club below each argument. A club point above a proposed value bound also bounds all its inverse-image arguments.
**Formalization:** The value comparison is ordinal inclusion, so it includes equality exactly as in the exercise; the function is the actual graph on X. -/
theorem exercise_8_4 {k X : V} (hk : IsRegularCardinal k)
    (hX : X ⊆ˢ k) (hn : ¬ IsStationary k X) :
    ∃ f, IsRegressiveOn f X ∧ ∀ g, g ∈ˢ k →
      IsBoundedSubset (sep X (fun a => value f a ⊆ˢ g)) k := by
  classical
  obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub hX).mp hn
  let f := graph X (clubPredecessor C)
  have hfv : ∀ a, a ∈ˢ X → value f a = clubPredecessor C a :=
    fun a ha => value_graph_on X _ ha
  have hreg : IsRegressiveOn f X := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [hfv a ha]
      exact (clubPredecessor_ordinal_subset (hk.1.ordinal.mem (hX a ha))).1
    · intro a ha han
      rw [hfv a ha]
      exact hC.toIsClosedIn.clubPredecessor_lt hk.1.ordinal (hX a ha) han (hav a ha)
  refine ⟨f, hreg, ?_⟩
  intro g hg
  let Y := sep X (fun a => value f a ⊆ˢ g)
  let d := nextIn k C g
  have hd := nextIn_spec hk.1.ordinal hC.unbounded hg
  have hdO := hk.1.ordinal.mem hd.1
  have hgO := hk.1.ordinal.mem hg
  have hY : Y ⊆ˢ k := Subset.trans sep_subset hX
  have hbound : Y ⊆ˢ vsucc d := by
    intro a ha
    have haX := (mem_sep.mp ha).1
    have hval := (mem_sep.mp ha).2
    rw [hfv a haX] at hval
    have haO := hk.1.ordinal.mem (hX a haX)
    rcases haO.trichotomy hdO with had | he | hda
    · exact mem_vsucc.mpr (Or.inl had)
    · exact mem_vsucc.mpr (Or.inr he)
    · have hdsub : d ⊆ˢ clubPredecessor C a := by
        intro z hz
        exact mem_sUnion.mpr ⟨d, mem_inter.mpr ⟨hd.2.1, hda⟩, hz⟩
      exact (hgO.not_mem_self (hval g (hdsub g hd.2.2))).elim
  have hsupO := ordinal_union (fun a ha => hk.1.ordinal.mem (hY a ha))
  have hsupBound : sUnion Y ⊆ˢ vsucc d := union_subset_iff.mpr
    (fun a ha => hdO.succ.subset_of_mem (hbound a ha))
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  exact ⟨hY, ordinal_le_lt_mem hsupO hdO.succ hk.1.ordinal hsupBound (hlim.succ_mem hd.1)⟩

end Jech.Chapter08
