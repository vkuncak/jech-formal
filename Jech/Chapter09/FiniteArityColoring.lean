import Jech.Chapter09.PartitionRelations
import Jech.Chapter03.OrdinalSelections

/-!
# One homogeneous set for every finite arity?

Ramsey's theorem permits the homogeneous set to depend on the fixed arity
$n$. A simultaneous conclusion would ask for one infinite set that works
for every $n$ at once. Even when there are only two colors, this stronger
assertion fails on $\omega$.

## Exercise 9.13: the simultaneous relation fails on omega

**Statement.** Prove

$$\omega\not\longrightarrow(\omega)^{<\omega}.$$

Color a finite subset $X$ by whether its own size belongs to it:

$$F(X)=\begin{cases}1,&|X|\in X,\\0,&|X|\notin X.\end{cases}$$

For example, a three-element set containing the natural number $3$
receives color one, while a three-element set omitting $3$ receives color
zero. The comparison is meaningful because both the elements of $X$
and its finite size are the natural ordinals already constructed in $V$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $H\subseteq\omega$ be infinite. Choose a *positive* natural
$n\in H$; excluding zero removes only one point. Write $n=m+1$.
There are $n$-element subsets of $H\setminus\{n\}$, and each has
color zero. There are also $m$-element subsets of that same infinite
remainder. Adjoin $n$ to one of them. The resulting set has size $n$,
contains $n$, and therefore has color one.

Thus $F$ is not constant on $[H]^n$ for this particular positive
$n$. Since the argument applies to every infinite $H$, no one set
can be homogeneous in every finite arity. Positivity matters in the
hint: arity zero has only the empty configuration and cannot witness
failure of homogeneity.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, finite size in the coloring of Exercise 9.13, p.122.
**Definition:** The finite subset size is the least natural ordinal admitting a counting bijection onto the set.
**Rationale:** Finite counting is unique, so the least successful description picks the actual size.
**Formalization:** This definition uses ordinal leastness and internal bijections, without the AC-dependent cardinality wrapper. -/
noncomputable def finiteSubsetSize (X : V) : V :=
  ordinalLeast omega (fun n => HasSize X n)

/-- **Source:** Jech, Chapter 9, well-defined size in Exercise 9.13, p.122.
**Statement:** The canonical size of a finite set is a natural ordinal that counts it.
**Proof:** The finite-set hypothesis supplies an inhabited counting predicate on omega.
**Formalization:** Behavior on infinite sets is immaterial to the coloring domain. -/
theorem finiteSubsetSize_spec {X : V} (hX : FiniteSet X) :
    finiteSubsetSize X ∈ˢ (omega : V) ∧ HasSize X (finiteSubsetSize X) := by
  have h := ordinalLeast_spec ordinal_omega (fun n => HasSize X n) hX
  exact ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 9, evaluating the size-based coloring, p.122.
**Statement:** A natural n-element counting identifies the canonical finite size with n.
**Proof:** Both natural sizes count the same set, so finite-size uniqueness applies.
**Formalization:** Only the supplied counting witness is used. -/
theorem finiteSubsetSize_eq {X n : V} (hn : n ∈ˢ (omega : V)) (hX : HasSize X n) :
    finiteSubsetSize X = n := by
  have h := finiteSubsetSize_spec ⟨n, hn, hX⟩
  exact hasSize_unique h.1 hn h.2 hX

/-- **Source:** Jech, Chapter 9, Exercise 9.13, p.122.
**Definition:** The size-membership coloring is one when a finite subset contains its size and zero otherwise.
**Rationale:** Different arities ask about different distinguished natural points.
**Formalization:** This is an actual graph on the full internal finite-subset family. -/
noncomputable def sizeMembershipColoring (A : V) : V :=
  graph (finiteSubsets A) (fun X => characteristicValue X (finiteSubsetSize X))

/-- **Source:** Jech, Chapter 9, typing of the countercoloring in Exercise 9.13, p.122.
**Statement:** The size-membership coloring maps every finite subset to one of the two internal binary colors.
**Proof:** Its characteristic value is zero or one according to the tested membership.
**Formalization:** The finite-family graph has the exact required domain. -/
theorem sizeMembershipColoring_function (A : V) :
    IsFunctionFrom (sizeMembershipColoring A) (finiteSubsets A) (vsucc (vsucc empty)) := by
  apply graph_isFunctionFrom
  intro X _
  classical
  unfold characteristicValue
  by_cases h : finiteSubsetSize X ∈ˢ X
  · rw [ite_eq_left h]
    exact mem_two_iff.mpr (Or.inr rfl)
  · rw [ite_eq_right h]
    exact mem_two_iff.mpr (Or.inl rfl)

/-- **Source:** Jech, Chapter 9, color-one calculation in Exercise 9.13, p.122.
**Statement:** An n-element subset containing n receives color one.
**Proof:** Its canonical size equals n, so the characteristic test succeeds.
**Formalization:** The configuration is also proved to lie in the full finite-subset graph domain. -/
theorem sizeMembershipColoring_one {A X n : V} (hn : n ∈ˢ (omega : V))
    (hX : X ∈ˢ subsetsOfSize A n) (hnX : n ∈ˢ X) :
    value (sizeMembershipColoring A) X = vsucc empty := by
  classical
  obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
  unfold sizeMembershipColoring
  rw [value_graph_on _ _ (mem_finiteSubsets.mpr ⟨hXA, n, hn, hsize⟩),
    finiteSubsetSize_eq hn hsize]
  exact ite_eq_left hnX

/-- **Source:** Jech, Chapter 9, color-zero calculation in Exercise 9.13, p.122.
**Statement:** An n-element subset omitting n receives color zero.
**Proof:** Its canonical size equals n, so the characteristic test fails.
**Formalization:** The conclusion concerns the value of the actual internal graph. -/
theorem sizeMembershipColoring_zero {A X n : V} (hn : n ∈ˢ (omega : V))
    (hX : X ∈ˢ subsetsOfSize A n) (hnX : ¬ n ∈ˢ X) :
    value (sizeMembershipColoring A) X = empty := by
  classical
  obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
  unfold sizeMembershipColoring
  rw [value_graph_on _ _ (mem_finiteSubsets.mpr ⟨hXA, n, hn, hsize⟩),
    finiteSubsetSize_eq hn hsize]
  exact ite_eq_right hnX

/-- **Source:** Jech, Chapter 9, obstruction in Exercise 9.13, p.122.
**Statement:** Every infinite subset of omega fails homogeneity for the size-membership coloring at some positive arity belonging to that subset.
**Proof:** At a positive n in the subset, construct an n-subset omitting n and an n-subset obtained by adjoining n to an (n-1)-subset.
**Formalization:** The finite-configuration existence and deletion results avoid every countable Choice assumption. -/
theorem sizeMembershipColoring_no_simultaneous {H : V}
    (hHω : H ⊆ˢ (omega : V)) (hH : InfiniteSet H) :
    ∃ n, n ∈ˢ H ∧ n ≠ empty ∧ ¬ IsHomogeneousOn (sizeMembershipColoring omega) H n := by
  have hpositive : ∃ n, n ∈ˢ diff H (sing empty) := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact infinite_diff_finite hH (finiteSet_singleton empty) (he.symm ▸ empty_finiteSet)
  obtain ⟨n, hn⟩ := hpositive
  have hnH := (mem_diff.mp hn).1
  have hn0 : n ≠ empty := fun he => (mem_diff.mp hn).2 (mem_sing.mpr he)
  have hnω := hHω n hnH
  obtain ⟨m, hm, hnm⟩ := natural_is_successor hnω hn0
  have hrem : InfiniteSet (diff H (sing n)) := infinite_diff_finite hH (finiteSet_singleton n)
  obtain ⟨X, hX⟩ := subsetsOfSize_nonempty_of_infinite hrem hnω
  obtain ⟨Y, hY⟩ := subsetsOfSize_nonempty_of_infinite hrem hm
  have hXH : X ∈ˢ subsetsOfSize H n :=
    subsetsOfSize_mono (fun _ h => (mem_diff.mp h).1) X hX
  have hXω := subsetsOfSize_mono hHω X hXH
  have hnX : ¬ n ∈ˢ X := fun hnX =>
    (mem_diff.mp ((mem_subsetsOfSize.mp hX).1 n hnX)).2 (mem_sing.mpr rfl)
  have hYsub := (mem_subsetsOfSize.mp hY).1
  have hnY : ¬ n ∈ˢ Y := fun hnY => (mem_diff.mp (hYsub n hnY)).2 (mem_sing.mpr rfl)
  let Z := binUnion Y (sing n)
  have hZsize : HasSize Z n := hnm.symm ▸ hasSize_adjoin (mem_subsetsOfSize.mp hY).2 hm hnY
  have hZH : Z ∈ˢ subsetsOfSize H n := by
    refine mem_subsetsOfSize.mpr ⟨?_, hZsize⟩
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact (mem_diff.mp (hYsub x hx)).1
    · exact (mem_sing.mp hx).symm ▸ hnH
  have hnZ : n ∈ˢ Z := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  refine ⟨n, hnH, hn0, ?_⟩
  intro hhom
  have he := hhom X hXH Z hZH
  rw [sizeMembershipColoring_zero hnω hXω hnX,
    sizeMembershipColoring_one hnω (subsetsOfSize_mono hHω Z hZH) hnZ] at he
  exact natural_ne_vsucc empty_mem_omega he

/-- **Source:** Jech, Chapter 9, Exercise 9.13 and the remark following (9.14), pp.121–122.
**Statement:** Omega fails the simultaneous finite-arity binary partition relation with target order type omega.
**Proof:** Apply the explicit size-membership coloring; any target-order-type subset is infinite and fails in some arity by the preceding theorem.
**Formalization:** The proof constructs the counterexample graph and does not use AC. -/
theorem no_simultaneous_ramsey_omega :
    ¬ SimultaneousPartitionRelation (omega : V) omega (vsucc (vsucc empty)) := by
  intro h
  obtain ⟨H, hHω, hiso, hhom⟩ := h (sizeMembershipColoring omega) (sizeMembershipColoring_function omega)
  obtain ⟨f, hf⟩ := hiso
  have hH : InfiniteSet H := (show CountableSet H from ⟨f, hf.1⟩).infinite
  obtain ⟨n, hnH, _, hbad⟩ := sizeMembershipColoring_no_simultaneous hHω hH
  exact hbad (hhom n (hHω n hnH))

end Jech.Chapter09
