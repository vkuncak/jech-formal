import Jech.Chapter02.Sequences
import Jech.Chapter02.BoundedGraphs
import Jech.Chapter02.OrderIsomorphisms

/-!
# Recursion along a finite ordinal

A step graph on $n\times X$ can use both the current index and the
current state. Starting at $z\in X$, its history has length $n^+$, so
the value at index $0$ is the initial state and the value at $n$ is the
result after all $n$ updates. Both the step rule and its history are
set-coded functions.

At a successor stage $i^+$ the previous history has domain $i^+$, so
its last value is read at $\bigcup i^+=i$. At stage zero the rule sees
the empty history and returns $z$. The rule can be separated inside
the product of the set of histories with $X$. The bounded recursion
theorem then constructs the full history.

This formulation covers finite sums, where the rule adds the indexed
term to the accumulated value. It also covers coefficient evaluation,
where a rule can multiply the accumulated value by a fixed element
and add the next coefficient.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, p. 11, restrictions of functions.
**Statement:** Restricting a function to a subset of its domain gives a
function from that subset into the same codomain.
**Proof:** Restriction has the stated domain and retains only old pairs.
**Formalization:** The codomain condition is inherited from the original graph. -/
theorem functionFrom_restrict_of_subset {f A B X : V}
    (hf : IsFunctionFrom f A X) (hBA : B ⊆ˢ A) :
    IsFunctionFrom (restrict f B) B X := by
  refine ⟨restrict_isFunction hf.1 B, dom_restrict_eq_of_subset (hf.2.1.symm ▸ hBA), ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_ran.mp hy
  exact hf.2.2 y (mem_ran.mpr ⟨i, (kpair_mem_restrict.mp hi).1⟩)

private noncomputable def finiteNext (step z s : V) : V := by
  classical
  exact if dom s = empty then z
    else value step (kpair (sUnion (dom s)) (value s (sUnion (dom s))))

/-- **Source:** Jech, Chapter 2, p. 22, Corollary 2.16 applied to finite recursion.
**Definition:** The finite recursion rule maps each shorter history to the
initial value or to one step at its last index.
**Rationale:** A successor history determines its predecessor as the union
of its domain.
**Formalization:** Separation constructs the rule inside the product of
the history space with the state set. -/
noncomputable def finiteRecursionRule (X step z n : V) : V :=
  boundedGraph (sequenceSpace X (vsucc n)) X (finiteNext step z)

private theorem finiteNext_mem {X step z n s : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X)
    (hs : s ∈ˢ sequenceSpace X (vsucc n)) : finiteNext step z s ∈ˢ X := by
  classical
  by_cases hzero : dom s = empty
  · simpa only [finiteNext, ite_eq_left hzero] using hz
  obtain ⟨a, ha, hsX⟩ := mem_sequenceSpace.mp hs
  have haw : a ∈ˢ (omega : V) := omega_transitive (vsucc n) a (vsucc_mem_omega hn) ha
  obtain ⟨i, hi, hsucc⟩ := natural_is_successor haw (fun h => hzero (hsX.2.1.trans h))
  have hia : i ∈ˢ a := hsucc.symm ▸ self_mem_vsucc i
  have hin : i ∈ˢ n := by
    rcases mem_vsucc.mp ha with han | rfl
    · exact (ordinal_natural hn).transitive a i han hia
    · exact hia
  rw [finiteNext, ite_eq_right hzero, hsX.2.1, hsucc, (ordinal_natural hi).union_succ]
  exact function_value_mem hstep (kpair_mem_prod.mpr
    ⟨hin, function_value_mem hsX hia⟩)

/-- **Source:** Jech, Chapter 2, p. 22, Corollary 2.16.
**Statement:** If every allowed update stays in the state set, the finite
recursion rule is a function from the history space to that set.
**Proof:** The empty case returns the initial value. Each nonempty eligible
history ends at an index where the update graph is defined.
**Formalization:** The rule has exactly the domain required by bounded
set recursion. -/
theorem finiteRecursionRule_isFunctionFrom {X step z n : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X) :
    IsFunctionFrom (finiteRecursionRule X step z n) (sequenceSpace X (vsucc n)) X :=
  boundedGraph_isFunctionFrom (fun _ hs => finiteNext_mem hn hz hstep hs)

private theorem value_finiteRecursionRule {X step z n s : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X)
    (hs : s ∈ˢ sequenceSpace X (vsucc n)) :
    value (finiteRecursionRule X step z n) s = finiteNext step z s :=
  value_boundedGraph hs (finiteNext_mem hn hz hstep hs)

/-- **Source:** Jech, Chapter 2, p. 22, Corollary 2.16.
**Definition:** The finite recursion graph executes the update rule from
zero to the given length, including the final state.
**Rationale:** A history through $n$ contains the state at every
stage and the result after the last update.
**Formalization:** This is the canonical bounded recursion graph at
the ordinal successor of the length. -/
noncomputable def finiteRecursionGraph (X step z n : V) : V :=
  canonicalSequence (value (finiteRecursionRule X step z n)) (vsucc n)

private theorem finiteRecursionGraph_solution {X step z n : V}
    (hn : n ∈ˢ (omega : V)) :
    IsRecursionSolution (value (finiteRecursionRule X step z n))
      (vsucc n) (finiteRecursionGraph X step z n) :=
  canonicalSequence_solution _ (ordinal_natural hn).succ

/-- **Source:** Jech, Chapter 2, p. 22, Corollary 2.16.
**Statement:** The computed finite history is a function from the
successor of its length to the state set.
**Proof:** Apply the range-preservation part of bounded recursion to
the actual rule graph.
**Formalization:** The history has every state through the final result. -/
theorem finiteRecursionGraph_isFunctionFrom {X step z n : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X) :
    IsFunctionFrom (finiteRecursionGraph X step z n) (vsucc n) X := by
  apply recursion_solution_range (ordinal_natural hn).succ (finiteRecursionGraph_solution hn)
  intro a ha s hs
  exact function_value_mem (finiteRecursionRule_isFunctionFrom hn hz hstep)
    (mem_sequenceSpace.mpr ⟨a, ha, hs⟩)

private theorem value_finiteRecursionGraph_stage {X step z n a : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X) (ha : a ∈ˢ vsucc n) :
    value (finiteRecursionGraph X step z n) a =
      finiteNext step z (restrict (finiteRecursionGraph X step z n) a) := by
  have hrec := finiteRecursionGraph_solution (X := X) (step := step) (z := z) hn
  have hr := finiteRecursionGraph_isFunctionFrom hn hz hstep
  rw [hrec.2.2 a ha]
  apply value_finiteRecursionRule hn hz hstep
  exact mem_sequenceSpace.mpr ⟨a, ha,
    functionFrom_restrict_of_subset hr ((ordinal_natural hn).succ.subset_of_mem ha)⟩

private theorem empty_mem_natural_successor {n : V} (hn : n ∈ˢ (omega : V)) :
    empty ∈ˢ vsucc n := by
  rcases ordinal_empty.trichotomy (ordinal_natural hn) with h | h | h
  · exact mem_vsucc.mpr (Or.inl h)
  · exact mem_vsucc.mpr (Or.inr h)
  · exact (not_mem_empty _ h).elim

/-- **Source:** Jech, Chapter 2, p. 22, the empty stage of bounded recursion.
**Statement:** The state at zero is the given initial value.
**Proof:** The restricted history has empty domain, so the rule takes
its initial branch.
**Formalization:** Zero is a member of the history's successor domain
even for a recursion with zero updates. -/
theorem value_finiteRecursionGraph_zero {X step z n : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X) :
    value (finiteRecursionGraph X step z n) empty = z := by
  classical
  rw [value_finiteRecursionGraph_stage hn hz hstep (empty_mem_natural_successor hn), finiteNext,
    dom_restrict_eq_of_subset (empty_subset _), ite_eq_left rfl]

/-- **Source:** Jech, Chapter 2, p. 22, the successor stage of bounded recursion.
**Statement:** The state at a successor comes from applying the update
graph to the previous index and state.
**Proof:** The earlier restriction ends at that index, and the rule
reads its last value before applying the update.
**Formalization:** This computes with values of actual set-coded functions. -/
theorem value_finiteRecursionGraph_succ {X step z n i : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X) (hi : i ∈ˢ n) :
    value (finiteRecursionGraph X step z n) (vsucc i) =
      value step (kpair i (value (finiteRecursionGraph X step z n) i)) := by
  classical
  have hin : i ∈ˢ (omega : V) := omega_transitive n i hn hi
  have hsub : vsucc i ⊆ˢ n := (ordinal_natural hn).succ_subset_iff.mpr hi
  have hstage : vsucc i ∈ˢ vsucc n := by
    rcases (ordinal_natural hin).succ.trichotomy (ordinal_natural hn) with h | h | h
    · exact mem_vsucc.mpr (Or.inl h)
    · exact mem_vsucc.mpr (Or.inr h)
    · exact ((ordinal_natural hn).not_mem_self (hsub _ h)).elim
  have hf := finiteRecursionGraph_isFunctionFrom hn hz hstep
  rw [value_finiteRecursionGraph_stage hn hz hstep hstage, finiteNext,
    (functionFrom_restrict_of_subset hf ((ordinal_natural hn).succ.subset_of_mem hstage)).2.1,
    ite_eq_right (ne_empty_of_mem (self_mem_vsucc i)), (ordinal_natural hin).union_succ,
    value_restrict hf.1 (hf.2.1.symm ▸ mem_vsucc.mpr (Or.inl hi)) (self_mem_vsucc i)]

private theorem natural_successor_mono {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) : vsucc m ⊆ˢ vsucc n := by
  intro a ha
  rcases mem_vsucc.mp ha with ha | rfl
  · exact mem_vsucc.mpr (Or.inl (hmn _ ha))
  · rcases ((ordinal_natural hm).subset_iff (ordinal_natural hn)).mp hmn with h | h
    · exact mem_vsucc.mpr (Or.inr h)
    · exact mem_vsucc.mpr (Or.inl h)

private theorem mem_of_successor_mem_successor {i m : V} (hm : m ∈ˢ (omega : V))
    (h : vsucc i ∈ˢ vsucc m) : i ∈ˢ m := by
  rcases mem_vsucc.mp h with h | h
  · exact (ordinal_natural hm).transitive _ _ h (self_mem_vsucc i)
  · exact h ▸ self_mem_vsucc i

/-- **Source:** Jech, Chapter 2, p. 22, compatibility of bounded recursions.
**Statement:** Two finite recursions agree at every index of the shorter
history when their rules agree on all updates of that history.
**Proof:** Use finite induction, reading each successor from the
previous state and its common update.
**Formalization:** The two rules may have different domains. Agreement
is required only on the shorter index domain and state set. -/
theorem value_finiteRecursionGraph_congr_prefix {X shortStep step z m n a : V}
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hshort : IsFunctionFrom shortStep (prod m X) X) (hstep : IsFunctionFrom step (prod n X) X)
    (hmn : m ⊆ˢ n)
    (hagree : ∀ i, i ∈ˢ m → ∀ x, x ∈ˢ X →
      value shortStep (kpair i x) = value step (kpair i x))
    (ha : a ∈ˢ vsucc m) :
    value (finiteRecursionGraph X shortStep z m) a =
      value (finiteRecursionGraph X step z n) a := by
  have haw : a ∈ˢ (omega : V) := omega_transitive (vsucc m) a (vsucc_mem_omega hm) ha
  refine natural_induction (fun i => i ∈ˢ vsucc m →
    value (finiteRecursionGraph X shortStep z m) i =
      value (finiteRecursionGraph X step z n) i) ?_ ?_ haw ha
  · intro _
    rw [value_finiteRecursionGraph_zero hm hz hshort, value_finiteRecursionGraph_zero hn hz hstep]
  · intro i _ ih hi
    have him := mem_of_successor_mem_successor hm hi
    have hin := hmn i him
    rw [value_finiteRecursionGraph_succ hm hz hshort him,
      value_finiteRecursionGraph_succ hn hz hstep hin, ih (mem_vsucc.mpr (Or.inl him))]
    exact hagree i him _ (function_value_mem (finiteRecursionGraph_isFunctionFrom hn hz hstep)
      (mem_vsucc.mpr (Or.inl hin)))

/-- **Source:** Jech, Chapter 2, p. 22, compatibility of bounded recursions.
**Statement:** Restriction to the shorter successor domain recovers the
shorter recursion graph when the updates agree there.
**Proof:** The two graphs have equal domains and agree pointwise by
finite induction.
**Formalization:** The equality is between actual function graphs. -/
theorem finiteRecursionGraph_restrict {X shortStep step z m n : V}
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hshort : IsFunctionFrom shortStep (prod m X) X) (hstep : IsFunctionFrom step (prod n X) X)
    (hmn : m ⊆ˢ n)
    (hagree : ∀ i, i ∈ˢ m → ∀ x, x ∈ˢ X →
      value shortStep (kpair i x) = value step (kpair i x)) :
    restrict (finiteRecursionGraph X step z n) (vsucc m) =
      finiteRecursionGraph X shortStep z m := by
  have hsub := natural_successor_mono hm hn hmn
  have hf := finiteRecursionGraph_isFunctionFrom hn hz hstep
  have hg := finiteRecursionGraph_isFunctionFrom hm hz hshort
  have hres := functionFrom_restrict_of_subset hf hsub
  apply function_ext hres.1 hg.1 (hres.2.1.trans hg.2.1.symm)
  intro i hi
  have him : i ∈ˢ vsucc m := hres.2.1 ▸ hi
  rw [value_restrict hf.1 (hf.2.1.symm ▸ hsub _ him) him]
  exact (value_finiteRecursionGraph_congr_prefix hm hn hz hshort hstep hmn hagree him).symm

/-- **Source:** Jech, Chapter 2, p. 22, finite recursion.
**Definition:** The fold of an indexed update graph is the final state
of the computed finite history.
**Rationale:** The value at length $n$ is reached after exactly $n$
successor updates.
**Formalization:** Both the bound and state are internal sets. -/
noncomputable def finiteFold (X step z n : V) : V :=
  value (finiteRecursionGraph X step z n) n

/-- **Source:** Jech, Chapter 2, p. 22, finite recursion.
**Statement:** The result of a finite fold belongs to the state set.
**Proof:** Read the bounded history at the final index.
**Formalization:** The final index belongs to the successor domain. -/
theorem finiteFold_mem {X step z n : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X) :
    finiteFold X step z n ∈ˢ X :=
  function_value_mem (finiteRecursionGraph_isFunctionFrom hn hz hstep) (self_mem_vsucc n)

/-- **Source:** Jech, Chapter 2, p. 22, empty finite recursion.
**Statement:** A fold with no updates returns its initial value.
**Proof:** The final index is zero.
**Formalization:** The operation graph at this length has empty domain. -/
theorem finiteFold_zero {X step z : V}
    (hz : z ∈ˢ X) (hstep : IsFunctionFrom step (prod empty X) X) :
    finiteFold X step z empty = z :=
  value_finiteRecursionGraph_zero empty_mem_omega hz hstep

/-- **Source:** Jech, Chapter 1, Exercise 1.9, and Chapter 2, p. 22.
**Statement:** If every update fixes the initial state, the finite fold
returns that state.
**Proof:** Use natural induction on the index of the computed history.
**Formalization:** The state and update map are internal sets. -/
theorem finiteFold_eq_base_of_step_preserves_base {X step z n : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hstep : IsFunctionFrom step (prod n X) X)
    (hfix : ∀ i, i ∈ˢ n → value step (kpair i z) = z) :
    finiteFold X step z n = z := by
  unfold finiteFold
  refine natural_induction (fun i => i ∈ˢ vsucc n →
    value (finiteRecursionGraph X step z n) i = z) ?_ ?_ hn (self_mem_vsucc n)
  · intro _
    exact value_finiteRecursionGraph_zero hn hz hstep
  · intro i _ ih hi
    have h := mem_of_successor_mem_successor hn hi
    rw [value_finiteRecursionGraph_succ hn hz hstep h, ih (mem_vsucc.mpr (Or.inl h))]
    exact hfix _ h

/-- **Source:** Jech, Chapter 2, p. 22, successor finite recursion.
**Statement:** A fold over one additional index applies that final
update to the shorter fold when the earlier updates agree.
**Proof:** Use the successor recurrence and identify its previous
state with the final state of the shorter graph.
**Formalization:** The rule domains may grow with the bound. -/
theorem finiteFold_succ {X shortStep step z n : V}
    (hn : n ∈ˢ (omega : V)) (hz : z ∈ˢ X)
    (hshort : IsFunctionFrom shortStep (prod n X) X)
    (hstep : IsFunctionFrom step (prod (vsucc n) X) X)
    (hagree : ∀ i, i ∈ˢ n → ∀ x, x ∈ˢ X →
      value shortStep (kpair i x) = value step (kpair i x)) :
    finiteFold X step z (vsucc n) = value step (kpair n (finiteFold X shortStep z n)) := by
  unfold finiteFold
  rw [value_finiteRecursionGraph_succ (vsucc_mem_omega hn) hz hstep (self_mem_vsucc n),
    ← value_finiteRecursionGraph_congr_prefix hn (vsucc_mem_omega hn) hz hshort hstep
      (fun _ hi => mem_vsucc.mpr (Or.inl hi)) hagree (self_mem_vsucc n)]

end Jech.Chapter02
