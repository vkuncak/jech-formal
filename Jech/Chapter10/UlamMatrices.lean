import Jech.Chapter05.UnionBounds
import Jech.Chapter07.CompleteFilterExamples

/-!
# Ulam matrices: many disjoint columns and almost full rows

## A combinatorial obstruction to a measure

The regularity of a real-valued measurable cardinal does not yet
exclude successor cardinals. Ulam's matrix supplies the additional
obstruction. Its two directions ask for very different behavior:
within a column the entries are pairwise disjoint, while the union
of each row misses only a small part of the carrier.

For an infinite cardinal $\lambda$, put $\kappa=\lambda^+$.
An **Ulam $(\kappa,\lambda)$-matrix** has entries
$A_{\alpha,\eta}\subseteq\kappa$, with $\alpha<\kappa$
and $\eta<\lambda$, satisfying

$$\alpha\ne\beta\quad\Longrightarrow\quad
A_{\alpha,\eta}\cap A_{\beta,\eta}=\varnothing,$$

and

$$\left|\kappa\setminus\bigcup_{\eta<\lambda}
A_{\alpha,\eta}\right|\le\lambda.$$

The first condition keeps each column sparse in a measure-theoretic
sense: sigma-saturation permits only countably many positive entries.
The second condition makes it impossible for an entire row to be
negligible when the ideal is sufficiently complete. The next section
will combine these requirements into a contradiction.

**Definition 10.11** is the special case $\lambda=\omega$ and
$\kappa=\omega_1$. The second condition then says that every
row has a co-countable union. The construction below proves
**Lemma 10.12** and also gives the general matrix in (10.14).

## The actual entries

Choose, for each $\xi<\lambda^+$, a function
$f_\xi:\lambda\to\lambda^+$ whose range contains $\xi$.
Such a function exists because $\xi$ injects into $\lambda$.
The unused positions can all take the value zero. The empty ordinal
therefore causes no exception. Define the entries by the literal
formula (10.13):

$$\xi\in A_{\alpha,\eta}
\quad\Longleftrightarrow\quad f_\xi(\eta)=\alpha.$$

The family of functions, the matrix, its rows, and each entry are
sets in the existing universe. Choice is used explicitly to choose
the functions simultaneously. After that selection, all matrix
properties follow without another Choice assumption.

<details class="proof" markdown="1">
<summary>Proof of the Ulam-matrix construction</summary>

Fix an injection $e_\xi:\xi\to\lambda$. On its range, use
the inverse value; elsewhere use zero. This gives a total function
on $\lambda$ whose range contains every member of $\xi$.
All possible functions lie in the same internal function set, so
bounded relational Choice produces the actual family of them.

For a fixed column $\eta$ and point $\xi$, the value
$f_\xi(\eta)$ is unique. Thus two entries in that column with
different row indices cannot both contain $\xi$.

If $\alpha<\xi$, range coverage supplies some $\eta$ with
$f_\xi(\eta)=\alpha$. Consequently the complement of row
$\alpha$ is contained in $\alpha+1$. The successor cardinal
$\lambda^+$ is a limit ordinal, so $\alpha+1<\lambda^+$;
Hartogs's characterization gives an injection of $\alpha+1$
into $\lambda$. This proves the required complement bound.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, (10.13) and its generalization, p.132.
**Definition:** An entry records the points whose selected function takes the indicated row value at the column.
**Rationale:** Single-valued evaluation forces disjointness within each column.
**Formalization:** The entry is an actual Separation subset of the carrier. -/
noncomputable def ulamEntry (F k a i : V) : V :=
  sep k (fun x => value (value F x) i = a)

/-- **Source:** Jech, Chapter 10, the literal membership formula (10.13), p.132.
**Statement:** Membership in the entry is carrier membership together with the specified evaluation equality.
**Proof:** Expand Separation.
**Formalization:** This is the exact formula for the constructed set. -/
theorem mem_ulamEntry {F k a i x : V} :
    x ∈ˢ ulamEntry F k a i ↔ x ∈ˢ k ∧ value (value F x) i = a := mem_sep

/-- **Source:** Jech, Chapter 10, matrix family in (10.12)–(10.14), pp.131–132.
**Definition:** The actual matrix is a graph of row graphs of entries.
**Rationale:** Retains both index sets and all evaluation domains internally.
**Formalization:** Uses two bounded graph constructions, with no chosen matrix witness. -/
noncomputable def ulamMatrix (F k l : V) : V :=
  graph k (fun a => graph l (fun i => ulamEntry F k a i))

/-- **Source:** Jech, Chapter 10, matrix indexing in (10.12)–(10.14), pp.131–132.
**Statement:** Each defined matrix is a function to the set of row functions with carrier-subset values.
**Proof:** Every entry is a separated subset of the carrier.
**Formalization:** The two function spaces are actual sets. -/
theorem ulamMatrix_function (F k l : V) :
    IsFunctionFrom (ulamMatrix F k l) k (functionSet l (power k)) := by
  apply graph_isFunctionFrom
  intro a _
  apply mem_functionSet.mpr
  exact graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset)

/-- **Source:** Jech, Chapter 10, evaluation of the matrix in (10.13), p.132.
**Statement:** Evaluating the matrix at its actual indices returns the separated entry.
**Proof:** Evaluate both graphs on their domains.
**Formalization:** The row and column membership premises prevent out-of-domain evaluations. -/
theorem ulamMatrix_value {F k l a i : V} (ha : a ∈ˢ k) (hi : i ∈ˢ l) :
    value (value (ulamMatrix F k l) a) i = ulamEntry F k a i := by
  rw [ulamMatrix, value_graph_on _ _ ha, value_graph_on _ _ hi]

/-- **Source:** Jech, Chapter 10, Definition 10.11 and (10.14), pp.131–132.
**Definition:** An Ulam matrix has disjoint entries in each column and row complements of size at most the column carrier.
**Rationale:** These are the two combinatorial conditions used against a saturated complete ideal.
**Formalization:** The matrix itself is an actual function between internal function spaces; cardinal bounds are witnessed by internal injections. -/
structure IsUlamMatrix (A k l : V) : Prop where
  function : IsFunctionFrom A k (functionSet l (power k))
  column_disjoint : ∀ a, a ∈ˢ k → ∀ b, b ∈ˢ k → a ≠ b → ∀ i, i ∈ˢ l →
    DisjointSets (value (value A a) i) (value (value A b) i)
  row_complement : ∀ a, a ∈ˢ k → CardinalLE (diff k (sUnion (ran (value A a)))) l

/-- **Source:** Jech, Chapter 10, the function family preceding (10.13), p.132.
**Statement:** Under AC there is an actual family of total column functions whose xi-th range contains xi.
**Proof:** Invert an injection of xi into the predecessor carrier, fill unused inputs by zero, and apply bounded relational Choice.
**Formalization:** All selectable graphs belong to one function set; zero also handles xi equal to the empty ordinal.
**Axiom note:** AC is explicit only for the simultaneous selection. -/
theorem ulam_covering_functions (hAC : AxiomOfChoice V) (l : V) :
    ∃ F, IsFunctionFrom F (cardinalSuccessor l) (functionSet l (cardinalSuccessor l)) ∧
      ∀ x, x ∈ˢ cardinalSuccessor l → x ⊆ˢ ran (value F x) := by
  classical
  let k := cardinalSuccessor l
  apply hAC.select k (functionSet l k) (fun x f => x ⊆ˢ ran f)
  intro x hx
  obtain ⟨e, he⟩ := (mem_hartogs_iff.mp hx).2
  let f := graph l (fun i => if i ∈ˢ ran e then value (Jech.Chapter01.inverse e) i else empty)
  have hf : IsFunctionFrom f l k := by
    apply graph_isFunctionFrom
    intro i _
    by_cases hi : i ∈ˢ ran e
    · rw [ite_eq_left hi]
      obtain ⟨a, ha⟩ := mem_ran.mp hi
      have hax : a ∈ˢ x := he.1.2.1 ▸ mem_dom.mpr ⟨i, ha⟩
      rw [value_inverse_of_pair he.2 ha]
      exact (cardinalSuccessor_isCardinal l).ordinal.subset_of_mem hx a hax
    · rw [ite_eq_right hi]
      exact empty_mem_hartogs l
  refine ⟨f, mem_functionSet.mpr hf, ?_⟩
  intro a ha
  have hal : value e a ∈ˢ l := function_value_mem he.1 ha
  have har : value e a ∈ˢ ran e := value_mem_ran he.1.1 (he.1.2.1.symm ▸ ha)
  have hv : value f (value e a) = a := by
    rw [show value f (value e a) =
      (if value e a ∈ˢ ran e then value (Jech.Chapter01.inverse e) (value e a) else empty)
      from value_graph_on _ _ hal, ite_eq_left har]
    exact value_inverse_of_pair he.2 (pair_value_mem he.1.1 (he.1.2.1.symm ▸ ha))
  exact hv ▸ value_mem_ran hf.1 (hf.2.1.symm ▸ hal)

/-- **Source:** Jech, Chapter 10, the verification of (10.12) and (10.14), p.132.
**Statement:** A covering family on a successor of an infinite cardinal produces an Ulam matrix.
**Proof:** Uniqueness of each function value gives disjoint columns; the complement of row a lies in its ordinal successor, which injects into the predecessor cardinal.
**Formalization:** Verifies the constructed graph, including exact carrier and complement bounds, without a further Choice assumption. -/
theorem ulamMatrix_isUlamMatrix {F l : V} (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hF : IsFunctionFrom F (cardinalSuccessor l) (functionSet l (cardinalSuccessor l)))
    (hcover : ∀ x, x ∈ˢ cardinalSuccessor l → x ⊆ˢ ran (value F x)) :
    IsUlamMatrix (ulamMatrix F (cardinalSuccessor l) l) (cardinalSuccessor l) l := by
  let k := cardinalSuccessor l
  have hk : IsCardinal k := cardinalSuccessor_isCardinal l
  have hωk : (omega : V) ⊆ˢ k := Subset.trans hω (hk.ordinal.subset_of_mem (cardinalSuccessor_gt hl.ordinal))
  have hlim : IsLimitOrdinal k := infinite_cardinal_isLimit hk
    ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hωk)
  refine ⟨ulamMatrix_function F k l, ?_, ?_⟩
  · intro a ha b hb hne i hi x hxa hxb
    rw [ulamMatrix_value ha hi] at hxa
    rw [ulamMatrix_value hb hi] at hxb
    exact hne ((mem_ulamEntry.mp hxa).2.symm.trans (mem_ulamEntry.mp hxb).2)
  · intro a ha
    have hs : diff k (sUnion (ran (value (ulamMatrix F k l) a))) ⊆ˢ vsucc a := by
      intro x hx
      obtain ⟨hxk, hxout⟩ := mem_diff.mp hx
      rcases (hk.ordinal.mem hxk).trichotomy (hk.ordinal.mem ha) with hxa | hxa | hax
      · exact mem_vsucc.mpr (Or.inl hxa)
      · exact mem_vsucc.mpr (Or.inr hxa)
      · apply False.elim
        obtain ⟨i, hi⟩ := mem_ran.mp (hcover x hxk a hax)
        have hfx : IsFunctionFrom (value F x) l k := mem_functionSet.mp (function_value_mem hF hxk)
        have hil : i ∈ˢ l := hfx.2.1 ▸ mem_dom.mpr ⟨a, hi⟩
        have hentry : x ∈ˢ ulamEntry F k a i := mem_ulamEntry.mpr
          ⟨hxk, value_eq_of_pair hfx.1 hi⟩
        have hrow : IsFunctionFrom (value (ulamMatrix F k l) a) l (power k) :=
          mem_functionSet.mp (function_value_mem (ulamMatrix_function F k l) ha)
        apply hxout
        refine mem_sUnion.mpr ⟨value (value (ulamMatrix F k l) a) i,
          value_mem_ran hrow.1 (hrow.2.1.symm ▸ hil), ?_⟩
        rwa [ulamMatrix_value ha hil]
    exact (cardinalLE_of_subset hs).trans (mem_hartogs_iff.mp (hlim.succ_mem ha)).2

/-- **Source:** Jech, Chapter 10, general Ulam matrix (10.14), p.132.
**Statement:** Every successor of an infinite cardinal has an actual Ulam matrix under AC.
**Proof:** Select the covering-function family and apply the preceding explicit graph construction.
**Formalization:** Supplies the matrix witness rather than assuming its row or column properties. -/
theorem exists_ulamMatrix (hAC : AxiomOfChoice V) {l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    ∃ A, IsUlamMatrix A (cardinalSuccessor l) l := by
  obtain ⟨F, hF, hc⟩ := ulam_covering_functions hAC l
  exact ⟨ulamMatrix F (cardinalSuccessor l) l, ulamMatrix_isUlamMatrix hl hω hF hc⟩

/-- **Source:** Jech, Chapter 10, Lemma 10.12, p.132.
**Statement:** An Ulam omega-one by omega matrix exists under AC.
**Proof:** Apply the general construction to the cardinal omega.
**Formalization:** A row complement injecting into omega is exactly at most countable by the established internal countability theorem. -/
theorem lemma_10_12 (hAC : AxiomOfChoice V) :
    ∃ A, IsUlamMatrix A (cardinalSuccessor (omega : V)) omega :=
  exists_ulamMatrix hAC omega_isCardinal (Subset.refl _)

end Jech.Chapter10
