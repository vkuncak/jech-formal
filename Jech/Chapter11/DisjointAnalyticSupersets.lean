import Jech.Chapter11.AnalyticSeparation

/-!
# Exercise 11.3 — disjoint Borel supersets

**Statement.** Let $A_0,A_1,\ldots$ be pairwise disjoint analytic
subsets of a Polish space. Construct pairwise disjoint Borel sets
$D_0,D_1,\ldots$ such that $A_n\subseteq D_n$ for every natural $n$.

Separation supplies a Borel neighborhood of each $A_n$ which avoids
all the other analytic sets. Those neighborhoods need not themselves
be disjoint: they may overlap at points belonging to none of the
$A_n$. Remove each earlier neighborhood from every later one to
resolve those remaining overlaps.

<details class="proof" markdown="1">
<summary>Solution: separate each term, then remove earlier overlaps</summary>

For a fixed $n$, the union $B_n=\bigcup_{m\ne n}A_m$ is analytic
and disjoint from $A_n$. The separation theorem gives a Borel set
$E_n$ containing $A_n$ and excluding $B_n$. Use bounded Countable
Choice to obtain the whole sequence of these Borel separators.
Define

$$D_n=E_n\setminus\bigcup_{m<n}E_m.$$

The earlier union is finite and Borel, so $D_n$ is Borel. A point of
$A_n$ belongs to $E_n$ and belongs to no earlier $E_m$, because
$E_m$ excludes every $A_n$ with $n\ne m$. Thus $A_n\subseteq D_n$.
If $n<m$, the set $D_m$ excludes $E_n$, while $D_n$ is contained in
$E_n$, so the two are disjoint. The construction includes empty
members of the original sequence.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, union of the other analytic sets in Exercise 11.3, p.152.
**Definition:** Replace one specified term of a natural sequence by the empty set.
**Rationale:** Its range union contains exactly the other terms, including all empty cases.
**Formalization:** The result is an actual omega-indexed graph. -/
noncomputable def otherSequenceTerms (A n : V) : V := by
  classical
  exact graph omega (fun m => if m = n then empty else value A m)

/-- **Source:** Jech, analytic union of all other terms in Exercise 11.3, p.152.
**Statement:** Replacing a term of an analytic sequence by the empty set leaves an analytic-valued sequence.
**Proof:** Each value is either the empty analytic set or an original analytic value.
**Formalization:** Retains the exact omega domain and analytic-family range bound. -/
theorem otherSequenceTerms_analytic {T X A : V}
    (hA : IsFunctionFrom A omega (analyticSets T X)) (n : V) :
    IsFunctionFrom (otherSequenceTerms A n) omega (analyticSets T X) := by
  classical
  apply graph_isFunctionFrom
  intro m hm
  by_cases he : m = n
  · rw [ite_eq_left he]
    exact mem_analyticSets.mpr (analytic_empty T X)
  · rw [ite_eq_right he]
    exact function_value_mem hA hm

/-- **Source:** Jech, the excluded-index union in Exercise 11.3, p.152.
**Statement:** Membership in the union of the modified sequence is membership in some original term at a different index.
**Proof:** Evaluate its graph; the replaced term contributes no elements.
**Formalization:** The witnessing index is an actual natural ordinal with an explicit inequality. -/
theorem mem_otherSequenceTerms_union {A n x : V} :
    x ∈ˢ sUnion (ran (otherSequenceTerms A n)) ↔
      ∃ m, m ∈ˢ (omega : V) ∧ m ≠ n ∧ x ∈ˢ value A m := by
  classical
  rw [otherSequenceTerms, ran_graph_eq_image]
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hB
    by_cases he : m = n
    · rw [ite_eq_left he] at hxB
      exact (not_mem_empty x hxB).elim
    · rw [ite_eq_right he] at hxB
      exact ⟨m, hm, he, hxB⟩
  · rintro ⟨m, hm, hmn, hx⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨m, hm, rfl⟩, (ite_eq_right hmn).symm ▸ hx⟩

/-- **Source:** Jech, separating one term from all other terms in Exercise 11.3, p.152.
**Statement:** Each term of a disjoint analytic sequence has a Borel superset excluding every other term.
**Proof:** The union of the other terms is analytic and disjoint from the
chosen term; apply the analytic separation theorem.
**Formalization:** The conclusion gives all rejecting inclusions needed for the later disjointification. -/
theorem analytic_sequence_term_separator (hCC : CountableChoice V) {T X A n : V}
    (hP : IsPolishSpace T X) (hA : IsFunctionFrom A omega (analyticSets T X))
    (hdisj : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ≠ j →
      inter (value A i) (value A j) = empty) (hn : n ∈ˢ (omega : V)) :
    ∃ E, IsBorel T X E ∧ value A n ⊆ˢ E ∧
      ∀ m, m ∈ˢ (omega : V) → m ≠ n → value A m ⊆ˢ diff X E := by
  have hother := analytic_countable_union hCC hP (otherSequenceTerms_analytic hA n)
  have hd : inter (value A n) (sUnion (ran (otherSequenceTerms A n))) = empty := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨m, hm, hmn, hxm⟩ := mem_otherSequenceTerms_union.mp (mem_inter.mp hx).2
      exact (not_mem_empty x (hdisj n hn m hm (Ne.symm hmn) ▸
        mem_inter.mpr ⟨(mem_inter.mp hx).1, hxm⟩)).elim
    · exact fun hx => (not_mem_empty x hx).elim
  obtain ⟨E, hE, hAE, hBE⟩ := lemma_11_11 hCC hP
    (mem_analyticSets.mp (function_value_mem hA hn)) hother hd
  exact ⟨E, hE, hAE, fun m hm hmn x hx =>
    hBE x (mem_otherSequenceTerms_union.mpr ⟨m, hm, hmn, hx⟩)⟩

/-- **Source:** Jech, removing earlier overlaps in Exercise 11.3, p.152.
**Definition:** At index n, remove from the nth value the union of all values at earlier natural indices.
**Rationale:** Earlier terms keep their points, and later terms discard any overlap.
**Formalization:** The earlier family is indexed by the actual finite ordinal n. -/
noncomputable def disjointifySequence (E : V) : V :=
  graph omega (fun n => diff (value E n) (sUnion (image (value E) n)))

/-- **Source:** Jech, exact disjointified values in Exercise 11.3, p.152.
**Statement:** The disjointified sequence evaluates to the original value minus all earlier values.
**Proof:** Evaluate its actual natural-indexed graph.
**Formalization:** The input is required to be a natural ordinal. -/
theorem value_disjointifySequence {E n : V} (hn : n ∈ˢ (omega : V)) :
    value (disjointifySequence E) n = diff (value E n) (sUnion (image (value E) n)) :=
  value_graph_on _ _ hn

private theorem separation_borel_difference {T X A B : V}
    (hA : IsBorel T X A) (hB : IsBorel T X B) : IsBorel T X (diff A B) := by
  have he : diff A B = inter A (diff X B) := by
    apply ext
    intro x
    constructor
    · intro hx
      exact mem_inter.mpr ⟨(mem_diff.mp hx).1,
        mem_diff.mpr ⟨hA.subset x (mem_diff.mp hx).1, (mem_diff.mp hx).2⟩⟩
    · intro hx
      exact mem_diff.mpr ⟨(mem_inter.mp hx).1, (mem_diff.mp (mem_inter.mp hx).2).2⟩
  rw [he]
  exact (borel_isSigmaAlgebra T X).toIsSetAlgebra.inter_mem hA
    ((borel_isSigmaAlgebra T X).complement_mem hB)

/-- **Source:** Jech, Borel closure used in Exercise 11.3, p.152.
**Statement:** Disjointifying a Borel-valued natural sequence preserves Borelness of every value.
**Proof:** The earlier image family is finite and Borel, so its union and the resulting set difference are Borel.
**Formalization:** Uses the proved finiteness of each canonical natural ordinal. -/
theorem disjointifySequence_borel {T X E : V}
    (hE : IsFunctionFrom E omega (borelSets T X)) :
    IsFunctionFrom (disjointifySequence E) omega (borelSets T X) := by
  apply graph_isFunctionFrom
  intro n hn
  apply separation_borel_difference (function_value_mem hE hn)
  apply (borel_isSigmaAlgebra T X).toIsSetAlgebra.finite_union_mem
    (finiteSet_image (natural_finiteSet hn) (value E))
  intro B hB
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hB
  exact function_value_mem hE (ordinal_omega.transitive _ _ hn hm)

/-- **Source:** Jech, disjointness of the constructed supersets in Exercise 11.3, p.152.
**Statement:** Values of a disjointified sequence at different natural indices are disjoint.
**Proof:** At the later of the two indices, the earlier original value
has been removed; the earlier disjointified value lies inside it.
**Formalization:** Uses trichotomy of the canonical natural ordinals, including the zero boundary. -/
theorem disjointifySequence_disjoint (E : V) {n m : V}
    (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) (hne : n ≠ m) :
    inter (value (disjointifySequence E) n) (value (disjointifySequence E) m) = empty := by
  rw [value_disjointifySequence hn, value_disjointifySequence hm]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxn, hxm⟩ := mem_inter.mp hx
    rcases (ordinal_natural hn).trichotomy (ordinal_natural hm) with hnm | he | hmn
    · exact ((mem_diff.mp hxm).2 (mem_sUnion.mpr ⟨value E n,
        mem_image.mpr ⟨n, hnm, rfl⟩, (mem_diff.mp hxn).1⟩)).elim
    · exact (hne he).elim
    · exact ((mem_diff.mp hxn).2 (mem_sUnion.mpr ⟨value E m,
        mem_image.mpr ⟨m, hmn, rfl⟩, (mem_diff.mp hxm).1⟩)).elim
  · exact fun hx => (not_mem_empty x hx).elim

/-- **Source:** Jech, Exercise 11.3, p.152.
**Statement:** Every pairwise disjoint analytic natural sequence has an actual pairwise disjoint Borel sequence of supersets.
**Proof:** Select Borel separators of each term from all others, then remove earlier separator values from each later value.
**Formalization:** Supplies the exact internal output graph, all superset inclusions, and every pairwise disjointness equality.
**Axiom note:** CountableChoice is explicit both in analytic separation and in selecting the bounded separator sequence. -/
theorem exercise_11_3 (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsFunctionFrom A omega (analyticSets T X))
    (hdisj : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ≠ j →
      inter (value A i) (value A j) = empty) :
    ∃ D, IsFunctionFrom D omega (borelSets T X) ∧
      (∀ n, n ∈ˢ (omega : V) → value A n ⊆ˢ value D n) ∧
      ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → n ≠ m →
        inter (value D n) (value D m) = empty := by
  obtain ⟨E, hE, hsel⟩ := hCC.select (borelSets T X)
    (fun n C => value A n ⊆ˢ C ∧
      ∀ m, m ∈ˢ (omega : V) → m ≠ n → value A m ⊆ˢ diff X C)
    (fun _ hn => analytic_sequence_term_separator hCC hP hA hdisj hn)
  refine ⟨disjointifySequence E, disjointifySequence_borel hE, ?_,
    fun _ hn _ hm hne => disjointifySequence_disjoint E hn hm hne⟩
  intro n hn x hx
  rw [value_disjointifySequence hn]
  refine mem_diff.mpr ⟨(hsel n hn).1 x hx, ?_⟩
  intro hearlier
  obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hearlier
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hB
  have hmω := ordinal_omega.transitive _ _ hn hm
  have hnm : n ≠ m := fun he => (ordinal_natural hn).not_mem_self (he.symm ▸ hm)
  exact (mem_diff.mp ((hsel m hmω).2 n hn hnm x hx)).2 hxB

end Jech.Chapter11
