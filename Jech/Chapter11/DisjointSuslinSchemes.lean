import Jech.Chapter11.SuslinBasicExercises

/-!
# Exercise 11.2 — disjoint siblings keep a Suslin value Borel

**Statement.** Let $(A_s)_{s\in\mathrm{Seq}}$ be a scheme of Borel
subsets of $X$ satisfying the decreasing-prefix condition (11.10).
Suppose that distinct immediate successors of the same node have
disjoint values:

$$n\ne m\quad\Longrightarrow\quad A_{s^\frown n}\cap A_{s^\frown m}=\varnothing.$$

Prove that its Suslin value is Borel by establishing

$$\mathcal A(A_s)=\bigcap_{n\in\omega}
  \bigcup\{A_s:\operatorname{length}(s)=n\}.$$

The right side is visibly a countable intersection of countable
unions of Borel sets. The issue is its equality with the Suslin
value. In an arbitrary scheme, a point might pass some test at every
level without those tests belonging to one common branch. Disjoint
siblings prevent that failure: a point can belong to at most one
node value at each level.

<details class="proof" markdown="1">
<summary>Solution: the unique compatible tests form a branch</summary>

Induct on the length. At zero there is only the empty sequence. At
the next length, two node values containing the same point have
prefix values containing that point, so induction makes their
prefixes equal. Their last coordinates must then agree, since
otherwise they are disjoint siblings. The nodes themselves agree.

If a point belongs to the union at every level, consider the actual
tree of all nodes whose values contain it. Normalization makes this
tree closed under prefixes. For any node, take a node one level
longer whose value contains the point. Its shorter prefix must be
the original node by the uniqueness just proved, so the tree has no
maximal nodes. The earlier least-successor tree construction supplies
an actual infinite branch through it. Thus the point belongs to the
Suslin value. The converse follows by reading the prefixes of any
successful branch. The resulting countable Borel formula proves the
claim, with no Choice premise added.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the additional hypothesis of Exercise 11.2, p.152.
**Definition:** Different one-coordinate extensions of a common finite node have disjoint scheme values.
**Rationale:** A point can follow at most one immediate continuation at each stage.
**Formalization:** Immediate extensions use the existing actual sequence-append graph. -/
def HasDisjointSuslinSiblings (F : V) : Prop :=
  ∀ s, s ∈ˢ finiteSequences omega → ∀ m, m ∈ˢ (omega : V) →
    ∀ n, n ∈ˢ (omega : V) → m ≠ n →
      inter (value F (sequenceAppend s (dom s) m))
        (value F (sequenceAppend s (dom s) n)) = empty

/-- **Source:** Jech, finite-level unions in the hint to Exercise 11.2, p.152.
**Definition:** The union of all scheme values whose finite index has the specified length.
**Rationale:** Records the tests that can be passed at one fixed level.
**Formalization:** Separation selects the exact level inside the actual finite-sequence carrier. -/
noncomputable def suslinLevelUnion (F n : V) : V :=
  sUnion (image (value F) (sep (finiteSequences omega) (fun s => dom s = n)))

/-- **Source:** Jech, the level-union membership test in Exercise 11.2, p.152.
**Statement:** A point lies in a level union exactly when one finite node of that exact length retains it.
**Proof:** Unpack the union, image, and level Separation.
**Formalization:** Retains the actual domain equality of the witnessing finite graph. -/
theorem mem_suslinLevelUnion {F n x : V} : x ∈ˢ suslinLevelUnion F n ↔
    ∃ s, s ∈ˢ finiteSequences (omega : V) ∧ dom s = n ∧ x ∈ˢ value F s := by
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hB
    exact ⟨s, (mem_sep.mp hs).1, (mem_sep.mp hs).2, hxB⟩
  · rintro ⟨s, hs, hd, hx⟩
    exact mem_sUnion.mpr ⟨value F s, mem_image.mpr ⟨s, mem_sep.mpr ⟨hs, hd⟩, rfl⟩, hx⟩

/-- **Source:** Jech, Borelness of each level union in Exercise 11.2, p.152.
**Statement:** Every level union of a Borel scheme is Borel.
**Proof:** Its level is a subset of the countable finite-sequence carrier;
the image family is at most countable and consists of Borel values.
**Formalization:** Applies countable-family closure to the actual family of values, allowing repeats. -/
theorem suslinLevelUnion_borel {T X F : V}
    (hF : IsFunctionFrom F (finiteSequences omega) (borelSets T X)) (n : V) :
    IsBorel T X (suslinLevelUnion F n) := by
  have hc : AtMostCountable (sep (finiteSequences (omega : V)) (fun s => dom s = n)) :=
    atMostCountable_subset (Or.inr finiteSequences_omega_countable) sep_subset
  apply (borel_isSigmaAlgebra T X).atMostCountable_union_mem (atMostCountable_image hc (value F))
  intro A hA
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hA
  exact function_value_mem hF (mem_sep.mp hs).1

/-- **Source:** Jech, comparison of sibling sequences in Exercise 11.2, p.152.
**Statement:** A sequence of successor length is its preceding restriction followed by its last value.
**Proof:** The appended graph has the same domain; earlier values come
from restriction, and the new value is its last coordinate.
**Formalization:** Exact equality of the existing internal restriction and append encodings. -/
theorem finiteSequence_split_last {s n : V}
    (hs : IsFunctionFrom s (vsucc n) omega) (hn : n ∈ˢ (omega : V)) :
    s = sequenceAppend (restrict s n) n (value s n) := by
  have hns : n ⊆ˢ vsucc n := fun _ hi => mem_vsucc.mpr (Or.inl hi)
  have hp := restrict_functionFrom hs hns
  have hpseq : IsSequence (restrict s n) n := ⟨ordinal_natural hn, hp.1, hp.2.1⟩
  have happ := hpseq.append (value s n)
  apply function_ext hs.1 happ.2.1 (hs.2.1.trans happ.2.2.symm)
  intro i hi
  rcases mem_vsucc.mp (hs.2.1 ▸ hi) with hin | rfl
  · rw [value_sequenceAppend_of_mem hpseq _ hin, value_restrict hs.1 hi hin]
  · rw [value_sequenceAppend_last hpseq]

/-- **Source:** Jech, uniqueness of compatible level tests in Exercise 11.2, p.152.
**Statement:** Under normalization and disjoint siblings, two equal-length
node values containing the same point have identical indices.
**Proof:** Induct on natural length, first equating the shorter prefixes
and then using sibling disjointness to equate the last coordinates.
**Formalization:** Supplies the exact finite-sequence compatibility needed to construct a genuine branch. -/
theorem disjointSuslin_same_level {X F x n : V}
    (hN : IsNormalizedSuslinScheme X F) (hD : HasDisjointSuslinSiblings F)
    (hn : n ∈ˢ (omega : V)) :
    ∀ s t, IsFunctionFrom s n omega → IsFunctionFrom t n omega →
      x ∈ˢ value F s → x ∈ˢ value F t → s = t := by
  classical
  apply natural_induction (fun n => ∀ s t,
    IsFunctionFrom s n omega → IsFunctionFrom t n omega →
      x ∈ˢ value F s → x ∈ˢ value F t → s = t) ?_ ?_ hn
  · intro s t hs ht _ _
    apply function_ext hs.1 ht.1 (hs.2.1.trans ht.2.1.symm)
    intro i hi
    exact (not_mem_empty i (hs.2.1 ▸ hi)).elim
  · intro m hm ih s t hs ht hxs hxt
    have hms : m ⊆ˢ vsucc m := fun _ hi => mem_vsucc.mpr (Or.inl hi)
    have hsp := restrict_functionFrom hs hms
    have htp := restrict_functionFrom ht hms
    have hsS := mem_finiteSequences.mpr ⟨vsucc m, vsucc_mem_omega hm, hs⟩
    have htS := mem_finiteSequences.mpr ⟨vsucc m, vsucc_mem_omega hm, ht⟩
    have hspS := mem_finiteSequences.mpr ⟨m, hm, hsp⟩
    have htpS := mem_finiteSequences.mpr ⟨m, hm, htp⟩
    have hxp := hN.2 _ hspS _ hsS (restrict_subset s m) x hxs
    have hxtp := hN.2 _ htpS _ htS (restrict_subset t m) x hxt
    have he := ih _ _ hsp htp hxp hxtp
    have hsEq := finiteSequence_split_last hs hm
    have htEq := finiteSequence_split_last ht hm
    by_cases hlast : value s m = value t m
    · rw [hsEq, htEq, he, hlast]
    · have hd := hD _ hspS _ (function_value_mem hs (self_mem_vsucc m))
        _ (function_value_mem ht (self_mem_vsucc m)) hlast
      rw [← he] at htEq
      rw [hsp.2.1, ← hsEq, ← htEq] at hd
      exact (not_mem_empty x (hd ▸ mem_inter.mpr ⟨hxs, hxt⟩)).elim

/-- **Source:** Jech, the equality in the hint to Exercise 11.2, p.152.
**Statement:** The Suslin value of a normalized scheme with disjoint
siblings is the intersection of its finite-level unions.
**Proof:** Successful branches pass every level. Conversely the point's
retaining-node tree has no maximal node by equal-level uniqueness; its
canonical least-successor branch passes every test.
**Formalization:** Reuses the actual branch graph from Chapter 4 rather than assuming a dependent-choice principle. -/
theorem disjointSuslin_level_formula {X F : V}
    (hN : IsNormalizedSuslinScheme X F) (hD : HasDisjointSuslinSiblings F) :
    suslinOperation X F = familyInter X (image (suslinLevelUnion F) omega) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, a, ha, h⟩ := mem_suslinOperation.mp hx
    refine mem_familyInter.mpr ⟨hxX, ?_⟩
    intro B hB
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
    exact mem_suslinLevelUnion.mpr ⟨bairePrefix a n, bairePrefix_mem ha hn,
      (bairePrefix_function ha hn).2.1, h n hn⟩
  · intro hx
    obtain ⟨hxX, hall⟩ := mem_familyInter.mp hx
    have hlevel : ∀ n, n ∈ˢ (omega : V) →
        ∃ s, s ∈ˢ finiteSequences (omega : V) ∧ dom s = n ∧ x ∈ˢ value F s :=
      fun n hn => mem_suslinLevelUnion.mp (hall _ (mem_image.mpr ⟨n, hn, rfl⟩))
    let R := sep (finiteSequences (omega : V)) (fun s => x ∈ˢ value F s)
    have hR : IsSequentialTree R := by
      refine ⟨sep_subset, ?_⟩
      intro s t hs ht hst
      exact mem_sep.mpr ⟨hs, hN.2 s hs t (mem_sep.mp ht).1 hst x (mem_sep.mp ht).2⟩
    have hno : HasNoMaximalNodes R := by
      intro s hs
      obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp (mem_sep.mp hs).1
      obtain ⟨t, htS, htd, hxt⟩ := hlevel (vsucc m) (vsucc_mem_omega hm)
      obtain ⟨_, _, htf⟩ := mem_finiteSequences.mp htS
      have ht : IsFunctionFrom t (vsucc m) omega := ⟨htf.1, htd, htf.2.2⟩
      have hms : m ⊆ˢ vsucc m := fun _ hi => mem_vsucc.mpr (Or.inl hi)
      have htp := restrict_functionFrom ht hms
      have htpS := mem_finiteSequences.mpr ⟨m, hm, htp⟩
      have hxp := hN.2 _ htpS _ htS (restrict_subset t m) x hxt
      have he := disjointSuslin_same_level hN hD hm s (restrict t m) hsm htp
        (mem_sep.mp hs).2 hxp
      refine ⟨t, mem_sep.mpr ⟨htS, hxt⟩, he ▸ restrict_subset t m, ?_⟩
      intro hst
      have hd := congrArg dom hst
      rw [hsm.2.1, htd] at hd
      exact natural_ne_vsucc hm hd
    obtain ⟨s, hsS, _, hxs⟩ := hlevel empty empty_mem_omega
    have hsR : s ∈ˢ R := mem_sep.mpr ⟨hsS, hxs⟩
    have hb := (treeBranch_spec hR hno hsR).1
    refine mem_suslinOperation.mpr ⟨hxX, treeBranch R s, (mem_treePaths.mp hb).1, ?_⟩
    intro n hn
    exact (mem_sep.mp ((mem_treePaths.mp hb).2 n hn)).2

/-- **Source:** Jech, Exercise 11.2, p.152.
**Statement:** A normalized Borel scheme with pairwise disjoint sibling
values has a Borel Suslin value.
**Proof:** Its exact value is the countable intersection of its Borel
finite-level unions, by the proved level formula.
**Formalization:** Every level family and the omega-indexed intersection are actual sets and graphs.
**Axiom note:** The least-successor branch construction adds no Choice premise. -/
theorem exercise_11_2 {T X F : V}
    (hF : IsFunctionFrom F (finiteSequences omega) (borelSets T X))
    (hN : IsNormalizedSuslinScheme X F) (hD : HasDisjointSuslinSiblings F) :
    IsBorel T X (suslinOperation X F) := by
  rw [disjointSuslin_level_formula hN hD]
  have hseq : IsFunctionFrom (graph omega (suslinLevelUnion F)) omega (borelSets T X) :=
    graph_isFunctionFrom (fun n _ => suslinLevelUnion_borel hF n)
  have h := borel_countable_inter hseq
  rwa [ran_graph_eq_image] at h

end Jech.Chapter11
