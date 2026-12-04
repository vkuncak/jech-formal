import Jech.Chapter11.SuslinRepresentation
import Jech.Chapter11.AnalyticFamilies

/-!
# Analytic sets are closed under the Suslin operation

The closed-scheme proof extends to schemes with analytic values.
At a fixed finite length, group point-branch pairs by their prefix.
For each prefix $s$ of that length, the corresponding piece is the
rectangle $A_s\times O(s)$. It is analytic: the first factor is
analytic and the second is a closed cylinder in Baire space.

There are only countably many finite prefixes. The length test is
therefore a countable union of analytic rectangles. Intersect these
analytic tests over all lengths and then project away the branch.
The result is analytic by the closure and projection theorems already
proved. In particular, Borel schemes have analytic Suslin values,
because every Borel subset of a Polish space is analytic.

<details class="proof" markdown="1">
<summary>Proof of analytic Suslin closure</summary>

For a natural length $n$, let the rectangle attached to $s$ be
$A_s\times O(s)$ if $\operatorname{dom}(s)=n$, and the empty set
otherwise. Their union over the countable set of finite natural
sequences is exactly the test set $B_n$. A branch has one precise
prefix of length $n$, and every branch in $O(s)$ recovers $s$ as
that prefix. Thus the equality is exact in both directions.

The actual omega-indexed family of these analytic test sets has an
analytic intersection. Its first projection is the Suslin value by
the already proved point-branch membership identity. Countable Choice
is used only through the established analytic countable-closure
theorems; no dependent branch choices are added.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the analytic-scheme extension following Lemma 11.7, p.144.
**Definition:** The rectangle attached to a finite sequence at a fixed
length is its scheme value times its cylinder, or empty at other lengths.
**Rationale:** Reindexes each finite-length test by the one countable finite-sequence carrier.
**Formalization:** The length condition is equality of actual internal domains. -/
noncomputable def suslinLevelRectangle (F n s : V) : V := by
  classical
  exact if dom s = n then prod (value F s) (baireCylinder s) else empty

/-- **Source:** Jech, finite-level decomposition in analytic Suslin closure, p.144.
**Statement:** Each natural-length test is the union of its indexed prefix rectangles.
**Proof:** A branch supplies its exact length prefix; conversely a cylinder
member has the rectangle's finite sequence as that prefix.
**Formalization:** The equality uses the countable finite-sequence carrier, with wrong-length indices padded by empty sets. -/
theorem suslinTestSet_eq_level_union {X F n : V}
    (hF : IsFunctionFrom F (finiteSequences omega) (power X)) (hn : n ∈ˢ (omega : V)) :
    suslinTestSet X F n = sUnion (image (suslinLevelRectangle F n) (finiteSequences omega)) := by
  classical
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, a, ha, rfl⟩ := mem_prod.mp (sep_subset p hp)
    have htest := (kpair_mem_suslinTestSet.mp hp).2.2
    refine mem_sUnion.mpr ⟨suslinLevelRectangle F n (bairePrefix a n),
      mem_image.mpr ⟨_, bairePrefix_mem ha hn, rfl⟩, ?_⟩
    rw [suslinLevelRectangle, ite_eq_left (bairePrefix_function ha hn).2.1]
    exact kpair_mem_prod.mpr ⟨htest, bairePrefix_self_mem ha⟩
  · intro hp
    obtain ⟨B, hB, hpB⟩ := mem_sUnion.mp hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hB
    by_cases hdom : dom s = n
    · rw [suslinLevelRectangle, ite_eq_left hdom] at hpB
      obtain ⟨x, hx, a, ha, rfl⟩ := mem_prod.mp hpB
      obtain ⟨_, _, hsf⟩ := mem_finiteSequences.mp hs
      have haN := (mem_baireCylinder.mp ha).1
      have hsn : IsFunctionFrom s n omega := ⟨hsf.1, hdom, hsf.2.2⟩
      have he := bairePrefix_eq_of_subset hsn haN hn (mem_baireCylinder.mp ha).2
      exact kpair_mem_suslinTestSet.mpr
        ⟨mem_power.mp (function_value_mem hF hs) x hx, haN, he.symm ▸ hx⟩
    · rw [suslinLevelRectangle, ite_eq_right hdom] at hpB
      exact (not_mem_empty p hpB).elim

/-- **Source:** Jech, analytic finite-level tests in the Suslin closure argument, p.144.
**Statement:** Each natural-length test of an analytic scheme is analytic in the Polish product.
**Proof:** Its exact rectangle decomposition is a countably indexed union
of analytic rectangles, with empty values at wrong-length indices.
**Formalization:** Uses the proved countability of actual finite natural sequences. -/
theorem suslinTestSet_analytic (hCC : CountableChoice V) {T X F n : V}
    (hP : IsPolishSpace T X)
    (hF : IsFunctionFrom F (finiteSequences omega) (analyticSets T X))
    (hn : n ∈ˢ (omega : V)) :
    IsAnalytic (productTopology T X baireTopology baireSpace)
      (prod X baireSpace) (suslinTestSet X F n) := by
  classical
  have hbound : IsFunctionFrom F (finiteSequences omega) (power X) :=
    ⟨hF.1, hF.2.1, fun A hA => mem_power.mpr (mem_analyticSets.mp (hF.2.2 A hA)).1⟩
  rw [suslinTestSet_eq_level_union hbound hn]
  apply analytic_countable_image_union hCC (polish_product hP baire_polish)
    finiteSequences_omega_countable (suslinLevelRectangle F n)
  intro s hs
  by_cases hd : dom s = n
  · rw [suslinLevelRectangle, ite_eq_left hd]
    exact analytic_product hCC hP baire_polish (mem_analyticSets.mp (function_value_mem hF hs))
      (closed_analytic baire_polish (baireCylinder_closed hs))
  · rw [suslinLevelRectangle, ite_eq_right hd]
    exact analytic_empty _ _

/-- **Source:** Jech, the simultaneous analytic tests following Lemma 11.7, p.144.
**Statement:** The witness relation of an analytic scheme is analytic.
**Proof:** Form the actual omega sequence of analytic test sets and apply countable-intersection closure.
**Formalization:** Its range is identified with the image family in the witness-relation definition. -/
theorem suslinWitnessRelation_analytic (hCC : CountableChoice V) {T X F : V}
    (hP : IsPolishSpace T X)
    (hF : IsFunctionFrom F (finiteSequences omega) (analyticSets T X)) :
    IsAnalytic (productTopology T X baireTopology baireSpace)
      (prod X baireSpace) (suslinWitnessRelation X F) := by
  have hseq : IsFunctionFrom (graph omega (suslinTestSet X F)) omega
      (analyticSets (productTopology T X baireTopology baireSpace) (prod X baireSpace)) :=
    graph_isFunctionFrom (fun _ hn => mem_analyticSets.mpr (suslinTestSet_analytic hCC hP hF hn))
  have h := analytic_countable_intersection hCC (polish_product hP baire_polish) hseq
  rw [ran_graph_eq_image] at h
  exact h

/-- **Source:** Jech, closure of the analytic pointclass under the Suslin operation, p.144.
**Statement:** The Suslin value of any analytic scheme in a Polish space is analytic.
**Proof:** Project its proved analytic point-branch witness relation.
**Formalization:** The projection equality is the exact internal formula (11.9).
**Axiom note:** CountableChoice is explicit; no dependent-choice premise is used. -/
theorem suslin_analytic (hCC : CountableChoice V) {T X F : V}
    (hP : IsPolishSpace T X)
    (hF : IsFunctionFrom F (finiteSequences omega) (analyticSets T X)) :
    IsAnalytic T X (suslinOperation X F) := by
  rw [← suslinWitnessRelation_projection]
  exact analytic_projection hP.1 baire_isTopology (suslinWitnessRelation_analytic hCC hP hF)

/-- **Source:** Jech, Borel schemes as analytic Suslin descriptions, pp.143–144.
**Statement:** The Suslin value of a Borel scheme in a Polish space is analytic.
**Proof:** Every Borel value is analytic; apply the full analytic-scheme closure theorem.
**Formalization:** Keeps the same actual scheme graph and strengthens its verified range classification. -/
theorem suslin_borel_analytic (hCC : CountableChoice V) {T X F : V}
    (hP : IsPolishSpace T X)
    (hF : IsFunctionFrom F (finiteSequences omega) (borelSets T X)) :
    IsAnalytic T X (suslinOperation X F) :=
  suslin_analytic hCC hP ⟨hF.1, hF.2.1,
    fun A hA => mem_analyticSets.mpr (borel_analytic hCC hP (hF.2.2 A hA))⟩

end Jech.Chapter11
