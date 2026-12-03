import Jech.Chapter11.SuslinAnalytic

/-!
# Exercise 11.1 — countable operations as Suslin operations

**Statement.** Show that countable union and countable intersection
are special cases of the Suslin operation. Include the empty-prefix
test, and arrange that the representing schemes satisfy the
decreasing-prefix convention (11.10).

A union and an intersection use a branch differently. For a union,
the first entry of the branch chooses which member of the family
will be tested; all later entries are irrelevant. For an intersection,
the length of the current prefix chooses the next test, so every
branch performs the same complete list of tests.

<details class="proof" markdown="1">
<summary>Solution: choosing one test or retaining every test</summary>

Let $(A_n)_{n\in\omega}$ be the supplied sequence of subsets of $X$.
For the union scheme put $U_{\varnothing}=X$ and
$U_s=A_{s(0)}$ for every nonempty prefix. A successful branch witnesses
membership in $A_{a(0)}$. Conversely, a point of $A_n$ survives the
constant branch with value $n$.

For the intersection scheme put $I_s=A_{\operatorname{length}(s)}$,
including $I_{\varnothing}=A_0$. Along any branch the successive
tests are exactly $A_0,A_1,\ldots$, so its intersection is the
required countable intersection. A constant-zero branch supplies a
branch whenever all tests hold.

Finally normalize both schemes by finite prefix intersections. The
proved normalization theorem preserves their Suslin values and gives
the required decreasing-prefix convention. All constructions are
explicit and require no selection principle.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

attribute [local instance] Classical.propDecidable

/-- **Source:** Jech, Exercise 11.1, p.152.
**Definition:** The union scheme uses the whole carrier at the empty
prefix and the first entry's indexed value at every nonempty prefix.
**Rationale:** One branch chooses one member of the countable family.
**Formalization:** Testing whether zero belongs to the domain handles the empty-prefix boundary exactly. -/
noncomputable def suslinUnionScheme (X A : V) : V := by
  classical
  exact graph (finiteSequences omega)
    (fun s => if empty ∈ˢ dom s then value A (value s empty) else X)

/-- **Source:** Jech, the union scheme in Exercise 11.1, p.152.
**Statement:** Its value at a finite sequence is the stated first-entry test, with the whole-carrier fallback.
**Proof:** Evaluate the internal graph.
**Formalization:** The finite-sequence domain premise is explicit. -/
theorem value_suslinUnionScheme {X A s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (suslinUnionScheme X A) s =
      if empty ∈ˢ dom s then value A (value s empty) else X := by
  classical
  exact value_graph_on _ _ hs

/-- **Source:** Jech, carrier bounds for Exercise 11.1's union scheme, p.152.
**Statement:** A sequence of carrier subsets induces a finite-sequence scheme of carrier subsets.
**Proof:** At a nonempty prefix the first value is a natural number; the
original sequence supplies the bound. At an empty prefix use the whole carrier.
**Formalization:** Both function domains and range inclusions are exact. -/
theorem suslinUnionScheme_function {X A : V} (hA : IsFunctionFrom A omega (power X)) :
    IsFunctionFrom (suslinUnionScheme X A) (finiteSequences omega) (power X) := by
  classical
  apply graph_isFunctionFrom
  intro s hs
  obtain ⟨n, _, hsn⟩ := mem_finiteSequences.mp hs
  by_cases hzero : empty ∈ˢ dom s
  · rw [ite_eq_left hzero]
    exact function_value_mem hA (function_value_mem hsn (hsn.2.1 ▸ hzero))
  · rw [ite_eq_right hzero]
    exact mem_power.mpr (Subset.refl X)

/-- **Source:** Jech, countable-union representation in Exercise 11.1, p.152.
**Statement:** The union scheme's Suslin value is exactly the union of the original sequence.
**Proof:** Read the branch's first coordinate in one direction; in the
other use the constant branch at the index witnessing union membership.
**Formalization:** The length-one test and the root fallback are both verified. -/
theorem suslinUnionScheme_operation {X A : V} (hA : IsFunctionFrom A omega (power X)) :
    suslinOperation X (suslinUnionScheme X A) = sUnion (ran A) := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨_, a, ha, h⟩ := mem_suslinOperation.mp hx
    have hone := vsucc_mem_omega (V := V) empty_mem_omega
    have hzero : (empty : V) ∈ˢ vsucc empty := self_mem_vsucc empty
    have hdom : empty ∈ˢ dom (bairePrefix a (vsucc empty)) :=
      (bairePrefix_function ha hone).2.1.symm ▸ hzero
    have ht := h (vsucc empty) hone
    rw [value_suslinUnionScheme (bairePrefix_mem ha hone), ite_eq_left hdom,
      bairePrefix_value ha hone hzero] at ht
    have hi := function_value_mem (mem_baireSpace.mp ha) empty_mem_omega
    exact mem_sUnion.mpr ⟨value A (value a empty),
      value_mem_ran hA.1 (hA.2.1.symm ▸ hi), ht⟩
  · intro hx
    obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup hA.1).mp hx
    have hn : n ∈ˢ (omega : V) := hA.2.1 ▸ hnD
    have hxX := mem_power.mp (function_value_mem hA hn) x hxn
    let a := graph omega (fun _ : V => n)
    have ha : a ∈ˢ (baireSpace : V) := mem_baireSpace.mpr
      (graph_isFunctionFrom (fun _ _ => hn))
    refine mem_suslinOperation.mpr ⟨hxX, a, ha, ?_⟩
    intro m hm
    rw [value_suslinUnionScheme (bairePrefix_mem ha hm)]
    by_cases hzero : empty ∈ˢ dom (bairePrefix a m)
    · rw [ite_eq_left hzero, bairePrefix_value ha hm ((bairePrefix_function ha hm).2.1 ▸ hzero)]
      rw [show value a empty = n from value_graph_on _ _ empty_mem_omega]
      exact hxn
    · rw [ite_eq_right hzero]
      exact hxX

/-- **Source:** Jech, Exercise 11.1, p.152.
**Definition:** The intersection scheme assigns the original sequence value at the prefix's length.
**Rationale:** Every complete branch runs through the same full list of tests.
**Formalization:** The length is the actual finite function domain, including natural zero. -/
noncomputable def suslinIntersectionScheme (A : V) : V :=
  graph (finiteSequences omega) (fun s => value A (dom s))

/-- **Source:** Jech, prefix values in Exercise 11.1's intersection scheme, p.152.
**Statement:** The scheme evaluated at a branch's length-n prefix gives the original nth value.
**Proof:** Evaluate the graph and use the prefix's exact domain equality.
**Formalization:** Holds for every natural length, including zero. -/
theorem suslinIntersectionScheme_prefix {A a n : V}
    (ha : a ∈ˢ (baireSpace : V)) (hn : n ∈ˢ (omega : V)) :
    value (suslinIntersectionScheme A) (bairePrefix a n) = value A n := by
  rw [suslinIntersectionScheme, value_graph_on _ _ (bairePrefix_mem ha hn),
    (bairePrefix_function ha hn).2.1]

/-- **Source:** Jech, carrier bounds in Exercise 11.1's intersection scheme, p.152.
**Statement:** The intersection scheme is an actual family of carrier subsets.
**Proof:** Every finite sequence has a natural domain, at which the original sequence is defined.
**Formalization:** The finite-domain witness supplies the correct range bound. -/
theorem suslinIntersectionScheme_function {X A : V} (hA : IsFunctionFrom A omega (power X)) :
    IsFunctionFrom (suslinIntersectionScheme A) (finiteSequences omega) (power X) := by
  apply graph_isFunctionFrom
  intro s hs
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  rw [hsn.2.1]
  exact function_value_mem hA hn

/-- **Source:** Jech, countable-intersection representation in Exercise 11.1, p.152.
**Statement:** The intersection scheme's Suslin value is exactly the relative intersection of the original sequence.
**Proof:** Every branch passes exactly the original natural-indexed tests;
the constant-zero branch witnesses membership when all tests hold.
**Formalization:** Retains the ambient carrier and handles empty values without exception. -/
theorem suslinIntersectionScheme_operation {X A : V} (hA : IsFunctionFrom A omega (power X)) :
    suslinOperation X (suslinIntersectionScheme A) = familyInter X (ran A) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, a, ha, h⟩ := mem_suslinOperation.mp hx
    refine mem_familyInter.mpr ⟨hxX, ?_⟩
    intro B hB
    obtain ⟨n, hnB⟩ := mem_ran.mp hB
    have hn : n ∈ˢ (omega : V) := hA.2.1 ▸ mem_dom.mpr ⟨B, hnB⟩
    have ht := h n hn
    rwa [suslinIntersectionScheme_prefix ha hn, value_eq_of_pair hA.1 hnB] at ht
  · intro hx
    obtain ⟨hxX, h⟩ := mem_familyInter.mp hx
    let a := graph omega (fun _ : V => empty)
    have ha : a ∈ˢ (baireSpace : V) := mem_baireSpace.mpr
      (graph_isFunctionFrom (fun _ _ => empty_mem_omega))
    refine mem_suslinOperation.mpr ⟨hxX, a, ha, ?_⟩
    intro n hn
    rw [suslinIntersectionScheme_prefix ha hn]
    exact h _ (value_mem_ran hA.1 (hA.2.1.symm ▸ hn))

/-- **Source:** Jech, Exercise 11.1, p.152.
**Statement:** Countable union and countable relative intersection are
both Suslin operations on actual normalized schemes.
**Proof:** Normalize the explicit union and intersection schemes; their
proved Suslin values are preserved by the normalization theorem.
**Formalization:** The result supplies both complete scheme graphs and exact equality with the requested operations.
**Axiom note:** No Choice premise is needed for these explicit constructions. -/
theorem exercise_11_1 {X A : V} (hA : IsFunctionFrom A omega (power X)) :
    (∃ F, IsNormalizedSuslinScheme X F ∧ sUnion (ran A) = suslinOperation X F) ∧
      (∃ G, IsNormalizedSuslinScheme X G ∧ familyInter X (ran A) = suslinOperation X G) := by
  constructor
  · refine ⟨suslinNormalize X (suslinUnionScheme X A), suslinNormalize_isNormalized _ _, ?_⟩
    rw [suslinOperation_normalize, suslinUnionScheme_operation hA]
  · refine ⟨suslinNormalize X (suslinIntersectionScheme A), suslinNormalize_isNormalized _ _, ?_⟩
    rw [suslinOperation_normalize, suslinIntersectionScheme_operation hA]

end Jech.Chapter11
