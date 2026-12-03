import Jech.Chapter11.AnalyticFamilies

/-!
# Separating two sets by a Borel set

A Borel separator for $A$ and $B$ is a Borel subset $D$ of the
ambient space such that $A\subseteq D$ and $B\subseteq X\setminus D$.
It records a Borel decision that accepts every point of $A$ and
rejects every point of $B$. Reversing that decision gives a separator
in the opposite direction.

The key countable combination law is simple but essential. Suppose
$A=\bigcup_n A_n$ and $B=\bigcup_m B_m$, and every pair $A_n,B_m$
has a Borel separator $D_{n,m}$. Then

$$D=\bigcup_{n\in\omega}\bigcap_{m\in\omega}D_{n,m}$$

separates $A$ from $B$. This is where the chapter's Countable Choice
assumption enters the separation proof: one must select a whole
countable array of separators. The possible separators are bounded
by the actual Borel family, and the array is indexed by the actual
countable product $\omega\times\omega$.

<details class="proof" markdown="1">
<summary>Proof of the countable combination law</summary>

Use one bijection between the index product and the natural numbers
to apply bounded Countable Choice. This gives an actual internal
separator graph on pairs of natural numbers. Each row intersection
is Borel, and their countable union is Borel. A point of $A_n$
belongs to every separator in row $n$, hence to the union. A point
of $B_m$ is excluded by the $m$th separator of every row, so it
belongs to none of the row intersections. These two inclusions are
exactly the separator property.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Borel separation preceding Lemma 11.11, pp.145–146.
**Definition:** A Borel separator contains the first set and excludes the second inside the ambient carrier.
**Rationale:** Expresses the exact separation property proved for disjoint analytic sets.
**Formalization:** The separator is an actual member of the existing Borel family. -/
def IsBorelSeparated (T X A B : V) : Prop :=
  ∃ D, IsBorel T X D ∧ A ⊆ˢ D ∧ B ⊆ˢ diff X D

/-- **Source:** Jech, symmetry of Borel separation, pp.145–146.
**Statement:** Reversing the two sets preserves Borel separability.
**Proof:** Complement the separator and use its carrier bound to simplify the double complement.
**Formalization:** Relative complements remain in the same actual Borel algebra. -/
theorem IsBorelSeparated.symm {T X A B : V} (h : IsBorelSeparated T X A B) :
    IsBorelSeparated T X B A := by
  obtain ⟨D, hD, hAD, hBD⟩ := h
  refine ⟨diff X D, (borel_isSigmaAlgebra T X).complement_mem hD, hBD, ?_⟩
  rw [relativeComplement_involution hD.subset]
  exact hAD

/-- **Source:** Jech, restricting separated sets in Lemma 11.11, p.146.
**Statement:** Subsets of two Borel-separated sets remain Borel-separated.
**Proof:** Retain the same Borel separator and compose the two containment proofs.
**Formalization:** No new separator selection is required. -/
theorem IsBorelSeparated.mono {T X A B C D : V}
    (h : IsBorelSeparated T X A B) (hCA : C ⊆ˢ A) (hDB : D ⊆ˢ B) :
    IsBorelSeparated T X C D := by
  obtain ⟨E, hE, hAE, hBE⟩ := h
  exact ⟨E, hE, Subset.trans hCA hAE, Subset.trans hDB hBE⟩

/-- **Source:** Jech, the empty case of Lemma 11.11, p.146.
**Statement:** The empty set is Borel-separated from every carrier subset.
**Proof:** Use the empty Borel separator.
**Formalization:** Supplies the boundary used when an analytic set has no Baire parametrization. -/
theorem empty_borelSeparated {T X B : V} (hB : B ⊆ˢ X) :
    IsBorelSeparated T X empty B := by
  refine ⟨empty, (borel_isSigmaAlgebra T X).toIsSetAlgebra.empty_mem, empty_subset _, ?_⟩
  intro x hx
  exact mem_diff.mpr ⟨hB x hx, not_mem_empty x⟩

/-- **Source:** Jech, countable array selection in the proof of Lemma 11.11, p.146.
**Statement:** Bounded Countable Choice applies to any one supplied countable index carrier.
**Proof:** Invert one bijection with omega, select the natural-indexed
witnesses, and transport their graph back to the original indices.
**Formalization:** The witness bound and relation are explicit; this is reindexing of the chapter's CountableChoice premise. -/
theorem countableChoice_select_countable (hCC : CountableChoice V) {I : V}
    (hI : CountableSet I) (A : V) (R : V → V → Prop)
    (hne : ∀ i, i ∈ˢ I → ∃ x, x ∈ˢ A ∧ R i x) :
    ∃ F, IsFunctionFrom F I A ∧ ∀ i, i ∈ˢ I → R i (value F i) := by
  obtain ⟨e, he⟩ := hI
  have hi := inverse_isBijectionFrom he
  obtain ⟨G, hG, hsel⟩ := hCC.select A
    (fun n x => R (value (Jech.Chapter01.inverse e) n) x)
    (fun _ hn => hne _ (function_value_mem hi.1 hn))
  refine ⟨graph I (fun i => value G (value e i)),
    graph_isFunctionFrom (fun _ hiI => function_value_mem hG (function_value_mem he.1 hiI)), ?_⟩
  intro i hiI
  rw [value_graph_on _ _ hiI]
  have h := hsel (value e i) (function_value_mem he.1 hiI)
  rwa [bijection_inverse_value he hiI] at h

/-- **Source:** Jech, the row intersections of the separator array, p.146.
**Definition:** Intersect all separators in one row of an actual pair-indexed graph.
**Rationale:** A row intersection accepts the corresponding first-family set while rejecting every second-family set.
**Formalization:** The relative intersection is over an actual omega-indexed image. -/
noncomputable def borelSeparatorRow (X D n : V) : V :=
  familyInter X (image (fun m => value D (kpair n m)) omega)

/-- **Source:** Jech, Borelness of the row intersections in Lemma 11.11, p.146.
**Statement:** A row intersection of a Borel separator array is Borel.
**Proof:** Form its actual natural-indexed value graph and apply Borel countable-intersection closure.
**Formalization:** The pair-indexed function bound supplies every row value. -/
theorem borelSeparatorRow_borel {T X D n : V}
    (hD : IsFunctionFrom D (prod omega omega) (borelSets T X)) (hn : n ∈ˢ (omega : V)) :
    IsBorel T X (borelSeparatorRow X D n) := by
  have hrow : IsFunctionFrom (graph omega (fun m => value D (kpair n m))) omega (borelSets T X) :=
    graph_isFunctionFrom (fun _ hm => function_value_mem hD (kpair_mem_prod.mpr ⟨hn, hm⟩))
  have h := borel_countable_inter hrow
  rwa [ran_graph_eq_image] at h

/-- **Source:** Jech, the preliminary countable-union observation in Lemma 11.11, p.146.
**Statement:** If every pair of terms from two countable carrier-subset
families is Borel-separated, their two unions are Borel-separated.
**Proof:** Select the bounded separator array and take the countable union
of its countable row intersections; verify the accepting and rejecting inclusions.
**Formalization:** The full array, row families, and final separator are actual internal sets.
**Axiom note:** Exactly the explicit CountableChoice premise selects the countable array. -/
theorem borelSeparated_countable_unions (hCC : CountableChoice V) {T X A B : V}
    (hA : IsFunctionFrom A omega (power X)) (hB : IsFunctionFrom B omega (power X))
    (hsep : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) →
      IsBorelSeparated T X (value A n) (value B m)) :
    IsBorelSeparated T X (sUnion (ran A)) (sUnion (ran B)) := by
  obtain ⟨D, hD, hchoice⟩ := countableChoice_select_countable hCC omega_square_equinumerous
    (borelSets T X) (fun p C => value A (pairFirst p) ⊆ˢ C ∧
      value B (pairSecond p) ⊆ˢ diff X C) (by
        intro p hp
        obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod.mp hp
        simpa only [pairFirst_kpair, pairSecond_kpair, IsBorelSeparated, IsBorel] using hsep n hn m hm)
  have harray : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) →
      value A n ⊆ˢ value D (kpair n m) ∧ value B m ⊆ˢ diff X (value D (kpair n m)) := by
    intro n hn m hm
    simpa only [pairFirst_kpair, pairSecond_kpair] using hchoice _ (kpair_mem_prod.mpr ⟨hn, hm⟩)
  have hrows : IsFunctionFrom (graph omega (borelSeparatorRow X D)) omega (borelSets T X) :=
    graph_isFunctionFrom (fun _ hn => borelSeparatorRow_borel hD hn)
  have hfinal := borel_countable_union hrows
  rw [ran_graph_eq_image] at hfinal
  refine ⟨sUnion (image (borelSeparatorRow X D) omega), hfinal, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup hA.1).mp hx
    have hn := hA.2.1 ▸ hnD
    refine mem_sUnion.mpr ⟨borelSeparatorRow X D n, mem_image.mpr ⟨n, hn, rfl⟩,
      mem_familyInter.mpr ⟨mem_power.mp (function_value_mem hA hn) x hxn, ?_⟩⟩
    intro C hC
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hC
    exact (harray n hn m hm).1 x hxn
  · intro x hx
    obtain ⟨m, hmD, hxm⟩ := (mem_sequenceSup hB.1).mp hx
    have hm := hB.2.1 ▸ hmD
    refine mem_diff.mpr ⟨mem_power.mp (function_value_mem hB hm) x hxm, ?_⟩
    intro hxin
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hxin
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hC
    have hrow := (mem_familyInter.mp hxC).2 _ (mem_image.mpr ⟨m, hm, rfl⟩)
    exact (mem_diff.mp ((harray n hn m hm).2 x hxm)).2 hrow

end Jech.Chapter11
