import Jech.Chapter07.FiniteAtomicAlgebras
import Jech.Chapter07.BooleanNormalForms
import Jech.Chapter07.BooleanIndexedBounds
import Jech.Chapter07.BooleanOneGeneratorExtension
import Jech.Chapter07.RegularBooleanEmbeddings

/-!
# Splitting a finite Boolean pattern

## The finite step in Exercise 7.22

A finite subalgebra divides its unit into finitely many atoms. An
element of the larger algebra can cut each of those atoms in three
ways: it can miss the atom, contain the entire atom, or contain a
proper positive part. An atomless target algebra can reproduce all
three possibilities below the corresponding target atom. This is
the extension principle needed for the countable back-and-forth
construction.

There are two distinct meanings of “atom” here. The old pieces are
atoms of the **finite subalgebra**. They need not be atoms of the
ambient algebra; indeed, in the atomless ambient algebra they can
always be split further. Similarly, a finite subalgebra has all its
own sums, and these finite sums agree with the ambient sums even
when the ambient algebra is not complete.

We specify every required proper target piece by its first index in
a supplied enumeration. This makes the finite extension a definite
internal construction. Later, least indices of finite graphs will
specify the successive stages. Neither step assumes countable
Choice.

<details class="proof" markdown="1">
<summary>Finite sums and the three splitting cases</summary>

A finite family in a subalgebra has an ambient sum that still
belongs to the subalgebra. Restricting that sum's universal property
and using uniqueness identifies it with the subalgebra's own sum.
An embedding is an isomorphism onto its range, so it carries any
finite sum to the ambient target sum of the images.

For an old atom $p$ and a new element $u$, inspect $p\cdot u$.
When it is zero choose target zero; when it is $p$ choose the
whole image of $p$. In the remaining case choose a proper positive
part of that image. Atomlessness supplies such a part, and the
least natural index naming one supplies a particular part. Thus
the chosen part is zero exactly in the first case, and fills the
target atom exactly in the second case.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {A B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, finite-subalgebra preparation for Exercise 7.22, p.87.
**Statement:** The supremum of a finite family in a subalgebra is also its ambient supremum.
**Proof:** Construct an ambient finite supremum in the subalgebra and identify it by uniqueness.
**Formalization:** Does not infer agreement of arbitrary infinite bounds from subalgebra inclusion. -/
theorem IsBooleanSubalgebra.finite_supremum_ambient
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {F a : V}
    (hfin : FiniteSet F) (hs : IsBooleanSupremum (hA.booleanAlgebra hB) F a) :
    IsBooleanSupremum hB F a := by
  obtain ⟨b, hb, hbs⟩ := (hA.finite_bounds hB hfin hs.1).1
  have he := hs.unique (hA.restrict_supremum hs.1 hb hbs)
  exact he.symm ▸ hbs

/-- **Source:** Jech, Chapter 7, finite sums in Exercise 7.22, p.87.
**Statement:** A Boolean embedding preserves every finite supremum in its ambient target.
**Proof:** Map the supremum into the range algebra and use agreement of finite subalgebra bounds.
**Formalization:** The actual image family is finite; neither algebra is assumed complete. -/
theorem IsBooleanEmbedding.map_finite_supremum {f F a : V}
    (hf : IsBooleanEmbedding hB hC f) (hfin : FiniteSet F)
    (hs : IsBooleanSupremum hB F a) :
    IsBooleanSupremum hC (image (value f) F) (value f a) :=
  hf.1.range_subalgebra.finite_supremum_ambient (finiteSet_image hfin (value f))
    (hf.toRange.map_supremum hs)

/-- **Source:** Jech, Chapter 7, finite atom decomposition in Exercise 7.22, p.87.
**Statement:** The atoms of a finite subalgebra have ambient supremum one.
**Proof:** Finite atomicity gives their supremum internally; finite-bound preservation transfers it.
**Formalization:** The atom carrier is the actual separated family of atoms of the smaller algebra. -/
theorem finiteSubalgebra_atoms_supremum
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) (hfin : FiniteSet A) :
    IsBooleanSupremum hB (booleanAtoms (hA.booleanAlgebra hB)) b1 :=
  hA.finite_supremum_ambient (finiteSet_subset hfin sep_subset)
    (finiteBooleanAlgebra_atomic hfin).atoms_dense.supremum_one

/-- **Source:** Jech, Chapter 7, reconstruction from finite atoms in Exercise 7.22, p.87.
**Statement:** An old element is the ambient supremum of the old atoms below it.
**Proof:** Atomic density gives the internal supremum, which is finite and hence ambient.
**Formalization:** The same actual atom family is used in both carriers. -/
theorem finiteSubalgebra_atomsBelow_supremum
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) (hfin : FiniteSet A)
    {a : V} (ha : a ∈ˢ A) :
    IsBooleanSupremum hB (booleanAtomsBelow (hA.booleanAlgebra hB) a) a :=
  hA.finite_supremum_ambient (finiteSet_subset hfin (Subset.trans sep_subset sep_subset))
    ((finiteBooleanAlgebra_atomic hfin).atoms_dense.supremum_below ha)

/-- **Source:** Jech, Chapter 7, specified splitting for Exercise 7.22, p.87.
**Definition:** Match an old atom's empty, full, or proper-positive intersection with the new generator.
**Rationale:** A least enumeration index specifies a proper target part when a split is required.
**Formalization:** A total set assignment using the actual target enumeration and natural ordinal leastness. -/
noncomputable def booleanAtomSplitValue (b0 c0 : V) (bm cm : V → V → V)
    (cn : V → V) (e f u p : V) : V := by
  classical
  exact if bm p u = b0 then c0 else if bm p u = p then value f p else
    value e (ordinalLeast omega (fun n => value e n ≠ c0 ∧
      BooleanLE c0 cm cn (value e n) (value f p) ∧ value e n ≠ value f p))

/-- **Source:** Jech, Chapter 7, the three atom cases in Exercise 7.22, p.87.
**Statement:** The specified target part lies below the old image and matches exactly its empty and full cases.
**Proof:** The first two clauses are direct; in the third use atomlessness and the first index of a proper positive part.
**Formalization:** No family of arbitrary witnesses is selected; the index is uniquely specified in omega.
**Axiom note:** No internal Axiom of Choice or countable Choice is assumed. -/
theorem booleanAtomSplitValue_spec
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f e u p : V}
    (hf : IsBooleanEmbedding (hA.booleanAlgebra hB) hC f)
    (hatomless : IsAtomlessBooleanAlgebra hC) (he : IsFunctionOnto e omega C)
    (hp : IsBooleanAtom (hA.booleanAlgebra hB) p) :
    let w := booleanAtomSplitValue b0 c0 bm cm cn e f u p
    w ∈ˢ C ∧ BooleanLE c0 cm cn w (value f p) ∧
      (w = c0 ↔ bm p u = b0) ∧ (w = value f p ↔ bm p u = p) := by
  classical
  have hfp := function_value_mem hf.1.function hp.1
  have hfpne := hf.value_ne_zero hp.1 hp.2.1
  change _ ∧ _ ∧ _ ∧ _
  unfold booleanAtomSplitValue
  by_cases hz : bm p u = b0
  · rw [ite_eq_left hz]
    refine ⟨hC.zero_mem, hC.zero_le hfp, ⟨fun _ => hz, fun _ => rfl⟩, ?_⟩
    constructor
    · intro hh
      exact (hfpne hh.symm).elim
    · intro hh
      exact (hp.2.1 (hh.symm.trans hz)).elim
  rw [ite_eq_right hz]
  by_cases hpfull : bm p u = p
  · rw [ite_eq_left hpfull]
    exact ⟨hfp, hC.le_refl hfp,
      ⟨fun h => (hfpne h).elim, fun h => (hz h).elim⟩,
      ⟨fun _ => hpfull, fun _ => rfl⟩⟩
  rw [ite_eq_right hpfull]
  let Q := fun n => value e n ≠ c0 ∧
    BooleanLE c0 cm cn (value e n) (value f p) ∧ value e n ≠ value f p
  obtain ⟨x, hx, hxne, hxle, hxproper⟩ :=
    atomlessBooleanAlgebra_iff_splits.mp hatomless _ hfp hfpne
  obtain ⟨n, hn, hnval⟩ := surjection_value_surjective he hx
  have hleast := ordinalLeast_spec ordinal_omega Q
    ⟨n, hn, by simpa only [Q, hnval] using And.intro hxne (And.intro hxle hxproper)⟩
  have hw := hleast.2.1
  exact ⟨function_value_mem he.1 hleast.1, hw.2.1,
    ⟨fun h => (hw.1 h).elim, fun h => (hz h).elim⟩,
    ⟨fun h => (hw.2.2 h).elim, fun h => (hpfull h).elim⟩⟩

end Jech.Chapter07
