import Jech.Chapter07.BooleanNormalForms
import Jech.Chapter05.ChoicePrinciple

/-!
# Normal forms as internal finite sequences

## Making every finite expression a set-coded object

The finite-set proof gives the desired algebraic representation.
To recover the book's sequence notation, let a code $q$ be a
finite sequence whose entries are finite sequences of literals.
Each inner sequence describes one product, and the outer
sequence describes the sum of those products. Its value is

$$\operatorname{val}(q)=
\sum\left\{\prod\operatorname{ran}(s):s\in\operatorname{ran}(q)\right\}.$$

Both levels are actual function graphs with finite ordinal
domains. Their ranges are finite internal sets, so all displayed
sums and products exist in every Boolean algebra. Repeated
literals or repeated monomials cause no problem, since meet
and join are idempotent.

There is a small selection issue in converting the earlier
proof to one code. For each of its finitely many monomials,
there is at least one inner sequence describing its factors.
We form the set of all suitable inner sequences for each
monomial. This is a finite family of nonempty sets, so the
proved finite-family choice theorem supplies an internal
selection function without assuming the Axiom of Choice.
An outer finite sequence then enumerates the selected codes.

<details class="proof" markdown="1">
<summary>Exact finite-sequence bridge</summary>

Every internal finite subset is the range of a finite sequence,
by its finite counting bijection. Apply this first to a supplied
monomial's literal factors. This proves each code fibre nonempty.
The fibres form a finite image of the finite summand family,
so finite choice selects one code in each fibre.

The finite set of selected codes lies in the finite-sequence
carrier of literals. Enumerate that set by another finite
sequence $q$. The image of its range under monomial evaluation
is exactly the original summand family: every selected code
has its prescribed value, and every original summand has one
selected code. Therefore the outer value is the original sum.

Conversely, the range of every inner sequence is a finite
literal family, hence its value is a monomial. The outer range
is finite, and its image values form a finite monomial family.
Its sum is a normal form and belongs to the generated algebra.
Thus the bridge is an equivalence, with existence of the codes
proved from generated membership.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, finite expression notation in Exercise 7.18, p.87.
**Definition:** A normal-form code is an internal finite sequence of internal finite literal sequences.
**Rationale:** Makes both displayed finite index levels actual set-coded functions.
**Formalization:** Uses the established internal finiteSequences carrier twice. -/
def IsBooleanNormalFormCode
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (X q : V) : Prop :=
  q ∈ˢ finiteSequences (finiteSequences (booleanLiterals neg X))

/-- **Source:** Jech, Chapter 7, evaluation of the finite expression in Exercise 7.18, p.87.
**Definition:** Sum the products of the ranges of all inner sequences in the outer range.
**Rationale:** The products and sum are insensitive to repeated entries and their ordering.
**Formalization:** An actual internal image followed by the proved Boolean sum assignment. -/
noncomputable def booleanNormalFormValue
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (q : V) : V :=
  booleanSum hB (image (fun s => booleanProduct hB (ran s)) (ran q))

/-- **Source:** Jech, Chapter 7, soundness of internal expression codes for Exercise 7.18, p.87.
**Statement:** Every normal-form code evaluates to a member of the actual normal-form carrier.
**Proof:** Each inner range is a finite literal set, and the outer image is a finite family of their product values.
**Formalization:** The finite range theorems establish existence of all bounds without completeness. -/
theorem booleanNormalFormCode_value {X q : V} (hq : IsBooleanNormalFormCode hB X q) :
    booleanNormalFormValue hB q ∈ˢ booleanNormalForms hB X := by
  have houter := mem_finiteSubsets.mp (finiteSequence_range_mem hq)
  refine mem_booleanNormalForms.mpr
    ⟨image (fun s => booleanProduct hB (ran s)) (ran q), ?_,
      finiteSet_image houter.2 _, rfl⟩
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
  have hinner := mem_finiteSubsets.mp (finiteSequence_range_mem (houter.1 s hs))
  exact mem_booleanMonomials.mpr ⟨ran s, hinner.1, hinner.2, rfl⟩

/-- **Source:** Jech, Chapter 7, completeness of the expression-code bridge for Exercise 7.18, p.87.
**Statement:** Every normal-form value has an actual finite sequence of finite literal sequences representing it.
**Proof:** Enumerate each individually supplied finite factor family, select codes from the finite family of nonempty fibres, and enumerate the selected code set.
**Formalization:** Proves exact equality of the monomial-value image with the original summand family.
**Axiom note:** Only the proved finite-family choice theorem is used; no internal AC hypothesis occurs. -/
theorem booleanNormalForm_code_exists {X x : V} (hx : x ∈ˢ booleanNormalForms hB X) :
    ∃ q, IsBooleanNormalFormCode hB X q ∧ x = booleanNormalFormValue hB q := by
  obtain ⟨F, hF, hfin, he⟩ := mem_booleanNormalForms.mp hx
  let S := finiteSequences (booleanLiterals neg X)
  let fibre := fun y => sep S (fun s => booleanProduct hB (ran s) = y)
  have hnonempty : ∀ y, y ∈ˢ F → ∃ s, s ∈ˢ fibre y := by
    intro y hy
    obtain ⟨K, hK, hfinK, heK⟩ := mem_booleanMonomials.mp (hF y hy)
    obtain ⟨s, hs, hrs⟩ := finiteSequence_range_surjective (mem_finiteSubsets.mpr ⟨hK, hfinK⟩)
    refine ⟨s, mem_sep.mpr ⟨hs, ?_⟩⟩
    rw [hrs]
    exact heK.symm
  have hne : ¬ (empty : V) ∈ˢ image fibre F := by
    intro hh
    obtain ⟨y, hy, hyE⟩ := mem_image.mp hh
    obtain ⟨s, hs⟩ := hnonempty y hy
    exact not_mem_empty s (hyE.symm ▸ hs)
  obtain ⟨c, hc⟩ := choice_function_finite (finiteSet_image hfin fibre) hne
  have hsel : ∀ y, y ∈ˢ F → value c (fibre y) ∈ˢ fibre y :=
    fun y hy => hc.2.2 _ (mem_image.mpr ⟨y, hy, rfl⟩)
  let E := image (fun y => value c (fibre y)) F
  have hES : E ⊆ˢ S := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact (mem_sep.mp (hsel y hy)).1
  have hEfin : FiniteSet E := finiteSet_image hfin _
  obtain ⟨q, hq, hrq⟩ := finiteSequence_range_surjective (mem_finiteSubsets.mpr ⟨hES, hEfin⟩)
  have himage : image (fun s => booleanProduct hB (ran s)) (ran q) = F := by
    rw [hrq]
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨s, hs, he⟩ := mem_image.mp hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hs
      rw [(mem_sep.mp (hsel z hz)).2] at he
      exact he.symm ▸ hz
    · intro hy
      exact mem_image.mpr ⟨value c (fibre y), mem_image.mpr ⟨y, hy, rfl⟩,
        (mem_sep.mp (hsel y hy)).2.symm⟩
  refine ⟨q, hq, ?_⟩
  unfold booleanNormalFormValue
  rw [himage]
  exact he

/-- **Source:** Jech, Chapter 7, exact sequence formulation of Exercise 7.18, p.87.
**Statement:** Generated-algebra membership is equivalent to having an actual internal normal-form code with that value.
**Proof:** Combine the proved normal-form carrier equality with both directions of the finite-sequence bridge.
**Formalization:** Existence of a representation is a conclusion, not an assumption on the generated member. -/
theorem generatedBooleanSubalgebra_iff_code {X x : V} (hX : X ⊆ˢ B) :
    x ∈ˢ generatedBooleanSubalgebra B zero one join meet neg X ↔
      ∃ q, IsBooleanNormalFormCode hB X q ∧ x = booleanNormalFormValue hB q := by
  rw [generatedBooleanSubalgebra_normalForms (hB := hB) hX]
  constructor
  · exact booleanNormalForm_code_exists
  · rintro ⟨q, hq, rfl⟩
    exact booleanNormalFormCode_value hq

/-- **Source:** Jech, Chapter 7, explicit finite indices in Exercise 7.18, p.87.
**Statement:** Every generated member has a finite ordinal length and an actual function assigning a finite literal sequence to each summand position, with the exact sum-of-products value.
**Proof:** Unpack the outer finite-sequence domain in the established code-existence theorem.
**Formalization:** Both outer and inner functions are actual internal sets, and zero-length expressions retain the prescribed empty-bound conventions. -/
theorem exercise_7_18_sequences {X x : V} (hX : X ⊆ˢ B)
    (hx : x ∈ˢ generatedBooleanSubalgebra B zero one join meet neg X) :
    ∃ n, n ∈ˢ omega ∧ ∃ q,
      IsFunctionFrom q n (finiteSequences (booleanLiterals neg X)) ∧
      x = booleanNormalFormValue hB q := by
  obtain ⟨q, hq, he⟩ := (generatedBooleanSubalgebra_iff_code (hB := hB) hX).mp hx
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hq
  exact ⟨n, hn, q, hfn, he⟩

end Jech.Chapter07
