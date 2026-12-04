import Jech.Chapter02.Sequences

/-!
# Finite-sequence sets

A finite sequence in an internal set is a function on a natural ordinal
with values in that set. The union of the corresponding function spaces
contains all lengths, including zero.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, Exercises 3.4 and 3.6, p. 34.
**Definition:** The set of finite sequences in a carrier is the union of
the function spaces from its natural-number lengths.
**Rationale:** Each member is an actual function with its exact finite domain.
**Formalization:** Replacement over omega followed by Union constructs the
internal set of function graphs. -/
noncomputable def finiteSequences (X : V) : V :=
  sUnion (image (fun n => functionSet n X) omega)

/-- **Source:** Jech, Chapter 3, Exercises 3.4 and 3.6, p. 34.
**Statement:** A member of the finite-sequence carrier is exactly a
function from some natural ordinal into the stated carrier.
**Proof:** Unpack the union, image, and function-space membership rules.
**Formalization:** Supplies both construction and elimination for the exact graph carrier. -/
theorem mem_finiteSequences {X f : V} :
    f ∈ˢ finiteSequences X ↔ ∃ n, n ∈ˢ (omega : V) ∧ IsFunctionFrom f n X := by
  constructor
  · intro hf
    obtain ⟨Y, hY, hfY⟩ := mem_sUnion.mp hf
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hY
    exact ⟨n, hn, mem_functionSet.mp hfY⟩
  · rintro ⟨n, hn, hf⟩
    exact mem_sUnion.mpr ⟨functionSet n X, mem_image.mpr ⟨n, hn, rfl⟩,
      mem_functionSet.mpr hf⟩

end Jech.Chapter03
