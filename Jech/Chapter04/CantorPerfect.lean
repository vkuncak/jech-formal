import Jech.Chapter04.CantorSpace
import Jech.Chapter04.CantorBendixson

/-!
# No binary sequence is isolated

## A finite observation always leaves another choice

A basic neighborhood in Cantor space specifies only finitely many
binary digits. At the next position there are still two choices,
zero and one. Complete each of those longer prefixes by zeros.
The resulting infinite sequences lie in the original neighborhood
and differ at the newly specified coordinate.

Consequently no point of Cantor space is isolated. Every open
neighborhood contains a basic prefix neighborhood, and that basic
neighborhood contains at least two distinct points. Together with
nonemptiness and closedness of the whole carrier in itself, this
makes Cantor space a perfect space in the chapter's nonempty sense.

<details class="proof" markdown="1">
<summary>Proof that every neighborhood contains another point</summary>

Append zero and one to the given finite binary prefix. Each successor
is a valid finite binary sequence and has a specified zero completion.
If the two completions were equal, the same function would have both
zero and one as its value at the prefix length. Functionality and the
distinctness of zero and one rule this out. Both successor cylinders
are contained in the original cylinder. At least one of the two
completions therefore differs from any prescribed point in that
neighborhood.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Cantor-space perfectness used in Exercises 4.7 and 4.19,
p.45. **Statement:** Every finite binary cylinder contains two distinct infinite points.
**Proof:** Append opposite bits and use the specified zero completions;
functionality distinguishes their new coordinate values.
**Formalization:** Both witnesses are actual internal binary function graphs. -/
theorem cantorCylinder_two_points {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    ∃ f g, f ∈ˢ cantorCylinder s ∧ g ∈ˢ cantorCylinder s ∧ f ≠ g := by
  have hs0 := binarySequence_append hs (mem_two_iff.mpr (Or.inl rfl))
  have hs1 := binarySequence_append hs (mem_two_iff.mpr (Or.inr rfl))
  obtain ⟨f, hf0⟩ := cantorCylinder_inhabited hs0
  obtain ⟨g, hg1⟩ := cantorCylinder_inhabited hs1
  have hchildren := cantorCylinder_children hs
  refine ⟨f, g, hchildren.symm ▸ mem_binUnion.mpr (Or.inl hf0),
    hchildren.symm ▸ mem_binUnion.mpr (Or.inr hg1), ?_⟩
  intro he
  have hf := mem_cantorCylinder.mp hf0
  have hg := mem_cantorCylinder.mp hg1
  have hzero : kpair (dom s) empty ∈ˢ f :=
    hf.2 _ (kpair_mem_sequenceAppend.mpr (Or.inr ⟨rfl, rfl⟩))
  have hone : kpair (dom s) (vsucc empty) ∈ˢ f :=
    he.symm ▸ hg.2 _ (kpair_mem_sequenceAppend.mpr (Or.inr ⟨rfl, rfl⟩))
  have hz := value_eq_of_pair (mem_cantorSpace.mp hf.1).1 hzero
  have ho := value_eq_of_pair (mem_cantorSpace.mp hf.1).1 hone
  exact vsucc_ne_empty empty (ho.symm.trans hz)

/-- **Source:** Jech, Chapter 4, perfect Cantor-space example, pp.44–45.
**Statement:** Every Cantor point is a limit point of the whole Cantor carrier.
**Proof:** Refine a neighborhood to a finite prefix cylinder and use its two distinct points.
**Formalization:** The resulting witness belongs to the given open set and differs from the original graph. -/
theorem cantor_every_point_limit {f : V} (hf : f ∈ˢ (cantorSpace : V)) :
    IsLimitPoint cantorTopology cantorSpace cantorSpace f := by
  classical
  refine ⟨hf, ?_⟩
  intro U hU hfU
  obtain ⟨n, hn, hsub⟩ := cantor_open_prefix hU hfU
  obtain ⟨g, h, hg, hh, hne⟩ := cantorCylinder_two_points (cantorPrefix_mem hf hn)
  by_cases hgf : g = f
  · exact ⟨h, hsub h hh, (mem_cantorCylinder.mp hh).1,
      fun hhf => hne (hgf.trans hhf.symm)⟩
  · exact ⟨g, hsub g hg, (mem_cantorCylinder.mp hg).1, hgf⟩

/-- **Source:** Jech, Chapter 4, nonempty perfect Cantor-space example,
pp.44–45. **Statement:** The whole Cantor carrier is a perfect subset of itself.
**Proof:** It is nonempty, the whole space is closed, and every point is a limit point.
**Formalization:** Preserves the chapter's nonempty convention for perfect sets. -/
theorem cantor_perfect : IsPerfectSet (cantorTopology : V) cantorSpace cantorSpace :=
  ⟨nonempty_iff_ne_empty.mp cantor_inhabited, cantor_isTopology.closed_whole,
    fun _ hf => cantor_every_point_limit hf⟩

end Jech.Chapter04
