import Jech.Chapter11.DisjointSuslinSchemes

/-!
# A cylinder image is the union of its immediate continuations

The image scheme of a Baire map records all outputs still possible
after a finite prefix. Every infinite branch extending that prefix
has a next natural entry. Therefore its cylinder is exactly the union
of the cylinders of all one-coordinate extensions. Taking images
gives the decomposition used in the analytic-regularity argument:

$$A_s=\bigcup_{n\in\omega}A_{s^\frown n}. \tag{11.17}$$

This equality concerns the original cylinder images. Closing the
values is a separate operation; the formula does not assert that
closure commutes with this countable union. Keeping both schemes
explicit is essential later when envelopes lie between an image
value and its closure.

<details class="proof" markdown="1">
<summary>Proof of the child-union identity</summary>

Given a branch extending $s$, read its value at the natural ordinal
$\operatorname{dom}(s)$. Adjoining that one pair to $s$ gives the
child cylinder containing the branch. Conversely, every child graph
contains its parent, so every branch extending a child extends the
parent. This proves the cylinder union identity. The same witness
branch proves the identity after applying the original function's
value map. Finally, the exact graph evaluations identify those images
with the corresponding values of the image scheme.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, one-coordinate extensions in (11.17), p.150.
**Statement:** Appending one natural value to a finite natural sequence
produces a finite natural sequence of successor length.
**Proof:** The proved append graph has the successor domain; every old
range value was natural and the new value is natural by hypothesis.
**Formalization:** Uses the existing sequence encoding and the actual finite-sequence carrier. -/
theorem finiteSequence_append_natural {s k : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (hk : k ∈ˢ (omega : V)) :
    sequenceAppend s (dom s) k ∈ˢ finiteSequences (omega : V) := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  have hseq : IsSequence s n := ⟨ordinal_natural hn, hsn.1, hsn.2.1⟩
  rw [hsn.2.1]
  refine mem_finiteSequences.mpr ⟨vsucc n, vsucc_mem_omega hn,
    (hseq.append k).2.1, (hseq.append k).2.2, ?_⟩
  intro y hy
  obtain ⟨i, hiy⟩ := mem_ran.mp hy
  rcases kpair_mem_sequenceAppend.mp hiy with hold | ⟨_, rfl⟩
  · exact hsn.2.2 y (mem_ran.mpr ⟨i, hold⟩)
  · exact hk

/-- **Source:** Jech, the cylinder decomposition used in (11.17), p.150.
**Statement:** A finite-prefix cylinder is exactly the union of all its one-coordinate child cylinders.
**Proof:** Read the next coordinate of each branch; conversely each child graph contains its parent.
**Formalization:** The union is indexed by an actual Replacement image of omega. -/
theorem baireCylinder_children_union {s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    baireCylinder s = sUnion (image
      (fun k => baireCylinder (sequenceAppend s (dom s) k)) omega) := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨haN, hsa⟩ := mem_baireCylinder.mp ha
    have haF := mem_baireSpace.mp haN
    have hnD : dom s ∈ˢ (omega : V) := hsn.2.1.symm ▸ hn
    let k := value a (dom s)
    have hk : k ∈ˢ (omega : V) := function_value_mem haF hnD
    refine mem_sUnion.mpr ⟨baireCylinder (sequenceAppend s (dom s) k),
      mem_image.mpr ⟨k, hk, rfl⟩, mem_baireCylinder.mpr ⟨haN, ?_⟩⟩
    intro p hp
    rcases mem_binUnion.mp hp with hp | hp
    · exact hsa p hp
    · rw [mem_sing.mp hp]
      exact pair_value_mem haF.1 (haF.2.1.symm ▸ hnD)
  · intro ha
    obtain ⟨B, hB, haB⟩ := mem_sUnion.mp ha
    obtain ⟨k, _, rfl⟩ := mem_image.mp hB
    obtain ⟨haN, hchild⟩ := mem_baireCylinder.mp haB
    exact mem_baireCylinder.mpr ⟨haN, fun p hp => hchild p (mem_binUnion.mpr (Or.inl hp))⟩

/-- **Source:** Jech, image decomposition in (11.17), p.150.
**Statement:** The image of a finite-prefix cylinder is the union of the images of its child cylinders.
**Proof:** Keep the same preimage branch while applying the proved cylinder-union equality in either direction.
**Formalization:** This pure image identity does not require an extra continuity or selection hypothesis. -/
theorem baireCylinder_image_children_union {s f : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    image (value f) (baireCylinder s) = sUnion (image
      (fun k => image (value f) (baireCylinder (sequenceAppend s (dom s) k))) omega) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [baireCylinder_children_union hs] at ha
    obtain ⟨B, hB, haB⟩ := mem_sUnion.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hB
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨k, hk, rfl⟩,
      mem_image.mpr ⟨a, haB, rfl⟩⟩
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hB
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hxB
    apply mem_image.mpr
    refine ⟨a, ?_, rfl⟩
    rw [baireCylinder_children_union hs]
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨k, hk, rfl⟩, ha⟩

/-- **Source:** Jech, the cylinder-image child-union equation (11.17), p.150.
**Statement:** Every value of the actual image scheme equals the union
of all its one-coordinate successor values.
**Proof:** Evaluate the scheme on the parent and each proved finite child,
then use the exact cylinder-image union identity.
**Formalization:** The right side is the range union of an actual omega-indexed graph. -/
theorem baireImageScheme_children {s f : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (baireImageScheme f) s = sUnion (ran (graph omega
      (fun k => value (baireImageScheme f) (sequenceAppend s (dom s) k)))) := by
  rw [value_baireImageScheme hs, baireCylinder_image_children_union hs, ran_graph_eq_image]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hB
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨k, hk, rfl⟩,
      (value_baireImageScheme (finiteSequence_append_natural hs hk)).symm ▸ hxB⟩
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hB
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨k, hk, rfl⟩,
      (value_baireImageScheme (finiteSequence_append_natural hs hk)) ▸ hxB⟩

end Jech.Chapter11
