import Jech.Chapter11.ProductMaps

/-!
# Coding a selected component and its witness

## The parameter for a countable union

A witness for membership in $\bigcup_n A_n$ consists of two
pieces of information: a natural number $n$ naming the component,
and a parameter witnessing membership in $A_n$. We encode both
in one Baire point $c$. Its zeroth row is the original witness,
and the first entry of its first row is the component number:

$$\operatorname{index}(c)=c_{(1)}(0).$$

Every pair of a natural number and a Baire witness has such a code.
Moreover, fixing the selected index is an open condition on the code.
This last fact is essential when proving that the witness relation
for the union is closed: near a proposed counterexample, keep the
component index fixed and use the complement of that component's
closed relation.

<details class="proof" markdown="1">
<summary>Proof of the coding and open-index facts</summary>

Give row zero the chosen witness and give every other row the
constant sequence with value $n$. The fixed flattening map converts
this actual row family to a Baire point. Its inverse equations
recover row zero and row one, hence also the specified index.
The index fibre is the preimage, under the continuous first-row
map, of a basic condition fixing coordinate zero. It is therefore open.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the selected union component c_(1)(0) in Lemma 11.6, p.143.
**Definition:** Read coordinate zero of row one of a Baire parameter.
**Rationale:** This natural number names the selected component in a countable union.
**Formalization:** Both coordinate readings use the fixed internal row decoder. -/
noncomputable def baireUnionIndex (c : V) : V := value (baireRow c (vsucc empty)) empty

/-- **Source:** Jech, component indices in the countable-union projection construction, p.143.
**Statement:** Every Baire parameter selects an actual natural component index.
**Proof:** Row one is a Baire point and its zeroth coordinate is a natural.
**Formalization:** Both internal indices are proved members of omega. -/
theorem baireUnionIndex_mem {c : V} (hc : c ∈ˢ (baireSpace : V)) :
    baireUnionIndex c ∈ˢ (omega : V) :=
  function_value_mem (mem_baireSpace.mp
    (baireRow_mem hc (vsucc_mem_omega empty_mem_omega))) empty_mem_omega

/-- **Source:** Jech, locally fixing the selected closed relation in Lemma 11.6, p.143.
**Definition:** The parameter fibre whose selected component index equals n.
**Rationale:** The union witness relation varies continuously over these open fibres.
**Formalization:** An actual preimage under the continuous row graph. -/
noncomputable def baireUnionIndexCell (n : V) : V :=
  inverseImage (baireRowMap (vsucc empty)) (observationCell baireSpace value empty n)

/-- **Source:** Jech, the selected-index condition in the union proof, p.143.
**Statement:** Index-fibre membership is exactly being a Baire point with the stated index.
**Proof:** Expand the preimage and evaluate the row graph.
**Formalization:** No extra constraint is imposed on other parameter coordinates. -/
theorem mem_baireUnionIndexCell {n c : V} :
    c ∈ˢ baireUnionIndexCell n ↔ c ∈ˢ (baireSpace : V) ∧ baireUnionIndex c = n := by
  constructor
  · intro hc
    obtain ⟨hcN, hrow⟩ := (preimage_mem_iff
      (baireRowMap_continuous (vsucc_mem_omega (empty_mem_omega (V := V)))).1).mp hc
    have he := (mem_observationCell.mp hrow).2
    rw [value_baireRowMap hcN] at he
    exact ⟨hcN, he⟩
  · rintro ⟨hcN, he⟩
    apply (preimage_mem_iff
      (baireRowMap_continuous (vsucc_mem_omega (empty_mem_omega (V := V)))).1).mpr
    refine ⟨hcN, ?_⟩
    rw [value_baireRowMap hcN]
    exact mem_observationCell.mpr
      ⟨baireRow_mem hcN (vsucc_mem_omega empty_mem_omega), he⟩

/-- **Source:** Jech, closedness of the union witness relation, p.143.
**Statement:** Fixing the selected natural component index is a Baire-open condition.
**Proof:** Pull the basic zeroth-coordinate condition back through the continuous row-one map.
**Formalization:** The selected value is explicitly a natural. -/
theorem baireUnionIndexCell_open {n : V} (hn : n ∈ˢ (omega : V)) :
    baireUnionIndexCell n ∈ˢ (baireTopology : V) :=
  (baireRowMap_continuous (vsucc_mem_omega (empty_mem_omega (V := V)))).2 _
    (baire_coordinate_open empty_mem_omega hn)

/-- **Source:** Jech, simultaneous coding of a component and witness, p.143.
**Definition:** Put the witness in row zero and the constant selected index in every later row.
**Rationale:** Row zero and the first entry of row one carry the two required pieces of information.
**Formalization:** A graph of actual Baire graphs, bounded by the hypotheses below. -/
noncomputable def baireUnionRows (n a : V) : V := by
  classical
  exact graph omega (fun i => if i = empty then a else graph omega (fun _ => n))

/-- **Source:** Jech, existence of the row family for a union witness, p.143.
**Statement:** A natural selected index and a Baire witness form an actual countable Baire family.
**Proof:** The zeroth row is the supplied Baire point; every other row is constant natural-valued.
**Formalization:** Verifies both nested function-space carrier conditions. -/
theorem baireUnionRows_function {n a : V} (hn : n ∈ˢ (omega : V))
    (ha : a ∈ˢ (baireSpace : V)) : IsFunctionFrom (baireUnionRows n a) omega baireSpace := by
  classical
  apply graph_isFunctionFrom
  intro i _
  by_cases hi : i = empty
  · rw [ite_eq_left hi]
    exact ha
  · rw [ite_eq_right hi]
    exact mem_baireSpace.mpr (graph_isFunctionFrom (fun _ _ => hn))

/-- **Source:** Jech, the combined parameter c in the union proof of Lemma 11.6, p.143.
**Definition:** Flatten the prescribed union rows into one Baire point.
**Rationale:** Turns an existential component and existential witness into one parameter.
**Formalization:** Uses the previously checked internal flattening graph. -/
noncomputable def baireUnionCode (n a : V) : V := baireCodeRows (baireUnionRows n a)

/-- **Source:** Jech, the combined union witness carrier, p.143.
**Statement:** The specified combined parameter is a Baire point.
**Proof:** Its prescribed row family belongs to the countable Baire product.
**Formalization:** Requires only the given component and witness, with no Choice principle. -/
theorem baireUnionCode_mem {n a : V} (hn : n ∈ˢ (omega : V)) (ha : a ∈ˢ (baireSpace : V)) :
    baireUnionCode n a ∈ˢ (baireSpace : V) := baireCodeRows_mem (baireUnionRows_function hn ha)

/-- **Source:** Jech, recovery of the witness c_(0) in Lemma 11.6, p.143.
**Statement:** Row zero of the combined code is the original Baire witness.
**Proof:** Recover the prescribed row family and evaluate its zero branch.
**Formalization:** Exact equality of actual Baire graphs. -/
theorem baireUnionCode_firstRow {n a : V} (hn : n ∈ˢ (omega : V))
    (ha : a ∈ˢ (baireSpace : V)) : baireRow (baireUnionCode n a) empty = a := by
  classical
  rw [baireUnionCode, baireRow_code (baireUnionRows_function hn ha),
    baireUnionRows, value_graph_on _ _ empty_mem_omega, ite_eq_left rfl]

/-- **Source:** Jech, recovery of the component c_(1)(0) in Lemma 11.6, p.143.
**Statement:** The combined code selects exactly the original natural component.
**Proof:** Its first row is the constant selected-index sequence, whose zeroth value is that index.
**Formalization:** The zeroth and first-row roles remain distinct. -/
theorem baireUnionCode_index {n a : V} (hn : n ∈ˢ (omega : V))
    (ha : a ∈ˢ (baireSpace : V)) : baireUnionIndex (baireUnionCode n a) = n := by
  classical
  rw [baireUnionIndex, baireUnionCode, baireRow_code (baireUnionRows_function hn ha),
    baireUnionRows, value_graph_on _ _ (vsucc_mem_omega empty_mem_omega),
    ite_eq_right (vsucc_ne_empty empty), value_graph_on _ _ empty_mem_omega]

end Jech.Chapter11
