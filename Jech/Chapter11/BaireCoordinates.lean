import Jech.Chapter11.UniversalOpen

/-!
# Reading countably many parameters from one Baire point

## One sequence can carry a countable list of sequences

The next universal sets need a separate parameter for each member of a
countable union. We keep their combined parameter in Baire space by
using the homeomorphism already proved in Chapter 4 between
$\mathcal N^\omega$ and $\mathcal N$. Its inverse arranges one
sequence into rows. Write $y_{(n)}$ for row $n$ of the resulting
array. Every countable list of Baire points occurs as the rows of
some $y$, and reading any one row is continuous.

These facts do two different jobs. The existence of a combined code
lets a universal set represent an arbitrary countable union.
Continuity of the row maps keeps the constructed product set at its
claimed Borel rank. The coordinates are actual internal functions:
the proof never identifies a function on $\omega\times\omega$
with a function on $\omega$ without supplying the intervening map.

<details class="proof" markdown="1">
<summary>Proof of the coding and continuity statements</summary>

Apply the inverse of the fixed flattening homeomorphism to obtain the
row family. A row projection is continuous for the countable product
topology, so composing it with this inverse is continuous. Conversely,
flatten a given row family and use the inverse equation to recover
every prescribed row.

On the Baire square, the map $(x,y)\mapsto(x,y_{(n)})$ has continuous
coordinates: the first is the first projection, and the second
composes the second projection with the row map. The product
continuity criterion proves continuity of the combined map.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem coordinate_graph_eq {A B f : V} (hf : IsFunctionFrom f A B)
    (F : V → V) (hF : ∀ x, x ∈ˢ A → F x = value f x) : graph A F = f := by
  apply function_ext (graph_isFunction A F) hf.1 ((dom_graph A F).trans hf.2.1.symm)
  intro x hx
  have hxA := dom_graph A F ▸ hx
  rw [value_graph_on A F hxA]
  exact hF x hxA

/-- **Source:** Jech, coordinate coding before equations (11.6)–(11.7), p.141.
**Definition:** Decode a Baire parameter into the row family specified by
the inverse of the fixed countable-power homeomorphism.
**Rationale:** One parameter must encode countably many earlier parameters.
**Formalization:** Evaluation of an actual inverse graph, with no carrier identification. -/
noncomputable def baireRows (y : V) : V :=
  value (Jech.Chapter01.inverse (baireCountablePowerMap : V)) y

/-- **Source:** Jech, countable parameter arrays in (11.6)–(11.7), p.141.
**Statement:** Decoding a Baire point gives an actual function from omega to Baire space.
**Proof:** The inverse homeomorphism has the countable function space as its range.
**Formalization:** Retains exact internal domain and codomain bounds. -/
theorem baireRows_function {y : V} (hy : y ∈ˢ (baireSpace : V)) :
    IsFunctionFrom (baireRows y) omega baireSpace :=
  mem_functionSet.mp (function_value_mem baireCountablePowerMap_homeomorphism.2.2.1 hy)

/-- **Source:** Jech, the notation y_(n) in (11.6)–(11.7), p.141.
**Definition:** Read row n of the decoded parameter.
**Rationale:** Supplies the independent parameter assigned to the nth component.
**Formalization:** Both outer and inner evaluations are of set-coded functions. -/
noncomputable def baireRow (y n : V) : V := value (baireRows y) n

/-- **Source:** Jech, row parameters in (11.6)–(11.7), p.141.
**Statement:** Every natural-indexed row of a Baire parameter is a Baire point.
**Proof:** Evaluate the decoded function at a member of its domain.
**Formalization:** The natural index bound is explicit. -/
theorem baireRow_mem {y n : V} (hy : y ∈ˢ (baireSpace : V)) (hn : n ∈ˢ (omega : V)) :
    baireRow y n ∈ˢ (baireSpace : V) := function_value_mem (baireRows_function hy) hn

/-- **Source:** Jech, continuous coordinate maps used in Lemma 11.2, p.141.
**Definition:** The graph that sends a Baire parameter to its nth row.
**Rationale:** Borel ranks are preserved by inverse images along this graph.
**Formalization:** The exact source is the original Baire carrier. -/
noncomputable def baireRowMap (n : V) : V := graph baireSpace (fun y => baireRow y n)

/-- **Source:** Jech, coordinate evaluation in (11.6)–(11.7), p.141.
**Statement:** Evaluating the row graph at a Baire point returns its stated row.
**Proof:** Evaluate the defining graph on its domain.
**Formalization:** Does not assign a meaning to values outside the source carrier. -/
theorem value_baireRowMap {y n : V} (hy : y ∈ˢ (baireSpace : V)) :
    value (baireRowMap n) y = baireRow y n := value_graph_on _ _ hy

/-- **Source:** Jech, continuity of the parameter rearrangements, p.141.
**Statement:** Reading a fixed natural row is continuous on Baire space.
**Proof:** Compose the inverse flattening homeomorphism with its row projection.
**Formalization:** Function extensionality identifies the composite with the defined row graph. -/
theorem baireRowMap_continuous {n : V} (hn : n ∈ˢ (omega : V)) :
    IsContinuousFrom (baireRowMap n) baireSpace baireTopology baireSpace baireTopology := by
  have hc := (bairePowerProjection_continuous hn).comp
    (baireCountablePowerMap_homeomorphism (V := V)).2.2
  have he : baireRowMap n = compose (bairePowerProjection omega n)
      (Jech.Chapter01.inverse (baireCountablePowerMap : V)) := by
    apply coordinate_graph_eq hc.1
    intro y hy
    rw [value_compose_from (bairePowerProjection_continuous hn).1
      baireCountablePowerMap_homeomorphism.2.2.1 hy,
      bairePowerProjection, value_graph_on _ _
        (function_value_mem baireCountablePowerMap_homeomorphism.2.2.1 hy)]
    rfl
  exact he.symm ▸ hc

/-- **Source:** Jech, combining countably many parameters in Lemma 11.2, p.141.
**Definition:** Flatten a prescribed countable Baire family into one Baire code.
**Rationale:** This is the inverse operation to the row decoder.
**Formalization:** Uses the already proved actual countable-power map. -/
noncomputable def baireCodeRows (F : V) : V := value (baireCountablePowerMap : V) F

/-- **Source:** Jech, existence of combined Baire parameters, p.141.
**Statement:** A countable family of Baire points has a Baire code.
**Proof:** Evaluate the flattening bijection at that family.
**Formalization:** The hypothesis is an internal function graph, not an external list. -/
theorem baireCodeRows_mem {F : V} (hF : IsFunctionFrom F omega baireSpace) :
    baireCodeRows F ∈ˢ (baireSpace : V) :=
  function_value_mem baireCountablePowerMap_homeomorphism.1.1 (mem_functionSet.mpr hF)

/-- **Source:** Jech, parameter recovery in (11.6)–(11.7), p.141.
**Statement:** Decoding the code of a countable family recovers that exact family graph.
**Proof:** Use the inverse equation of the flattening bijection.
**Formalization:** Equality holds between actual internal functions. -/
theorem baireRows_code {F : V} (hF : IsFunctionFrom F omega baireSpace) :
    baireRows (baireCodeRows F) = F :=
  bijection_inverse_value baireCountablePowerMap_homeomorphism.1 (mem_functionSet.mpr hF)

/-- **Source:** Jech, prescribed rows in Lemma 11.2, p.141.
**Statement:** Each row of a combined code is the corresponding prescribed value.
**Proof:** Evaluate the exact recovered family equality.
**Formalization:** The identity follows from the internal inverse graph equation. -/
theorem baireRow_code {F : V} (hF : IsFunctionFrom F omega baireSpace) (n : V) :
    baireRow (baireCodeRows F) n = value F n := by
  rw [baireRow, baireRows_code hF]

/-- **Source:** Jech, universal parameter arrays in (11.6)–(11.7), p.141.
**Statement:** Every actual countable Baire family is the row family of one parameter.
**Proof:** Use its specified flattened code and the row recovery identity.
**Formalization:** This coding theorem requires no Choice; later selecting a family
of witnesses is a separate step with an explicit CountableChoice premise. -/
theorem baireRows_surjective {F : V} (hF : IsFunctionFrom F omega baireSpace) :
    ∃ y, y ∈ˢ (baireSpace : V) ∧ ∀ n, n ∈ˢ (omega : V) → baireRow y n = value F n :=
  ⟨baireCodeRows F, baireCodeRows_mem hF, fun n _ => baireRow_code hF n⟩

/-- **Source:** Jech, coordinate pullbacks in (11.6)–(11.7), p.141.
**Definition:** Keep the first Baire coordinate and replace the second by its nth row.
**Rationale:** Pulling an earlier universal set back by this map reads the nth parameter.
**Formalization:** An actual graph on the actual Baire square. -/
noncomputable def bairePairRowMap (n : V) : V :=
  graph (prod baireSpace baireSpace)
    (fun p => kpair (pairFirst p) (baireRow (pairSecond p) n))

/-- **Source:** Jech, coordinate maps in the universal-set recursion, p.141.
**Statement:** A natural row index gives a function from Baire square to itself.
**Proof:** The first coordinate is a Baire point and the decoded row is another.
**Formalization:** Includes the exact product domain and codomain. -/
theorem bairePairRowMap_function {n : V} (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (bairePairRowMap n) (prod baireSpace baireSpace)
      (prod baireSpace baireSpace) :=
  graph_isFunctionFrom (fun _ hp => kpair_mem_prod.mpr
    ⟨(prod_coordinates hp).1, baireRow_mem (prod_coordinates hp).2.1 hn⟩)

/-- **Source:** Jech, literal coordinate substitution in (11.6)–(11.7), p.141.
**Statement:** The coordinate graph sends a pair to the pair with the decoded row.
**Proof:** Evaluate its graph and decode the ordered pair.
**Formalization:** Both original coordinates are proved Baire points. -/
theorem value_bairePairRowMap {x y n : V} (hx : x ∈ˢ (baireSpace : V))
    (hy : y ∈ˢ (baireSpace : V)) :
    value (bairePairRowMap n) (kpair x y) = kpair x (baireRow y n) := by
  rw [bairePairRowMap, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, rank control for (11.6)–(11.7), p.141.
**Statement:** Replacing the parameter by one decoded natural row is continuous on Baire square.
**Proof:** The first coordinate is a projection; the second composes a projection
with the continuous row map. Apply the product continuity criterion.
**Formalization:** Uses the rectangle product topology, retaining the same internal carrier. -/
theorem bairePairRowMap_continuous {n : V} (hn : n ∈ˢ (omega : V)) :
    IsContinuousFrom (bairePairRowMap n) (prod baireSpace baireSpace)
      (productTopology baireTopology baireSpace baireTopology baireSpace)
      (prod baireSpace baireSpace)
      (productTopology baireTopology baireSpace baireTopology baireSpace) := by
  have hT := productTopology_isTopology (baire_isTopology (V := V)) baire_isTopology
  have h1 := firstProjection_continuous (baire_isTopology (V := V)) baire_isTopology
  have h2 := (baireRowMap_continuous hn).comp
    (secondProjection_continuous (baire_isTopology (V := V)) baire_isTopology)
  apply continuous_product_of_coordinates hT (bairePairRowMap_function hn)
  · have he : graph (prod baireSpace baireSpace)
        (fun p => pairFirst (value (bairePairRowMap n) p)) =
        firstProjection (baireSpace : V) baireSpace := by
      apply coordinate_graph_eq h1.1
      intro p hp
      rw [bairePairRowMap, value_graph_on _ _ hp, pairFirst_kpair,
        firstProjection, value_graph_on _ _ hp]
    exact he.symm ▸ h1
  · have he : graph (prod baireSpace baireSpace)
        (fun p => pairSecond (value (bairePairRowMap n) p)) =
        compose (baireRowMap n) (secondProjection (baireSpace : V) baireSpace) := by
      apply coordinate_graph_eq h2.1
      intro p hp
      rw [bairePairRowMap, value_graph_on _ _ hp, pairSecond_kpair,
        value_compose_from (baireRowMap_continuous hn).1 (secondProjection_function _ _) hp,
        secondProjection, value_graph_on _ _ hp,
        value_baireRowMap (prod_coordinates hp).2.1]
    exact he.symm ▸ h2

/-- **Source:** Jech, exact pullback membership in (11.6)–(11.7), p.141.
**Statement:** A Baire pair belongs to a row pullback exactly when its row-substituted pair belongs to the original set.
**Proof:** Use the function preimage law and the computed coordinate value.
**Formalization:** A formula for actual preimage sets, including their carrier bounds. -/
theorem kpair_mem_bairePairRow_preimage {x y n U : V} (hn : n ∈ˢ (omega : V)) :
    kpair x y ∈ˢ inverseImage (bairePairRowMap n) U ↔
      x ∈ˢ (baireSpace : V) ∧ y ∈ˢ (baireSpace : V) ∧ kpair x (baireRow y n) ∈ˢ U := by
  constructor
  · intro hp
    obtain ⟨hpN, hpU⟩ := (preimage_mem_iff (bairePairRowMap_function hn)).mp hp
    obtain ⟨hx, hy⟩ := kpair_mem_prod.mp hpN
    rw [value_bairePairRowMap hx hy] at hpU
    exact ⟨hx, hy, hpU⟩
  · rintro ⟨hx, hy, hpU⟩
    apply (preimage_mem_iff (bairePairRowMap_function hn)).mpr
    refine ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, ?_⟩
    rw [value_bairePairRowMap hx hy]
    exact hpU

end Jech.Chapter11
