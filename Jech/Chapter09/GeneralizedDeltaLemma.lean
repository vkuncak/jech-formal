import Jech.Chapter09.DeltaStationary

/-!
# The generalized delta lemma

## From indexed subsets to an arbitrary family

The stationary thinning was proved for subsets of a successor
ordinal. An arbitrary family $W$ in Theorem 9.19 can be put in
that form without changing its intersections. Its union has
size at most $\kappa^+$: there are $\kappa^+$ members and
each has size below $\kappa$. Choose an internal injection
of that union into $\kappa^+$ and take images of all members.

The family-image map is a bijection onto its image, and the
size of every member is preserved. An actual bijection from
$\kappa^+$ enumerates the image family. Apply the checked
stationary thinning to this enumeration, then pull the selected
subfamily and its common root back along the point injection.

<details class="proof" markdown="1">
<summary>Why normalization and pullback preserve the conclusion</summary>

An injective enumeration preserves the number of retained
indices, so the image family still has size $\kappa^+$.
The point relabelling also gives a bijection between every
selected original subfamily and its selected image family.
The common intersection root pulls back to the carrier points
whose images belong to it. This pulled-back root injects into
the image root, so it too has size below $\kappa$.

All the families used here are actual Separation or Replacement
sets. The union estimate and cardinal normalization use the
explicit AC assumption; the intersection transport itself is
Choice-free.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the ordinal-subset case of Theorem 9.19, p.118.
**Statement:** A successor-sized family of smaller subsets of that successor has a successor-sized common-root subfamily under the bounded self-power hypothesis.
**Proof:** Enumerate the family bijectively, apply stationary delta thinning, and use injectivity to preserve the retained index cardinality.
**Formalization:** The enumerating graph, retained index set, value-image family, and equinumerosity witnesses are all internal. -/
theorem delta_family_of_small_ordinal_subsets (hAC : AxiomOfChoice V) {k W : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hpow : cardinalPowBelow hAC k k = k)
    (hW : W ⊆ˢ power (cardinalSuccessor k))
    (hsize : EquinumerousSets W (cardinalSuccessor k))
    (hsmall : ∀ X, X ∈ˢ W → CardinalLT X k) :
    ∃ Z R, Z ⊆ˢ W ∧ EquinumerousSets Z (cardinalSuccessor k) ∧
      CardinalLT R k ∧ HasDeltaRoot Z R := by
  obtain ⟨f, hf⟩ := hsize.symm
  have hfPow : IsFunctionFrom f (cardinalSuccessor k) (power (cardinalSuccessor k)) :=
    ⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hW⟩
  obtain ⟨I, R, hI, hIsize, hR, _, hroot⟩ := stationary_delta_thinning hAC hk hω hpow hfPow
    (fun a ha => hsmall _ (function_value_mem hf.1 ha))
  have hmap := image_equinumerous_of_injection (show IsInjectionFrom f (cardinalSuccessor k) W from
    ⟨hf.1, hf.2.1⟩) hI
  refine ⟨image (value f) I, R, ?_, hmap.symm.trans hIsize, hR, hroot⟩
  intro X hX
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
  exact function_value_mem hf.1 (hI i hi)

/-- **Source:** Jech, Chapter 9, Theorem 9.19, p.118, witness-bearing family form.
**Statement:** Under the bounded self-power hypothesis, every successor-sized family of sets smaller than the infinite cardinal has an equinumerous common-root subfamily with a smaller root.
**Proof:** Inject the union into the successor by the union bound, construct a common-root subfamily of the relabelled ordinal subsets, then pull back the family and root through the injection.
**Formalization:** The conclusion gives actual family and root sets together with internal cardinal witnesses, without presupposing an ordinal carrier for the input members.
**Axiom note:** The normalization, union estimate, and stationary argument use exactly the explicit AC premise. -/
theorem generalized_delta_family (hAC : AxiomOfChoice V) {k W : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hpow : cardinalPowBelow hAC k k = k)
    (hsize : EquinumerousSets W (cardinalSuccessor k))
    (hsmall : ∀ X, X ∈ˢ W → CardinalLT X k) :
    ∃ Z R, Z ⊆ˢ W ∧ EquinumerousSets Z (cardinalSuccessor k) ∧
      CardinalLT R k ∧ HasDeltaRoot Z R := by
  let l := cardinalSuccessor k
  let U := sUnion W
  have hkl : k ⊆ˢ l := (cardinalSuccessor_isCardinal k).ordinal.subset_of_mem
    (cardinalSuccessor_gt hk.ordinal)
  have hUsize : CardinalLE U l := union_cardinalLE_infinite hAC (cardinalSuccessor_isCardinal k)
    (Subset.trans hω hkl) hsize.cardinalLE
    (fun X hX => (hsmall X hX).1.trans (cardinalLE_of_subset hkl))
  obtain ⟨e, he⟩ := hUsize
  have hWU : W ⊆ˢ power U := fun X hX => mem_power.mpr (subset_union_of_mem hX)
  let Q := fun X => image (value e) X
  let W' := image Q W
  have hfamily : EquinumerousSets W W' := subsetFamily_image_equinumerous he hWU
  have hW' : W' ⊆ˢ power l := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
    apply mem_power.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact function_value_mem he.1 (mem_power.mp (hWU Y hY) y hy)
  have hsmall' : ∀ X, X ∈ˢ W' → CardinalLT X k := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
    have hy := image_equinumerous_of_injection he (mem_power.mp (hWU Y hY))
    exact ⟨hy.symm.cardinalLE.trans (hsmall Y hY).1,
      fun hbad => (hsmall Y hY).2 (hy.trans hbad)⟩
  obtain ⟨Z', R', hZ', hZsize, hR', hroot⟩ := delta_family_of_small_ordinal_subsets hAC hk hω hpow
    hW' (hfamily.symm.trans hsize) hsmall'
  obtain ⟨Z, hZW, hImage, hZZ'⟩ := injective_subfamily_pullback he hWU hZ'
  let R := sep U (fun x => value e x ∈ˢ R')
  have hRR' : CardinalLE R R' := by
    refine ⟨graph R (value e), graph_isInjectionFrom (fun x hx => (mem_sep.mp hx).2) ?_⟩
    intro x y hx hy hxy
    exact he.value_injective (mem_sep.mp hx).1 (mem_sep.mp hy).1 hxy
  have hR : CardinalLT R k := by
    apply cardinalLT_iff.mpr
    exact ⟨hRR'.trans hR'.1,
      fun hr => (cardinalLT_iff.mp hR').2 (hr.trans hRR')⟩
  refine ⟨Z, R, hZW, hZZ'.trans hZsize, hR, ?_⟩
  apply deltaRoot_of_image he (Subset.trans hZW hWU)
  rw [hImage]
  exact hroot

/-!
## Theorem 9.19

**Statement.** Assume $\kappa$ is an infinite cardinal and
$\kappa^{<\kappa}=\kappa$. If $W$ is a family of
$\kappa^+$ sets, each of cardinality less than $\kappa$,
then some $Z\subseteq W$ has cardinality $\kappa^+$ and
has one common intersection root: $X\cap Y=R$ for all
distinct $X,Y\in Z$.

The proof also gives $|R|<\kappa$. Unlike Definition 9.17,
this theorem allows the family members and root to be infinite.
The assumption is the exact bounded-power equality, so GCH is
not silently introduced as an additional hypothesis.

<details class="proof" markdown="1">
<summary>Proof</summary>

The preceding construction supplies the subfamily and the
common root using actual cardinal witnesses. Normalize those
witnesses by the canonical cardinality operation. The
successor-sized subfamily retains cardinality $\kappa^+$,
and the root's strict comparison with the cardinal becomes
the inequality $|R|<\kappa$. All point sets and selected
family members remain in the original set universe.

</details>
-/

/-- **Source:** Jech, Chapter 9, Theorem 9.19, p.118.
**Statement:** The generalized delta lemma holds under the exact bounded self-power hypothesis for every infinite cardinal.
**Proof:** Apply the witness-bearing generalized family construction and translate its size witnesses to canonical cardinal equalities and inequalities.
**Formalization:** Gives an actual subfamily of the original family, its exact successor cardinality, an actual smaller root, and exact pairwise intersection equalities. -/
theorem theorem_9_19 (hAC : AxiomOfChoice V) {k W : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hpow : cardinalPowBelow hAC k k = k)
    (hsize : cardinality hAC W = cardinalSuccessor k)
    (hsmall : ∀ X, X ∈ˢ W → cardinality hAC X ∈ˢ k) :
    ∃ Z R, Z ⊆ˢ W ∧ cardinality hAC Z = cardinalSuccessor k ∧
      cardinality hAC R ∈ˢ k ∧ HasDeltaRoot Z R := by
  have he : EquinumerousSets W (cardinalSuccessor k) := hsize ▸ cardinality_equinumerous hAC W
  have hs : ∀ X, X ∈ˢ W → CardinalLT X k := by
    intro X hX
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hk]
    exact hsmall X hX
  obtain ⟨Z, R, hZ, hz, hr, hroot⟩ := generalized_delta_family hAC hk hω hpow he hs
  have hR := (cardinality_lt_iff hAC).mpr hr
  rw [cardinality_of_cardinal hAC hk] at hR
  exact ⟨Z, R, hZ, cardinality_eq_of_cardinal hAC (cardinalSuccessor_isCardinal k) hz, hR, hroot⟩

end Jech.Chapter09
