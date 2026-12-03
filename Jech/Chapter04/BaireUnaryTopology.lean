import Jech.Chapter04.BaireUnaryCylinders

/-!
# Unary topology and the countable exceptional set

## Removing exactly the eventually-zero points

A binary sequence fails to have infinitely many ones exactly when
it becomes constantly zero after some finite position. Such a point
is determined by its finite binary prefix before the zero tail.
The complement of the unary range is therefore the already
constructed countable family of eventual-zero Cantor points.

The unary bijection is a homeomorphism onto its range with the
topology inherited from Cantor space. A requested finite output
prefix requires only finitely many complete input blocks; at least
one output position is contributed by every block. In the reverse
direction, a finite number of decoded entries is determined by the
binary prefix ending at their last separator.

<details class="proof" markdown="1">
<summary>Continuity and the exceptional complement</summary>

For forward continuity, refine an output neighborhood to a binary
prefix cylinder of length $n$. Retaining the first $n$ input entries
determines at least $n$ output bits, so the corresponding Baire
cylinder maps into the chosen output cylinder.

For inverse continuity, encode a finite prefix of the decoded point.
Its binary cylinder, intersected with the infinitely-many-ones
carrier, decodes into the original Baire cylinder by the exact
prefix correspondence.

If the one positions are bounded, the two-valued range forces every
later value to be zero. Completing the finite preceding prefix by
zeros reconstructs the point exactly. Conversely, a zero tail
precludes a one beyond its starting position. Thus the exceptional
set is exactly the Replacement image of finite binary prefixes
under zero completion, and its countability follows from the
existing internal prefix-counting theorem.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, eventual-zero exceptional set in the unary model of (4.10), p.44.
**Statement:** Eventual-zero Cantor points are exactly the binary points whose values are zero at all sufficiently large numeral positions.
**Proof:** Evaluate a zero completion in one direction; in the other, complete the point's prefix at the stated cutoff and prove graph equality.
**Formalization:** Relates the pre-existing actual image carrier to the exact tail condition. -/
theorem mem_cantorEventuallyZero_iff {g : V} :
    g ∈ˢ (cantorEventuallyZero : V) ↔ g ∈ˢ (cantorSpace : V) ∧
      ∃ N : Nat, ∀ n, N ≤ n → value g (vnat n) = empty := by
  classical
  constructor
  · intro hg
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hg
    obtain ⟨N, hN, hsN⟩ := mem_finiteSequences.mp hs
    obtain ⟨N, rfl⟩ := mem_omega_iff.mp hN
    refine ⟨cantorZeroExtend_mem hs, N, ?_⟩
    intro n hNn
    rw [baireExtend_value _ _ (vnat_mem_omega n), hsN.2.1,
      ite_eq_right (fun h => Nat.not_lt_of_ge hNn (finiteOrdinal_mem_iff.mp h))]
  · rintro ⟨hg, N, htail⟩
    let s := bairePrefix g (vnat N)
    have hs : s ∈ˢ finiteSequences (vnat 2 : V) := cantorPrefix_mem hg (vnat_mem_omega N)
    have he : g = baireExtend s empty := by
      have hG := mem_cantorSpace.mp hg
      have hE := mem_cantorSpace.mp (cantorZeroExtend_mem hs)
      have hS := cantorPrefix_function hg (vnat_mem_omega N)
      apply function_ext hG.1 hE.1 (hG.2.1.trans hE.2.1.symm)
      intro n hn
      have hnω := hG.2.1 ▸ hn
      obtain ⟨n, rfl⟩ := mem_omega_iff.mp hnω
      rw [baireExtend_value _ _ (vnat_mem_omega n), hS.2.1]
      by_cases hnN : (vnat n : V) ∈ˢ vnat N
      · rw [ite_eq_left hnN]
        exact (bairePrefix_value (cantor_subset_baire g hg) (vnat_mem_omega N) hnN).symm
      · rw [ite_eq_right hnN]
        exact htail n (Nat.le_of_not_gt (fun h => hnN (finiteOrdinal_mem_iff.mpr h)))
    exact mem_image.mpr ⟨s, hs, he⟩

/-- **Source:** Jech, Chapter 4, exceptional binary sequences in the unary realization of (4.10), p.44.
**Statement:** The complement of the infinitely-many-ones carrier inside Cantor space is exactly the eventual-zero carrier.
**Proof:** Negated unboundedness supplies a cutoff with no later ones; binary-valuedness gives a zero tail, and the converse excludes unbounded ones.
**Formalization:** Proves an exact carrier equality before using countability or null-set arguments. -/
theorem cantorInfinitelyManyOnes_complement :
    diff (cantorSpace : V) cantorInfinitelyManyOnes = cantorEventuallyZero := by
  classical
  apply ext
  intro g
  constructor
  · intro hg
    have h := mem_diff.mp hg
    have hcut : ∃ N : Nat, ∀ n, N ≤ n → ¬ binaryMarks g n := by
      apply Classical.byContradiction
      intro hnone
      apply h.2
      apply (cantorInfinitelyManyOnes_iff_marks h.1).mpr
      intro N
      apply Classical.byContradiction
      intro hno
      exact hnone ⟨N, fun n hNn hn => hno ⟨n, hNn, hn⟩⟩
    obtain ⟨N, hN⟩ := hcut
    apply mem_cantorEventuallyZero_iff.mpr
    refine ⟨h.1, N, ?_⟩
    intro n hNn
    rcases mem_two_iff.mp (function_value_mem (mem_cantorSpace.mp h.1) (vnat_mem_omega n)) with he | he
    · exact he
    · exact (hN n hNn he).elim
  · intro hg
    obtain ⟨hgc, N, hN⟩ := mem_cantorEventuallyZero_iff.mp hg
    apply mem_diff.mpr
    refine ⟨hgc, ?_⟩
    intro hgI
    obtain ⟨n, hNn, hn⟩ := binaryMarks_unbounded hgI N
    exact vsucc_ne_empty empty (hn.symm.trans (hN n hNn))

/-- **Source:** Jech, Chapter 4, countable exceptional set for unary probability transfer, p.44.
**Statement:** The Cantor-space complement of the unary range is at most countable.
**Proof:** Identify it with the proved countable image of finite binary prefixes under zero completion.
**Formalization:** Countability is the internal finite-or-countably-infinite predicate and supplies actual injection witnesses. -/
theorem cantorInfinitelyManyOnes_complement_atMostCountable :
    AtMostCountable (diff (cantorSpace : V) cantorInfinitelyManyOnes) := by
  rw [cantorInfinitelyManyOnes_complement]
  exact cantorEventuallyZero_atMostCountable

/-- **Source:** Jech, Chapter 4, topology of the unary coding range, pp.42–44.
**Definition:** The unary range has the topology inherited from Cantor space.
**Rationale:** Its basic neighborhoods are traces of finite binary cylinders.
**Formalization:** Uses the previously constructed actual subspace topology. -/
noncomputable def cantorInfinitelyManyOnesTopology : V :=
  subspaceTopology cantorTopology cantorInfinitelyManyOnes

/-- **Source:** Jech, Chapter 4, topology of the unary coding range, pp.42–44.
**Statement:** The inherited family is a topology on the actual infinitely-many-ones carrier.
**Proof:** Apply the subspace theorem to its Separation inclusion in Cantor space.
**Formalization:** Establishes the precise source topology for the inverse map. -/
theorem cantorInfinitelyManyOnes_isTopology :
    IsTopologyOn (cantorInfinitelyManyOnesTopology : V) cantorInfinitelyManyOnes :=
  subspaceTopology_isTopology cantor_isTopology sep_subset

private theorem prefix_mono_numeral (f : V) {m n : Nat} (hmn : m ≤ n) :
    bairePrefix f (vnat m) ⊆ˢ bairePrefix f (vnat n) := by
  have hs : (vnat m : V) ⊆ˢ vnat n := by
    intro i hi
    obtain ⟨i, him, rfl⟩ := mem_finiteOrdinal_iff.mp hi
    exact finiteOrdinal_mem_iff.mpr (Nat.lt_of_lt_of_le him hmn)
  change restrict f (vnat m) ⊆ˢ restrict f (vnat n)
  rw [← restrict_restrict_subset f hs]
  exact restrict_subset _ _

/-- **Source:** Jech, Chapter 4, topology of explicit unary coding, pp.42–44.
**Statement:** The internal unary map is continuous from Baire space into its inherited Cantor subspace.
**Proof:** A binary prefix of length n is determined by the first n complete unary blocks, whose total length is at least n.
**Formalization:** Constructs a source cylinder inside each actual open preimage. -/
theorem baireUnaryMap_continuous :
    IsContinuousFrom (baireUnaryMap : V) baireSpace baireTopology
      cantorInfinitelyManyOnes cantorInfinitelyManyOnesTopology := by
  have hmap := (baireUnaryMap_bijective (V := V)).1
  refine ⟨hmap, ?_⟩
  intro U hU
  obtain ⟨O, hO, rfl⟩ := mem_subspaceTopology.mp hU
  apply baire_isTopology.open_of_local
  intro f hf
  have h := (preimage_mem_iff hmap).mp hf
  rw [baireUnaryMap_value h.1] at h
  obtain ⟨n, hn, hC⟩ := cantor_open_prefix hO (mem_inter.mp h.2).2
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
  let s := bairePrefix f (vnat n)
  have hs : s ∈ˢ finiteSequences (omega : V) := bairePrefix_mem h.1 (vnat_mem_omega n)
  refine ⟨baireCylinder s, baireCylinder_open hs, bairePrefix_self_mem h.1, ?_⟩
  intro g hg
  have hgB := (mem_baireCylinder.mp hg).1
  have hgC := (unaryFinite_cylinder_iff hs hgB).mpr hg
  have hsub := (mem_cantorCylinder.mp hgC).2
  change unaryFinite (bairePrefix f (vnat n)) ⊆ˢ baireUnary g at hsub
  rw [unaryFinite_prefix h.1 n] at hsub
  apply (preimage_mem_iff hmap).mpr
  refine ⟨hgB, ?_⟩
  rw [baireUnaryMap_value hgB]
  exact mem_inter.mpr ⟨baireUnary_mem g, hC _ (mem_cantorCylinder.mpr
    ⟨baireUnary_mem_cantor g, Subset.trans
      (prefix_mono_numeral (baireUnary f) (unaryOffset_lower (unaryDigits f) n)) hsub⟩)⟩

/-- **Source:** Jech, Chapter 4, continuity of the unary run-length inverse, pp.42–44.
**Statement:** The actual inverse unary graph is continuous from the infinitely-many-ones subspace to Baire space.
**Proof:** Encode a finite prefix of the decoded point; its relative binary cylinder maps into the given Baire neighborhood by the exact cylinder law.
**Formalization:** Continuity is proved for the actual inverse graph, using its specified decoder values. -/
theorem baireUnaryMap_inverse_continuous :
    IsContinuousFrom (Jech.Chapter01.inverse (baireUnaryMap : V))
      cantorInfinitelyManyOnes cantorInfinitelyManyOnesTopology baireSpace baireTopology := by
  have hinv := (inverse_isBijectionFrom (baireUnaryMap_bijective (V := V))).1
  refine ⟨hinv, ?_⟩
  intro U hU
  apply cantorInfinitelyManyOnes_isTopology.open_of_local
  intro g hg
  have h := (preimage_mem_iff hinv).mp hg
  rw [baireUnaryMap_inverse_value h.1] at h
  obtain ⟨n, hn, hC⟩ := baire_open_prefix hU h.2
  let s := bairePrefix (cantorUnaryDecode g) n
  have hs : s ∈ˢ finiteSequences (omega : V) := bairePrefix_mem (cantorUnaryDecode_mem g) hn
  let W := inter cantorInfinitelyManyOnes (cantorCylinder (unaryFinite s))
  refine ⟨W, mem_subspaceTopology.mpr
    ⟨cantorCylinder (unaryFinite s), cantorCylinder_open (unaryFinite_mem s), rfl⟩,
    mem_inter.mpr ⟨h.1, (cantorUnaryDecode_cylinder_iff hs h.1).mp
      (bairePrefix_self_mem (cantorUnaryDecode_mem g))⟩, ?_⟩
  intro y hy
  have hy' := mem_inter.mp hy
  apply (preimage_mem_iff hinv).mpr
  refine ⟨hy'.1, ?_⟩
  rw [baireUnaryMap_inverse_value hy'.1]
  exact hC _ ((cantorUnaryDecode_cylinder_iff hs hy'.1).mpr hy'.2)

/-- **Source:** Jech, Chapter 4, explicit unary binary model supporting equation (4.10), p.44.
**Statement:** The unary graph is a homeomorphism from Baire space onto the infinitely-many-ones Cantor subspace.
**Proof:** Combine the actual bijection with forward and inverse continuity.
**Formalization:** Uses the proved block code and canonical decoder, rather than an abstract existence theorem for Polish spaces. -/
theorem baireUnary_homeomorphism :
    IsHomeomorphismFrom (baireUnaryMap : V) baireSpace baireTopology
      cantorInfinitelyManyOnes cantorInfinitelyManyOnesTopology :=
  ⟨baireUnaryMap_bijective, baireUnaryMap_continuous, baireUnaryMap_inverse_continuous⟩

end Jech.Chapter04
