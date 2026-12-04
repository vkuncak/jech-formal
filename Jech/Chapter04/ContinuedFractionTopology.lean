import Jech.Chapter04.ContinuedFractionInverse
import Jech.Chapter04.MetricConstructions

/-!
# Continued fractions preserve the topology

## Prefixes are precisely interval neighborhoods

The preceding construction associates a unique irrational real with each
infinite list of positive digits and recovers a digit list from each
irrational in the unit interval. To identify the spaces topologically,
we must understand what fixing finitely many digits means on the real line.

The answer is particularly concrete. A finite prefix has two rational
endpoints, and its cylinder corresponds exactly to the irrational points
strictly between those endpoints. Different next digits have disjoint
interval interiors. Consequently a real in the interior of one prefix
interval must have that prefix, digit by digit.

This also proves uniqueness of the expansion. A first difference between
two lists would put their common real in disjoint child interiors.
There is no ambiguity from rational endpoints: every infinite expansion
was proved irrational and lies strictly inside every one of its intervals.

<details class="proof" markdown="1">
<summary>Recovering a prefix from its interval</summary>

Induct on the prefix length. The shorter prefix is recovered by interval
nesting. Its continuant matrix is therefore already the same for both
lists. If the next digits differed, the child-interval separation theorem
would place the right endpoint of one child at or below the left endpoint
of the other. A point strictly inside both would then be strictly below
itself, a contradiction. Exact agreement of the decoded natural values
recovers agreement of the actual internal function values.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, uniqueness of continued-fraction prefixes, p.42.
**Statement:** Strict membership in a prefix interval forces equality of the ordinal digits at every smaller index.
**Proof:** Use natural ordinal induction. Nesting recovers the common parent and sibling separation rules out a different next digit.
**Formalization:** The comparisons are between actual cut endpoints and induction is over the internal length. -/
theorem continuedFraction_interval_agreement_ordinal (f g : V) {n : V} (hn : n ∈ˢ omega)
    (h : let I := value (continuedFractionEndpoints f) n
      RealLT (pairFirst I) (continuedFractionReal g) ∧ RealLT (continuedFractionReal g) (pairSecond I)) :
    ∀ i, i ∈ˢ n → continuedFractionOrdinalDigit f i = continuedFractionOrdinalDigit g i := by
  let A := continuedFractionOrdinalDigit f
  let B := continuedFractionOrdinalDigit g
  let I := fun M : V => continuedFractionOrdinalEndpoints M
  let X := continuedFractionReal g
  have hA (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem f i
  have hB (i : V) (_ : i ∈ˢ (omega : V)) := continuedFractionOrdinalDigit_mem g i
  dsimp only at h
  rw [continuedFractionEndpoints, value_graph_on _ _ hn] at h
  refine natural_induction (fun n =>
    (CutLT (pairFirst (I (continuedFractionOrdinalMatrix A n))) X ∧
      CutLT X (pairSecond (I (continuedFractionOrdinalMatrix A n)))) →
      ∀ i, i ∈ˢ n → A i = B i) ?_ ?_ hn h
  · intro _ i hi
    exact (not_mem_empty i hi).elim
  · intro n hn ih h
    have hp := continuedFractionOrdinalEndpoints_nested hA hn
    have hprev := ih ⟨CutLT.of_subset_of_lt hp.1 h.1, CutLT.of_lt_of_subset h.2 hp.2⟩
    have hd : A n = B n := by
      apply Classical.byContradiction
      intro hne
      have hs := continuedFractionOrdinalSibling_separated hA hB hn
        (continuedFractionOrdinalMatrix_congr hn hprev) hne
      have hn' := vsucc_mem_omega hn
      have hg := continuedFractionReal_interior_ordinal g hn'
      dsimp only at hg
      rw [continuedFractionEndpoints, value_graph_on _ _ hn'] at hg
      rcases hs with hs | hs
      · exact (CutLT.trans (CutLT.of_lt_of_subset h.2 hs) hg.1).2 rfl
      · exact (CutLT.trans (CutLT.of_lt_of_subset hg.2 hs) h.1).2 rfl
    intro i hi
    rcases mem_vsucc.mp hi with hi | hi
    · exact hprev i hi
    · rwa [hi]

/-- **Source:** Jech, Chapter 4, uniqueness and continuity of the continued-fraction correspondence, p.42.
**Statement:** A continued-fraction value inside a numeral prefix interval has exactly that finite list of decoded digits.
**Proof:** Apply the ordinal prefix-agreement theorem at numeral indices.
**Formalization:** The comparison preserves the numerical digits interface. -/
theorem continuedFraction_interval_agreement (f g : V) (n : Nat)
    (h : RealLT (realOfRat (continuedFractionLeft
      (continuedFractionMatrix (continuedFractionDigits f) n))) (continuedFractionReal g) ∧
      RealLT (continuedFractionReal g) (realOfRat (continuedFractionRight
        (continuedFractionMatrix (continuedFractionDigits f) n)))) :
    ∀ k, k < n → continuedFractionDigits f k = continuedFractionDigits g k := by
  have hI : let I := value (continuedFractionEndpoints f) (vnat n)
      RealLT (pairFirst I) (continuedFractionReal g) ∧ RealLT (continuedFractionReal g) (pairSecond I) := by
    dsimp only
    rwa [continuedFractionEndpoints_value, pairFirst_kpair, pairSecond_kpair]
  intro k hk
  have h' := continuedFraction_interval_agreement_ordinal f g (vnat_mem_omega n) hI
    (vnat k) (finiteOrdinal_mem_iff.mpr hk)
  rw [continuedFractionOrdinalDigit_vnat, continuedFractionOrdinalDigit_vnat] at h'
  exact vnat_inj h'

/-- **Source:** Jech, Chapter 4, unique irrational expansion, p.42.
**Statement:** Two Baire points with the same continued-fraction value are equal as internal graphs.
**Proof:** Recover the digit at each ordinal coordinate from the common value and use function extensionality.
**Formalization:** Baire digits are already in omega, so the totalized digit map simply reads the given graph. -/
theorem continuedFractionReal_injective {f g : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V))
    (he : continuedFractionReal f = continuedFractionReal g) : f = g := by
  classical
  have hF := mem_baireSpace.mp hf
  have hG := mem_baireSpace.mp hg
  apply function_ext hF.1 hG.1 (hF.2.1.trans hG.2.1.symm)
  intro i hi
  have hiw : i ∈ˢ (omega : V) := hF.2.1 ▸ hi
  have hn := continuedFractionReal_interior_ordinal f (vsucc_mem_omega hiw)
  rw [he] at hn
  have h := continuedFraction_interval_agreement_ordinal f g (vsucc_mem_omega hiw) hn i (self_mem_vsucc i)
  rwa [continuedFractionOrdinalDigit, ite_eq_left (function_value_mem hF hiw),
    continuedFractionOrdinalDigit, ite_eq_left (function_value_mem hG hiw)] at h

/-- **Source:** Jech, Chapter 4, continued-fraction bijection, p.42.
**Statement:** The actual continued-fraction graph is a bijection from Baire space onto the irrational unit interval.
**Proof:** Combine the internal range theorem, uniqueness of expansions, and the recovered-expansion preimages.
**Formalization:** Gives exact source and range and graph injectivity. -/
theorem continuedFractionMap_bijective :
    IsBijectionFrom (continuedFractionMap : V) baireSpace irrationalUnitInterval :=
  graph_isBijectionFrom (fun _ _ => continuedFractionReal_mem_unit _)
    (fun _ _ hf hg he => continuedFractionReal_injective hf hg he)
    (fun _ hx => continuedFraction_surjective hx)

/-- **Source:** Jech, Chapter 4, inverse continued-fraction expansion, p.42.
**Statement:** Recovering the expansion of a Baire point's value gives back that same internal sequence.
**Proof:** Reconstruction gives equal values and uniqueness gives equal graphs.
**Formalization:** Completes the two inverse identities for the explicit algorithms. -/
theorem continuedFractionExpansion_left_inverse {f : V} (hf : f ∈ˢ (baireSpace : V)) :
    continuedFractionExpansion (continuedFractionReal f) = f :=
  continuedFractionReal_injective
    (continuedFractionExpansion_mem (continuedFractionReal_mem_unit f)) hf
    (continuedFractionExpansion_reconstruct (continuedFractionReal_mem_unit f))

/-- **Source:** Jech, Chapter 4, prefix-cylinder interpretation of continued fractions, p.42.
**Statement:** A cylinder of a Baire prefix is exactly agreement of all its decoded natural digits.
**Proof:** Use graph-extension membership and the faithful natural-number decoding.
**Formalization:** Both sequence carriers are explicit, so totalized off-domain values play no role. -/
theorem continuedFraction_prefix_iff_digits {f g : V} (hf : f ∈ˢ (baireSpace : V))
    (hg : g ∈ˢ (baireSpace : V)) (n : Nat) :
    g ∈ˢ baireCylinder (bairePrefix f (vnat n)) ↔
      ∀ k, k < n → continuedFractionDigits f k = continuedFractionDigits g k := by
  rw [mem_baireCylinder_iff_values (bairePrefix_function hf (vnat_mem_omega n))
    (vnat_mem_omega n)]
  constructor
  · rintro ⟨_, h⟩ k hk
    have hv := h (vnat k) (finiteOrdinal_mem_iff.mpr hk)
    rw [bairePrefix_value hf (vnat_mem_omega n) (finiteOrdinal_mem_iff.mpr hk)] at hv
    exact congrArg naturalValue hv.symm
  · intro h
    refine ⟨hg, ?_⟩
    intro i hi
    have hiw := ordinal_omega.transitive _ _ (vnat_mem_omega n) hi
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hiw
    rw [bairePrefix_value hf (vnat_mem_omega n) hi]
    exact (naturalValue_injective
      (function_value_mem (mem_baireSpace.mp hf) (vnat_mem_omega k))
      (function_value_mem (mem_baireSpace.mp hg) (vnat_mem_omega k))
      (h k (finiteOrdinal_mem_iff.mp hi))).symm

/-- **Source:** Jech, Chapter 4, interval neighborhoods of continued-fraction prefixes, p.42.
**Definition:** The open ordinal prefix interval lies strictly between the two cuts of the endpoint graph at the given length.
**Rationale:** These are the real neighborhoods corresponding to prefix cylinders.
**Formalization:** The given length is an internal ordinal and both endpoints are actual cuts. -/
noncomputable def continuedFractionOrdinalOpenInterval (f n : V) : V :=
  orderInterval RealLT realSet (pairFirst (value (continuedFractionEndpoints f) n))
    (pairSecond (value (continuedFractionEndpoints f) n))

/-- **Source:** Jech, Chapter 4, the continued-fraction correspondence is a homeomorphism, p.42.
**Statement:** Extending a prefix of internal finite length is equivalent to lying strictly between the prefix's endpoint cuts.
**Proof:** Agreement identifies the internal matrices. Conversely, sibling separation recovers every coordinate in the prefix.
**Formalization:** The length, prefix function, and interval are all internal sets. -/
theorem continuedFraction_cylinder_iff_interval_ordinal {f g n : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V)) (hn : n ∈ˢ omega) :
    g ∈ˢ baireCylinder (bairePrefix f n) ↔ continuedFractionReal g ∈ˢ continuedFractionOrdinalOpenInterval f n := by
  classical
  rw [mem_baireCylinder_iff_values (bairePrefix_function hf hn) hn,
    continuedFractionOrdinalOpenInterval, mem_orderInterval]
  constructor
  · rintro ⟨_, h⟩
    have he := continuedFractionOrdinalMatrix_congr (a := continuedFractionOrdinalDigit f)
      (b := continuedFractionOrdinalDigit g) hn (by
        intro i hi
        have hval := (bairePrefix_value hf hn hi).symm.trans (h i hi).symm
        rw [continuedFractionOrdinalDigit, continuedFractionOrdinalDigit, hval])
    have h' := continuedFractionReal_interior_ordinal g hn
    dsimp only at h'
    rw [continuedFractionEndpoints, value_graph_on _ _ hn, ← he] at h'
    rw [continuedFractionEndpoints, value_graph_on _ _ hn]
    exact ⟨(continuedFractionReal_spec_ordinal g).1, h'⟩
  · intro h
    refine ⟨hg, fun i hi => ?_⟩
    have hiw := ordinal_omega.transitive _ _ hn hi
    have hval := continuedFraction_interval_agreement_ordinal f g hn h.2 i hi
    simp only [continuedFractionOrdinalDigit, ite_eq_left (function_value_mem (mem_baireSpace.mp hf) hiw),
      ite_eq_left (function_value_mem (mem_baireSpace.mp hg) hiw)] at hval
    rw [bairePrefix_value hf hn hi]
    exact hval.symm

/-- **Source:** Jech, Chapter 4, the continued-fraction correspondence is a homeomorphism, p.42.
**Statement:** A Baire point extends a given prefix exactly when its value lies strictly between that prefix's rational endpoints.
**Proof:** Prefix agreement identifies continuant matrices; the converse is the interval-agreement theorem.
**Formalization:** This is the exact cylinder and real-interval correspondence on the internal carriers. -/
theorem continuedFraction_cylinder_iff_interval {f g : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V)) (n : Nat) :
    g ∈ˢ baireCylinder (bairePrefix f (vnat n)) ↔
      continuedFractionReal g ∈ˢ orderInterval RealLT realSet
        (realOfRat (continuedFractionLeft (continuedFractionMatrix (continuedFractionDigits f) n)))
        (realOfRat (continuedFractionRight (continuedFractionMatrix (continuedFractionDigits f) n))) := by
  rw [continuedFraction_prefix_iff_digits hf hg n, mem_orderInterval]
  constructor
  · intro h
    have he := continuedFractionMatrix_congr h
    rw [he]
    exact ⟨(continuedFractionReal_spec_ordinal g).1, continuedFractionReal_interior g n⟩
  · intro h
    exact continuedFraction_interval_agreement f g n h.2

/-!
## The two directions of continuity

Fixing a long prefix makes its interval uniformly short, independently
of the subsequent digits. Thus any sufficiently small real neighborhood
of the value contains the image of a prefix cylinder. This proves
continuity of evaluation.

For the inverse map, there is an even more direct neighborhood argument.
A cylinder around the recovered expansion corresponds to the open
rational-endpoint interval just proved. Intersecting that interval with
the irrational unit interval gives an open neighborhood whose inverse
image stays inside the cylinder. Both topologies are the actual internal
families constructed earlier, and the two maps are actual set graphs.

<details class="proof" markdown="1">
<summary>Continuity and the homeomorphism</summary>

Given a real-open neighborhood of the value, take a positive-radius
metric ball inside it. Choose a positive rational smaller than that
radius. The uniform continued-fraction width estimate supplies a prefix
whose endpoint width is smaller than this rational. Two values in that
prefix interval have distance at most its width, so the cylinder maps
into the original neighborhood.

Conversely, refine a Baire-open neighborhood to a prefix cylinder.
The corresponding interval has rational endpoints and is open in the
real topology. Its trace on the irrational carrier contains the point
and maps back into the cylinder. Local openness gives continuous
preimages in each direction, completing the homeomorphism.

</details>
-/

/-- **Source:** Jech, Chapter 4, irrational subspace of the real line, p.42.
**Statement:** The irrational unit interval is a subset of the real carrier.
**Proof:** Its irrationality premise includes real membership.
**Formalization:** Supplies the carrier inclusion required by subspace topology. -/
theorem irrationalUnitInterval_subset : (irrationalUnitInterval : V) ⊆ˢ realSet :=
  fun _ hx => (mem_irrationalSet_iff.mp (mem_irrationalUnitInterval_iff.mp hx).1).1

/-- **Source:** Jech, Chapter 4, topology on the irrational unit interval, p.42.
**Definition:** The irrational unit interval carries the subspace topology inherited from the actual real line.
**Rationale:** This is the target topology in the continued-fraction homeomorphism.
**Formalization:** The topology is the internal family of traces of real-open sets. -/
noncomputable def irrationalUnitTopology : V :=
  subspaceTopology realTopology irrationalUnitInterval

/-- **Source:** Jech, Chapter 4, irrational subspace topology, p.42.
**Statement:** The specified open family is a topology on the irrational unit interval.
**Proof:** Restrict the proved real topology to the proved real subset.
**Formalization:** All topology axioms apply to the exact constructed carrier. -/
theorem irrationalUnit_topology :
    IsTopologyOn (irrationalUnitTopology : V) irrationalUnitInterval :=
  subspaceTopology_isTopology real_topology irrationalUnitInterval_subset

/-- **Source:** Jech, Chapter 4, evaluation after inverse expansion, p.42.
**Statement:** Evaluating the inverse graph's expansion recovers each irrational unit-interval point.
**Proof:** Use the inverse law of the actual bijection and evaluate its graph.
**Formalization:** Connects the abstract inverse graph with the continued-fraction assignment. -/
theorem continuedFractionMap_inverse_value {x : V} (hx : x ∈ˢ (irrationalUnitInterval : V)) :
    continuedFractionReal (value (Jech.Chapter01.inverse continuedFractionMap) x) = x := by
  have hf := function_value_mem (inverse_isBijectionFrom continuedFractionMap_bijective).1 hx
  have he := bijection_value_inverse continuedFractionMap_bijective hx
  change value (graph baireSpace continuedFractionReal) _ = x at he
  rwa [value_graph_on baireSpace continuedFractionReal hf] at he

/-- **Source:** Jech, Chapter 4, continuity of infinite continued fractions, p.42.
**Statement:** The continued-fraction graph is continuous from Baire space to the irrational unit interval.
**Proof:** A sufficiently long prefix has diameter smaller than any prescribed positive real radius.
**Formalization:** Proves open-preimage continuity using actual prefix cylinders and metric balls. -/
theorem continuedFractionMap_continuous :
    IsContinuousFrom (continuedFractionMap : V) baireSpace baireTopology
      irrationalUnitInterval irrationalUnitTopology := by
  refine ⟨continuedFractionMap_function, ?_⟩
  intro U hU
  apply baire_isTopology.open_of_local
  intro f hfU
  obtain ⟨hf, hv⟩ := (preimage_mem_iff continuedFractionMap_function).mp hfU
  change value (graph baireSpace continuedFractionReal) f ∈ˢ U at hv
  rw [value_graph_on baireSpace continuedFractionReal hf] at hv
  obtain ⟨W, hW, rfl⟩ := mem_subspaceTopology.mp hU
  have hvW := (mem_inter.mp hv).2
  rw [← realMetric_topology] at hW
  obtain ⟨e, he, hepos, hball⟩ := (mem_metricTopology.mp hW).2 _ hvW
  obtain ⟨N, hN, hsmall⟩ := continuedFractionOrdinalWidth_small_real he hepos
  refine ⟨baireCylinder (bairePrefix f N),
    baireCylinder_open (bairePrefix_mem hf hN), bairePrefix_self_mem hf, ?_⟩
  intro g hgC
  have hfg := (mem_baireCylinder_iff_values (bairePrefix_function hf hN) hN).mp hgC
  have hsame := continuedFractionOrdinalInterval_congr (f := f) (g := g) hN (fun i hi =>
    (bairePrefix_value hf hN hi).symm.trans (hfg.2 i hi).symm)
  apply (preimage_mem_iff continuedFractionMap_function).mpr
  refine ⟨hfg.1, ?_⟩
  change value (graph baireSpace continuedFractionReal) g ∈ˢ _
  rw [value_graph_on baireSpace continuedFractionReal hfg.1]
  refine mem_inter.mpr ⟨continuedFractionReal_mem_unit g, hball _ ?_⟩
  have hgi := continuedFractionReal_mem_ordinalInterval g hN
  rw [← hsame] at hgi
  have hbound := closedRealInterval_distance_bound (continuedFractionReal_mem_ordinalInterval f hN) hgi
  apply mem_metricBall.mpr
  refine ⟨(continuedFractionReal_spec_ordinal g).1, ?_⟩
  rw [metricDistance_realMetric (continuedFractionReal_spec_ordinal f).1 (continuedFractionReal_spec_ordinal g).1]
  exact RealLT.of_subset_of_lt hbound (hsmall f N hN (Subset.refl _))

/-- **Source:** Jech, Chapter 4, continuity of recovered continued-fraction digits, p.42.
**Statement:** The inverse continued-fraction graph is continuous from the irrational unit interval to Baire space.
**Proof:** A target prefix cylinder corresponds exactly to the trace of its rational-endpoint interval.
**Formalization:** Uses the canonical internal inverse graph and the exact cylinder correspondence. -/
theorem continuedFractionMap_inverse_continuous :
    IsContinuousFrom (Jech.Chapter01.inverse (continuedFractionMap : V))
      irrationalUnitInterval irrationalUnitTopology baireSpace baireTopology := by
  have hinv := (inverse_isBijectionFrom (continuedFractionMap_bijective (V := V))).1
  refine ⟨hinv, ?_⟩
  intro U hU
  apply irrationalUnit_topology.open_of_local
  intro x hxU
  obtain ⟨hx, hfU⟩ := (preimage_mem_iff hinv).mp hxU
  let f := value (Jech.Chapter01.inverse (continuedFractionMap : V)) x
  have hf : f ∈ˢ (baireSpace : V) := function_value_mem hinv hx
  have hfx : continuedFractionReal f = x := continuedFractionMap_inverse_value hx
  obtain ⟨n, hn, hC⟩ := baire_open_prefix hU hfU
  let I := continuedFractionOrdinalOpenInterval f n
  have hI : I ∈ˢ (realTopology : V) := by
    obtain ⟨a, ha, b, hb, he⟩ := mem_prod.mp (function_value_mem (continuedFractionEndpoints_function f) hn)
    apply (intervals_basis_orderTopology real_dense real_noEndpoints).1
    apply mem_intervalBasis.mpr
    refine ⟨a, ha, b, hb, ?_⟩
    unfold I continuedFractionOrdinalOpenInterval
    rw [he, pairFirst_kpair, pairSecond_kpair]
  refine ⟨inter irrationalUnitInterval I, mem_subspaceTopology.mpr ⟨I, hI, rfl⟩,
    mem_inter.mpr ⟨hx, ?_⟩, ?_⟩
  · rw [← hfx]
    exact mem_orderInterval.mpr ⟨(continuedFractionReal_spec_ordinal f).1, continuedFractionReal_interior_ordinal f hn⟩
  · intro y hy
    obtain ⟨hy, hyI⟩ := mem_inter.mp hy
    apply (preimage_mem_iff hinv).mpr
    refine ⟨hy, hC _ ?_⟩
    have hg := function_value_mem hinv hy
    apply (continuedFraction_cylinder_iff_interval_ordinal hf hg hn).mpr
    rw [continuedFractionMap_inverse_value hy]
    exact hyI

/-- **Source:** Jech, Chapter 4, continued-fraction homeomorphism, p.42.
**Statement:** The specified continued-fraction graph is a homeomorphism between Baire space and the irrational unit interval.
**Proof:** Combine its bijection and the two checked continuity directions.
**Formalization:** The witness is the actual continued-fraction graph, with convergence and inverse reconstruction already proved. -/
theorem continuedFraction_homeomorphism :
    IsHomeomorphismFrom (continuedFractionMap : V) baireSpace baireTopology
      irrationalUnitInterval irrationalUnitTopology :=
  ⟨continuedFractionMap_bijective, continuedFractionMap_continuous,
    continuedFractionMap_inverse_continuous⟩

/-- **Source:** Jech, Chapter 4, the Baire-space model of irrationals, p.42.
**Statement:** Baire space is homeomorphic to the irrational points of the open unit interval.
**Proof:** Use the explicitly constructed continued-fraction graph.
**Formalization:** This is the unit-interval form; passing to the whole irrational line is a separate construction. -/
theorem baire_homeomorphic_irrationalUnitInterval :
    Homeomorphic (baireSpace : V) baireTopology irrationalUnitInterval irrationalUnitTopology :=
  ⟨continuedFractionMap, continuedFraction_homeomorphism⟩

end Jech.Chapter04
