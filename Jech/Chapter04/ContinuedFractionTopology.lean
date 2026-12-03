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

/-- **Source:** Jech, Chapter 4, uniqueness and continuity of the continued-fraction correspondence, p.42.
**Statement:** A continued-fraction value inside a prefix interval has
exactly that finite list of decoded digits.
**Proof:** Induct on length and exclude distinct child intervals using their separated endpoints.
**Formalization:** The statement concerns the actual decoded values; no arbitrary first-difference choice is used. -/
theorem continuedFraction_interval_agreement (f g : V) (n : Nat)
    (h : RealLT (realOfRat (continuedFractionLeft
      (continuedFractionMatrix (continuedFractionDigits f) n))) (continuedFractionReal g) ∧
      RealLT (continuedFractionReal g) (realOfRat (continuedFractionRight
        (continuedFractionMatrix (continuedFractionDigits f) n)))) :
    ∀ k, k < n → continuedFractionDigits f k = continuedFractionDigits g k := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have hn := continuedFractionMatrix_nested (continuedFractionDigits f) n
    have hp := ih ⟨RealLT.of_subset_of_lt (realOfRat_subset_of_le hn.1) h.1,
      h.2.of_lt_of_subset (realOfRat_subset_of_le hn.2)⟩
    have hm := continuedFractionMatrix_congr hp
    have hd : continuedFractionDigits f n = continuedFractionDigits g n := by
      apply Classical.byContradiction
      intro hne
      have hs := continuedFractionStep_separated
        (continuedFractionMatrix_den_pos (continuedFractionDigits f) n)
        (continuedFractionMatrix_determinant (continuedFractionDigits f) n) hne
      have hg := continuedFractionReal_interior g (n + 1)
      simp only [continuedFractionMatrix] at h hg
      rw [← hm] at hg
      rcases hs with hs | hs
      · have hh := (h.2.of_lt_of_subset (realOfRat_subset_of_le hs)).trans hg.1
        exact hh.2 rfl
      · have hh := (hg.2.of_lt_of_subset (realOfRat_subset_of_le hs)).trans h.1
        exact hh.2 rfl
    intro k hk
    by_cases hkn : k < n
    · exact hp k hkn
    · have he : k = n := by omega
      exact he ▸ hd

/-- **Source:** Jech, Chapter 4, unique irrational expansion, p.42.
**Statement:** Two Baire points with the same continued-fraction value are equal as internal graphs.
**Proof:** Recover each finite prefix from the common value, decode its natural entries injectively, and use function extensionality.
**Formalization:** Equality of external digit streams is converted back to equality of the original internal functions. -/
theorem continuedFractionReal_injective {f g : V}
    (hf : f ∈ˢ (baireSpace : V)) (hg : g ∈ˢ (baireSpace : V))
    (he : continuedFractionReal f = continuedFractionReal g) : f = g := by
  have hF := mem_baireSpace.mp hf
  have hG := mem_baireSpace.mp hg
  apply function_ext hF.1 hG.1 (hF.2.1.trans hG.2.1.symm)
  intro i hi
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp (hF.2.1 ▸ hi)
  have hn := continuedFractionReal_interior f (n + 1)
  rw [he] at hn
  exact naturalValue_injective (function_value_mem hF (vnat_mem_omega n))
    (function_value_mem hG (vnat_mem_omega n))
    (continuedFraction_interval_agreement f g (n + 1) hn n (by omega))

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
    exact ⟨(continuedFractionReal_spec g).1, continuedFractionReal_interior g n⟩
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
  obtain ⟨q, hq, hqe⟩ := real_positive_member he hepos
  have hqr : RealLT (realOfRat q) e :=
    (rationalReal_lt_real_iff (rationalCode_mem q) he).mpr hqe
  obtain ⟨N, hN⟩ := continuedFractionMatrix_width_small hq
  refine ⟨baireCylinder (bairePrefix f (vnat N)),
    baireCylinder_open (bairePrefix_mem hf (vnat_mem_omega N)), bairePrefix_self_mem hf, ?_⟩
  intro g hgC
  have hg := (mem_baireCylinder.mp hgC).1
  apply (preimage_mem_iff continuedFractionMap_function).mpr
  refine ⟨hg, ?_⟩
  change value (graph baireSpace continuedFractionReal) g ∈ˢ _
  rw [value_graph_on baireSpace continuedFractionReal hg]
  refine mem_inter.mpr ⟨continuedFractionReal_mem_unit g, hball _ ?_⟩
  have hgi := mem_orderInterval.mp ((continuedFraction_cylinder_iff_interval hf hg N).mp hgC)
  have hbound := continuedFractionInterval_distance_bound f N
    ((continuedFractionReal_spec f).2 N)
    (mem_closedOrderInterval.mpr ⟨hgi.1, Or.inl hgi.2.1, Or.inl hgi.2.2⟩)
  apply mem_metricBall.mpr
  refine ⟨(continuedFractionReal_spec g).1, ?_⟩
  rw [metricDistance_realMetric (continuedFractionReal_spec f).1 (continuedFractionReal_spec g).1]
  exact RealLT.of_subset_of_lt hbound
    (((realOfRat_lt_iff _ _).mpr (hN (continuedFractionDigits f) N (Nat.le_refl N))).trans hqr)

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
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  let I : V := orderInterval RealLT realSet
    (realOfRat (continuedFractionLeft (continuedFractionMatrix (continuedFractionDigits f) N)))
    (realOfRat (continuedFractionRight (continuedFractionMatrix (continuedFractionDigits f) N)))
  have hI : I ∈ˢ (realTopology : V) :=
    (intervals_basis_orderTopology real_dense real_noEndpoints).1 _
      (mem_intervalBasis.mpr ⟨_, realOfRat_mem _, _, realOfRat_mem _, rfl⟩)
  refine ⟨inter irrationalUnitInterval I, mem_subspaceTopology.mpr ⟨I, hI, rfl⟩,
    mem_inter.mpr ⟨hx, ?_⟩, ?_⟩
  · rw [← hfx]
    exact mem_orderInterval.mpr ⟨(continuedFractionReal_spec f).1, continuedFractionReal_interior f N⟩
  · intro y hy
    obtain ⟨hy, hyI⟩ := mem_inter.mp hy
    apply (preimage_mem_iff hinv).mpr
    refine ⟨hy, hC _ ?_⟩
    have hg := function_value_mem hinv hy
    apply (continuedFraction_cylinder_iff_interval hf hg N).mpr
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
