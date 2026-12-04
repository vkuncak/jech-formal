import Jech.Chapter04.BaireSpace
import Jech.Chapter04.SequentialTrees
import Jech.Chapter04.MetricConstructions

/-!
# Cantor space as binary sequences

## The binary subspace of Baire space

The **Cantor space** is $2^\omega$, the set of all infinite sequences
whose entries are zero or one. We use the internal natural ordinal
$2=\{0,1\}$ as the two-element value set. Every binary sequence is
therefore a Baire point, and every finite prefix is a member of the
already constructed carrier of finite sequences in two.

For a finite binary sequence $s$, its Cantor cylinder consists of the
binary infinite sequences extending it. These cylinders form a
countable basis. They are exactly the intersections of the corresponding
Baire cylinders with the binary carrier, so this topology is the
topology inherited from Baire space.

The distinction between Cantor space and a Cantor subset of the real
line is representational. Here the points are actual binary function
graphs. A later homeomorphism may realize the same topological space
as a closed real subset, such as the middle-thirds Cantor set.

<details class="proof" markdown="1">
<summary>Proof of the binary-cylinder basis</summary>

The empty prefix covers the whole carrier. If two cylinders meet,
their finite prefixes extend to the same function and hence are
comparable; the longer prefix supplies a common refinement. Binary
prefixes form a subset of the countable finite-natural-sequence
carrier, and their cylinders are its replacement image.

An open Baire neighborhood of a binary point contains a cylinder
of one of that point's finite binary prefixes. Conversely, any union
of binary cylinders is the intersection of the binary carrier with
the union of the corresponding Baire cylinders. This proves the
exact inherited-topology characterization without choosing a
neighborhood uniformly for every point.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Cantor space among Polish-space examples
and in Exercise 4.19, pp.44–45.
**Definition:** Cantor space is the internal set of functions from omega into two.
**Rationale:** Its points are infinite binary sequences.
**Formalization:** Uses the existing actual function-space carrier. -/
noncomputable def cantorSpace : V := functionSet omega (vsucc (vsucc empty))

/-- **Source:** Jech, Chapter 4, binary-sequence model of Cantor space,
pp.44–45. **Statement:** A Cantor point is exactly an internal function
from omega into two. **Proof:** Apply function-space membership.
**Formalization:** Includes the exact domain and binary range conditions. -/
theorem mem_cantorSpace {f : V} :
    f ∈ˢ (cantorSpace : V) ↔ IsFunctionFrom f omega (vsucc (vsucc empty)) := mem_functionSet

/-- **Source:** Jech, Chapter 4, binary coordinates as natural coordinates,
pp.44–45. **Statement:** The internal two-element ordinal is contained in omega.
**Proof:** Omega is transitive and contains each natural numeral.
**Formalization:** This connects binary function ranges to the Baire carrier. -/
theorem two_subset_omega : (vsucc (vsucc empty) : V) ⊆ˢ omega :=
  ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))

/-- **Source:** Jech, Chapter 4, Cantor space as a Baire subspace, pp.44–45.
**Statement:** Every binary sequence is a Baire point.
**Proof:** Its exact domain remains omega and its binary range lies in omega.
**Formalization:** Gives inclusion of the actual two function-space carriers. -/
theorem cantor_subset_baire : (cantorSpace : V) ⊆ˢ baireSpace := by
  intro f hf
  have h := mem_cantorSpace.mp hf
  exact mem_baireSpace.mpr ⟨h.1, h.2.1, Subset.trans h.2.2 two_subset_omega⟩

/-- **Source:** Jech, Chapter 4, finite binary nodes for Cantor-space constructions,
pp.40,44–45. **Statement:** Every finite binary sequence is a finite natural sequence.
**Proof:** Enlarge its value carrier from two to omega.
**Formalization:** Reuses the established finite-sequence carrier and its monotonicity. -/
theorem binarySequences_subset_natural :
    finiteSequences (vsucc (vsucc empty) : V) ⊆ˢ finiteSequences omega := finiteSequences_mono two_subset_omega

/-- **Source:** Jech, Chapter 4, finite binary prefixes, pp.40,44–45.
**Statement:** A Cantor point restricted to a natural length is a function
from that exact length into two.
**Proof:** Restriction preserves functionality and binary range; natural transitivity gives the domain.
**Formalization:** The prefix remains the same actual restriction used for Baire space. -/
theorem cantorPrefix_function {f n : V} (hf : f ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) : IsFunctionFrom (bairePrefix f n) n (vsucc (vsucc empty)) := by
  have h := mem_cantorSpace.mp hf
  refine ⟨restrict_isFunction h.1 n, ?_, ?_⟩
  · apply dom_restrict_eq_of_subset
    rw [h.2.1]
    exact ordinal_omega.subset_of_mem hn
  · exact fun x hx => h.2.2 x (ran_mono (restrict_subset f n) x hx)

/-- **Source:** Jech, Chapter 4, finite binary prefixes, pp.40,44–45.
**Statement:** Every natural-length prefix of a Cantor point is a finite binary sequence.
**Proof:** Package the exact restricted function specification.
**Formalization:** The length witness belongs to the internal omega. -/
theorem cantorPrefix_mem {f n : V} (hf : f ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) : bairePrefix f n ∈ˢ finiteSequences (vsucc (vsucc empty) : V) :=
  mem_finiteSequences.mpr ⟨n, hn, cantorPrefix_function hf hn⟩

/-- **Source:** Jech, Chapter 4, empty binary prefix, pp.40,44–45.
**Statement:** The empty graph is a finite binary sequence.
**Proof:** It is the unique function on the natural zero domain.
**Formalization:** The codomain is the actual internal two-element ordinal. -/
theorem empty_mem_finiteSequences_two : (empty : V) ∈ˢ finiteSequences (vsucc (vsucc empty)) := by
  refine mem_finiteSequences.mpr ⟨empty, empty_mem_omega, ?_⟩
  apply mem_functionSet.mp
  rw [functionSet_empty_domain]
  exact mem_sing.mpr rfl

/-- **Source:** Jech, Chapter 4, Cantor-space cylinders, pp.44–45.
**Definition:** A binary cylinder consists of the Cantor points extending
its finite prefix. **Rationale:** It specifies finitely much binary information.
**Formalization:** Separation bounds it by the actual binary function-space carrier. -/
noncomputable def cantorCylinder (s : V) : V := sep cantorSpace (fun f => s ⊆ˢ f)

/-- **Source:** Jech, Chapter 4, Cantor-space cylinders, pp.44–45.
**Statement:** Binary-cylinder membership is Cantor membership and graph extension.
**Proof:** Expand Separation.
**Formalization:** No external stream representation replaces the function graph. -/
theorem mem_cantorCylinder {s f : V} :
    f ∈ˢ cantorCylinder s ↔ f ∈ˢ (cantorSpace : V) ∧ s ⊆ˢ f := mem_sep

/-- **Source:** Jech, Chapter 4, Cantor space inherits Baire neighborhoods,
pp.44–45. **Statement:** A Cantor cylinder is the intersection of Cantor space
with the corresponding Baire cylinder.
**Proof:** Cantor points are Baire points, with the same extension condition.
**Formalization:** This is equality of the actual internal neighborhood sets. -/
theorem cantorCylinder_eq_inter_baire (s : V) :
    cantorCylinder s = inter cantorSpace (baireCylinder s) := by
  apply ext
  intro f
  constructor
  · intro hf
    have h := mem_cantorCylinder.mp hf
    exact mem_inter.mpr ⟨h.1, mem_baireCylinder.mpr ⟨cantor_subset_baire f h.1, h.2⟩⟩
  · intro hf
    have h := mem_inter.mp hf
    exact mem_cantorCylinder.mpr ⟨h.1, (mem_baireCylinder.mp h.2).2⟩

/-- **Source:** Jech, Chapter 4, prefix neighborhoods in Cantor space,
pp.44–45. **Statement:** Every Cantor point belongs to its own prefix cylinder.
**Proof:** A restriction is a subgraph of its original function.
**Formalization:** Uses the same internal prefix operation as the Baire development. -/
theorem cantorPrefix_self_mem {f n : V} (hf : f ∈ˢ (cantorSpace : V)) :
    f ∈ˢ cantorCylinder (bairePrefix f n) :=
  mem_cantorCylinder.mpr ⟨hf, restrict_subset f n⟩

/-- **Source:** Jech, Chapter 4, Cantor-space basis, pp.44–45.
**Definition:** The binary-cylinder basis is indexed by all finite binary sequences.
**Rationale:** These prefixes give the finite observations of a binary point.
**Formalization:** Replacement forms an internal family of actual neighborhoods. -/
noncomputable def cantorBasis : V := image cantorCylinder (finiteSequences (vsucc (vsucc empty)))

/-- **Source:** Jech, Chapter 4, Cantor-space basis, pp.44–45.
**Statement:** Binary cylinders satisfy the basis axioms on Cantor space.
**Proof:** The empty cylinder covers the carrier, and compatible finite prefixes are comparable.
**Formalization:** Reduces compatibility to the already proved internal natural-prefix comparison. -/
theorem cantorBasis_family : IsBasisFamily (cantorBasis : V) cantorSpace := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨s, _, rfl⟩ := mem_image.mp hU
    exact mem_power.mpr sep_subset
  · intro f hf
    exact ⟨cantorCylinder empty, mem_image.mpr ⟨empty, empty_mem_finiteSequences_two, rfl⟩,
      mem_cantorCylinder.mpr ⟨hf, empty_subset f⟩⟩
  · intro U hU W hW f hf
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hU
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hW
    have hfs := mem_cantorCylinder.mp (mem_inter.mp hf).1
    have hft := mem_cantorCylinder.mp (mem_inter.mp hf).2
    have hc := finiteSequences_comparable_in_extension
      (binarySequences_subset_natural s hs) (binarySequences_subset_natural t ht)
      (mem_cantorSpace.mp hfs.1).1 hfs.2 hft.2
    rcases hc with hst | hts
    · refine ⟨cantorCylinder t, mem_image.mpr ⟨t, ht, rfl⟩, (mem_inter.mp hf).2, ?_⟩
      intro g hg
      have h := mem_cantorCylinder.mp hg
      exact mem_inter.mpr ⟨mem_cantorCylinder.mpr ⟨h.1, Subset.trans hst h.2⟩, hg⟩
    · refine ⟨cantorCylinder s, mem_image.mpr ⟨s, hs, rfl⟩, (mem_inter.mp hf).1, ?_⟩
      intro g hg
      have h := mem_cantorCylinder.mp hg
      exact mem_inter.mpr ⟨hg, mem_cantorCylinder.mpr ⟨h.1, Subset.trans hts h.2⟩⟩

/-- **Source:** Jech, Chapter 4, Cantor-space topology, pp.44–45.
**Definition:** The Cantor topology is generated by the finite binary cylinders.
**Rationale:** Infinite binary points are close when long initial prefixes agree.
**Formalization:** The topology is an actual internal family generated from a proved basis. -/
noncomputable def cantorTopology : V := topologyFromBasis cantorSpace cantorBasis

/-- **Source:** Jech, Chapter 4, Cantor-space topology, pp.44–45.
**Statement:** Binary cylinders generate a topology on Cantor space.
**Proof:** Apply basis generation.
**Formalization:** No topological properties are assumed of the binary carrier. -/
theorem cantor_isTopology : IsTopologyOn (cantorTopology : V) cantorSpace :=
  topologyFromBasis_isTopology cantorBasis_family

/-- **Source:** Jech, Chapter 4, Cantor-space basis, pp.44–45.
**Statement:** The binary cylinders form a basis of the constructed topology.
**Proof:** Apply the basis-generation theorem.
**Formalization:** Exposes the exact internal basis witness. -/
theorem cantor_isBasis : IsBasisOn (cantorBasis : V) cantorTopology cantorSpace :=
  basis_topologyFromBasis cantorBasis_family

/-- **Source:** Jech, Chapter 4, open binary cylinders, pp.44–45.
**Statement:** Every finite-binary-prefix cylinder is open in Cantor space.
**Proof:** It belongs to the verified basis.
**Formalization:** The finite binary carrier is the only prefix premise. -/
theorem cantorCylinder_open {s : V} (hs : s ∈ˢ finiteSequences (vsucc (vsucc empty) : V)) :
    cantorCylinder s ∈ˢ (cantorTopology : V) :=
  cantor_isBasis.1 _ (mem_image.mpr ⟨s, hs, rfl⟩)

/-- **Source:** Jech, Chapter 4, Cantor-space finite neighborhoods, pp.44–45.
**Statement:** Every open neighborhood of a Cantor point contains one
of its own natural-prefix cylinders.
**Proof:** Refine by a basis cylinder and recover its prefix from the common infinite extension.
**Formalization:** Returns the actual natural length and the cylinder inclusion. -/
theorem cantor_open_prefix {U f : V} (hU : U ∈ˢ (cantorTopology : V)) (hf : f ∈ˢ U) :
    ∃ n, n ∈ˢ (omega : V) ∧ cantorCylinder (bairePrefix f n) ⊆ˢ U := by
  obtain ⟨W, hW, hfW, hWU⟩ := cantor_isBasis.2.2 U hU f hf
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hW
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  have h := mem_cantorCylinder.mp hfW
  have hsnω : IsFunctionFrom s n omega := ⟨hsn.1, hsn.2.1, Subset.trans hsn.2.2 two_subset_omega⟩
  have he := bairePrefix_eq_of_subset hsnω (cantor_subset_baire f h.1) hn h.2
  exact ⟨n, hn, he.symm ▸ hWU⟩

/-- **Source:** Jech, Chapter 4, Cantor topology inherited from Baire space,
pp.44–45. **Statement:** Intersecting a Baire-open set with Cantor space gives a Cantor-open set.
**Proof:** At a binary point, refine the Baire neighborhood by its own finite binary prefix.
**Formalization:** The ambient and relative carriers remain explicit. -/
theorem cantor_inter_open {O : V} (hO : O ∈ˢ (baireTopology : V)) :
    inter cantorSpace O ∈ˢ (cantorTopology : V) := by
  apply cantor_isTopology.open_of_local
  intro f hf
  have h := mem_inter.mp hf
  obtain ⟨n, hn, hprefix⟩ := baire_open_prefix hO h.2
  refine ⟨cantorCylinder (bairePrefix f n), cantorCylinder_open (cantorPrefix_mem h.1 hn),
    cantorPrefix_self_mem h.1, ?_⟩
  intro g hg
  have hg' := mem_cantorCylinder.mp hg
  exact mem_inter.mpr ⟨hg'.1, hprefix g (mem_baireCylinder.mpr
    ⟨cantor_subset_baire g hg'.1, hg'.2⟩)⟩

/-- **Source:** Jech, Chapter 4, inherited Cantor topology, pp.44–45.
**Statement:** A set is Cantor-open exactly when it is the intersection
of Cantor space with a Baire-open set.
**Proof:** Unite all ambient cylinders whose binary intersections refine the given open set.
**Formalization:** The ambient union is formed by bounded Separation and Replacement, with no neighborhood choice function. -/
theorem cantor_open_iff_ambient {U : V} : U ∈ˢ (cantorTopology : V) ↔
    ∃ O, O ∈ˢ (baireTopology : V) ∧ U = inter cantorSpace O := by
  constructor
  · intro hU
    let C := sep (finiteSequences (vnat 2 : V)) (fun s => cantorCylinder s ⊆ˢ U)
    let O := sUnion (image baireCylinder C)
    have hO : O ∈ˢ (baireTopology : V) := by
      apply baire_isTopology.union_mem
      intro W hW
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hW
      exact baireCylinder_open (binarySequences_subset_natural s (mem_sep.mp hs).1)
    refine ⟨O, hO, ?_⟩
    apply ext
    intro f
    constructor
    · intro hf
      obtain ⟨W, hW, hfW, hWU⟩ := cantor_isBasis.2.2 U hU f hf
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hW
      have h := mem_cantorCylinder.mp hfW
      exact mem_inter.mpr ⟨h.1, mem_sUnion.mpr ⟨baireCylinder s,
        mem_image.mpr ⟨s, mem_sep.mpr ⟨hs, hWU⟩, rfl⟩,
        mem_baireCylinder.mpr ⟨cantor_subset_baire f h.1, h.2⟩⟩⟩
    · intro hf
      have h := mem_inter.mp hf
      obtain ⟨W, hW, hfW⟩ := mem_sUnion.mp h.2
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hW
      exact (mem_sep.mp hs).2 f (mem_cantorCylinder.mpr ⟨h.1, (mem_baireCylinder.mp hfW).2⟩)
  · rintro ⟨O, hO, rfl⟩
    exact cantor_inter_open hO

/-- **Source:** Jech, Chapter 4, closed binary cylinders, pp.44–45.
**Statement:** Every finite binary cylinder is closed as well as open in Cantor space.
**Proof:** Its relative complement is the intersection with the open complement of the ambient Baire cylinder.
**Formalization:** Uses the exact inherited-topology characterization. -/
theorem cantorCylinder_closed {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    IsClosed cantorTopology cantorSpace (cantorCylinder s) := by
  refine ⟨sep_subset, cantor_open_iff_ambient.mpr ⟨diff baireSpace (baireCylinder s),
    (baireCylinder_closed (binarySequences_subset_natural s hs)).2, ?_⟩⟩
  apply ext
  intro f
  constructor
  · intro hf
    have h := mem_diff.mp hf
    exact mem_inter.mpr ⟨h.1, mem_diff.mpr ⟨cantor_subset_baire f h.1,
      fun hB => h.2 (mem_cantorCylinder.mpr ⟨h.1, (mem_baireCylinder.mp hB).2⟩)⟩⟩
  · intro hf
    have h := mem_inter.mp hf
    exact mem_diff.mpr ⟨h.1, fun hC => (mem_diff.mp h.2).2
      (mem_baireCylinder.mpr ⟨cantor_subset_baire f h.1, (mem_cantorCylinder.mp hC).2⟩)⟩

/-- **Source:** Jech, Chapter 4, countable basis of Cantor space, pp.44–45.
**Statement:** The finite binary prefix carrier is at most countable.
**Proof:** It is a subset of the countable finite-natural-sequence carrier.
**Formalization:** The countability bound uses an internal injection. -/
theorem binarySequences_atMostCountable : AtMostCountable (finiteSequences (vnat 2 : V)) :=
  countable_subset_atMostCountable finiteSequences_omega_countable binarySequences_subset_natural

/-- **Source:** Jech, Chapter 4, Cantor-space second countability, pp.44–45.
**Statement:** Cantor space has an at most countable clopen basis.
**Proof:** Its binary-cylinder basis is a replacement image of an at most countable carrier.
**Formalization:** The actual basis family is supplied as the second-countability witness. -/
theorem cantor_secondCountable : IsSecondCountable (cantorTopology : V) cantorSpace :=
  ⟨cantorBasis, cantor_isBasis, atMostCountable_image binarySequences_atMostCountable cantorCylinder⟩

/-!
## Canonical binary extensions and closedness

Every finite binary prescription has a canonical infinite completion:
keep its prescribed bits and put zeros in all remaining positions.
These eventually-zero binary points form an at most countable dense
set, so the binary space is separable.

Cantor space is also a closed subset of Baire space. A natural sequence
that is not binary has some coordinate outside two. The cylinder
through that coordinate consists entirely of nonbinary points, which
shows that the complement is open. This closedness will transfer
completeness from the compatible Baire metric to its binary restriction.

<details class="proof" markdown="1">
<summary>Proof</summary>

The existing constant-tail graph construction preserves binary values
when the prefix is binary and the tail constant is zero. Hence its
image over finite binary sequences is a countable bound, and each
binary cylinder contains its own canonical zero completion.

For closedness, if every value of a Baire function lay in two, its
function graph would already belong to the binary function space.
Otherwise retain a nonbinary coordinate in a finite prefix. All
extensions preserve that value, so the corresponding ambient cylinder
lies in the complement of Cantor space.

</details>
-/

/-- **Source:** Jech, Chapter 4, canonical binary completions for Cantor
space, pp.44–45. **Statement:** The zero completion of a finite binary
sequence is a Cantor point.
**Proof:** Both its prescribed values and its tail zero belong to internal two.
**Formalization:** Reuses the explicit Baire completion graph without any infinite choice. -/
theorem cantorZeroExtend_mem {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    baireExtend s empty ∈ˢ (cantorSpace : V) := by
  classical
  obtain ⟨n, _, hsn⟩ := mem_finiteSequences.mp hs
  apply mem_cantorSpace.mpr
  apply graph_isFunctionFrom
  intro i _
  by_cases hi : i ∈ˢ dom s
  · rw [ite_eq_left hi]
    exact function_value_mem hsn (hsn.2.1 ▸ hi)
  · rw [ite_eq_right hi]
    exact mem_two_iff.mpr (Or.inl rfl)

/-- **Source:** Jech, Chapter 4, nonempty binary cylinders, pp.44–45.
**Statement:** Every finite binary cylinder contains its canonical zero completion.
**Proof:** The completion is binary and extends its defining finite graph.
**Formalization:** Supplies a specified point of each cylinder. -/
theorem cantorZeroExtend_in_cylinder {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    baireExtend s empty ∈ˢ cantorCylinder s :=
  mem_cantorCylinder.mpr ⟨cantorZeroExtend_mem hs,
    subset_baireExtend (binarySequences_subset_natural s hs) empty_mem_omega⟩

/-- **Source:** Jech, Chapter 4, nonempty Cantor-space cylinders, pp.44–45.
**Statement:** Every finite binary prefix has an infinite binary extension.
**Proof:** Use its zero completion.
**Formalization:** The witness is an actual infinite function graph. -/
theorem cantorCylinder_inhabited {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    ∃ f, f ∈ˢ cantorCylinder s := ⟨_, cantorZeroExtend_in_cylinder hs⟩

/-- **Source:** Jech, Chapter 4, Cantor-space carrier, pp.44–45.
**Statement:** Cantor space is nonempty.
**Proof:** Complete the empty binary prefix by zeros.
**Formalization:** Gives a concrete point rather than a nonempty-type assumption. -/
theorem cantor_inhabited : ∃ f, f ∈ˢ (cantorSpace : V) :=
  ⟨_, cantorZeroExtend_mem empty_mem_finiteSequences_two⟩

/-- **Source:** Jech, Chapter 4, separability of the Cantor-space example,
p.44. **Definition:** The dense binary family consists of zero completions
of finite binary sequences.
**Rationale:** One specified extension of each prefix meets every basic neighborhood.
**Formalization:** Replacement over the internal finite binary carrier forms the family. -/
noncomputable def cantorEventuallyZero : V :=
  image (fun s => baireExtend s empty) (finiteSequences (vnat 2))

/-- **Source:** Jech, Chapter 4, separability of Cantor space, p.44.
**Statement:** The eventually-zero binary family is at most countable.
**Proof:** It is an image of the at most countable finite binary carrier.
**Formalization:** Countability is witnessed internally. -/
theorem cantorEventuallyZero_atMostCountable : AtMostCountable (cantorEventuallyZero : V) :=
  atMostCountable_image binarySequences_atMostCountable _

/-- **Source:** Jech, Chapter 4, separability of Cantor space, p.44.
**Statement:** Eventually-zero binary sequences are dense in Cantor space.
**Proof:** Every finite binary cylinder contains the zero completion of its prefix.
**Formalization:** The basis-meeting criterion gives the full open-set density property. -/
theorem cantorEventuallyZero_dense :
    IsTopologicallyDense (cantorTopology : V) cantorSpace cantorEventuallyZero := by
  have hsub : (cantorEventuallyZero : V) ⊆ˢ cantorSpace := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hf
    exact cantorZeroExtend_mem hs
  apply (dense_iff_basis_meets cantor_isBasis hsub).mpr
  intro U hU _
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hU
  exact ⟨_, cantorZeroExtend_in_cylinder hs, mem_image.mpr ⟨s, hs, rfl⟩⟩

/-- **Source:** Jech, Chapter 4, separable Cantor-space example, p.44.
**Statement:** Cantor space is separable.
**Proof:** Its eventually-zero family is dense and at most countable.
**Formalization:** Supplies the explicit internal dense subset. -/
theorem cantor_separable : IsSeparable (cantorTopology : V) cantorSpace :=
  ⟨cantorEventuallyZero, cantorEventuallyZero_dense, cantorEventuallyZero_atMostCountable⟩

/-- **Source:** Jech, Chapter 4, Cantor space as a closed binary subspace,
pp.44–45. **Statement:** Cantor space is closed in Baire space.
**Proof:** A nonbinary point has a nonbinary coordinate; the prefix
through that coordinate gives an ambient cylinder disjoint from Cantor space.
**Formalization:** The differing-value witness is extracted from the exact function-range condition. -/
theorem cantor_closed_in_baire : IsClosed (baireTopology : V) baireSpace cantorSpace := by
  classical
  refine ⟨cantor_subset_baire, mem_topologyFromBasis.mpr ⟨sep_subset, ?_⟩⟩
  intro f hf
  have hfB := (mem_diff.mp hf).1
  have hF := mem_baireSpace.mp hfB
  have hex : ∃ i, i ∈ˢ (omega : V) ∧ ¬ value f i ∈ˢ (vnat 2 : V) := by
    apply Classical.byContradiction
    intro hnone
    apply (mem_diff.mp hf).2
    refine mem_cantorSpace.mpr ⟨hF.1, hF.2.1, ?_⟩
    intro y hy
    obtain ⟨i, hp⟩ := mem_ran.mp hy
    have hi : i ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨y, hp⟩
    have hv : value f i ∈ˢ (vnat 2 : V) := Classical.byContradiction (fun h => hnone ⟨i, hi, h⟩)
    exact value_eq_of_pair hF.1 hp ▸ hv
  obtain ⟨i, hi, hbad⟩ := hex
  have hn := vsucc_mem_omega hi
  have hp := bairePrefix_function hfB hn
  refine ⟨baireCylinder (bairePrefix f (vsucc i)),
    mem_image.mpr ⟨_, bairePrefix_mem hfB hn, rfl⟩, bairePrefix_self_mem hfB, ?_⟩
  intro g hg
  have hg' := mem_baireCylinder.mp hg
  refine mem_diff.mpr ⟨hg'.1, ?_⟩
  intro hgC
  have hG := mem_cantorSpace.mp hgC
  have he := ((function_subset_iff hp.1 hG.1).mp hg'.2).2
    i (hp.2.1.symm ▸ self_mem_vsucc i)
  rw [bairePrefix_value hfB hn (self_mem_vsucc i)] at he
  exact hbad (he.symm ▸ function_value_mem hG hi)

/-- **Source:** Jech, Chapter 4, binary tree nodes for Cantor-space copies,
pp.40,45. **Statement:** Appending a binary value to a finite binary
sequence gives another finite binary sequence.
**Proof:** The new input is its previous length; the range contains only
old binary values and the new bit.
**Formalization:** Uses the actual set-coded append construction and proves the new domain. -/
theorem binarySequence_append {s a : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (ha : a ∈ˢ (vnat 2 : V)) : sequenceAppend s (dom s) a ∈ˢ finiteSequences (vnat 2 : V) := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  have hseq : IsSequence s (dom s) := ⟨hsn.2.1.symm ▸ ordinal_natural hn, hsn.1, rfl⟩
  refine mem_finiteSequences.mpr ⟨vsucc (dom s), hsn.2.1.symm ▸ vsucc_mem_omega hn,
    (hseq.append a).2.1, (hseq.append a).2.2, ?_⟩
  intro y hy
  obtain ⟨i, hp⟩ := mem_ran.mp hy
  rcases kpair_mem_sequenceAppend.mp hp with hp | ⟨_, rfl⟩
  · exact hsn.2.2 y (mem_ran.mpr ⟨i, hp⟩)
  · exact ha

/-- **Source:** Jech, Chapter 4, inherited topology of Cantor space,
pp.44–45. **Statement:** The binary-cylinder topology equals the
subspace topology inherited from Baire space.
**Proof:** Both membership laws are the same ambient-open trace characterization.
**Formalization:** Identifies the existing generic internal subspace construction. -/
theorem cantorTopology_eq_subspace :
    (cantorTopology : V) = subspaceTopology baireTopology cantorSpace :=
  ext (fun _ => cantor_open_iff_ambient.trans mem_subspaceTopology.symm)

/-- **Source:** Jech, Chapter 4, finite binary prefixes, pp.40,44–45.
**Statement:** A finite natural sequence contained in a finite binary
sequence is itself binary.
**Proof:** Every value in its range is a value of the containing binary graph.
**Formalization:** The finite natural domain is retained unchanged. -/
theorem binarySequence_of_subgraph {s t : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (ht : t ∈ˢ finiteSequences (vnat 2 : V))
    (hst : s ⊆ˢ t) : s ∈ˢ finiteSequences (vnat 2 : V) := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  obtain ⟨_, _, htm⟩ := mem_finiteSequences.mp ht
  exact mem_finiteSequences.mpr ⟨n, hn, hsn.1, hsn.2.1,
    fun y hy => htm.2.2 y (ran_mono hst y hy)⟩

/-- **Source:** Jech, Chapter 4, binary paths in Cantor-space constructions,
pp.40,44–45. **Statement:** A path whose nodes are all finite binary
sequences is a Cantor point.
**Proof:** Its prefix through any natural position supplies the binary value at that position.
**Formalization:** The resulting point is the same actual infinite graph supplied by the tree construction. -/
theorem binary_path_mem_cantor {T f : V} (hT : T ⊆ˢ finiteSequences (vnat 2 : V))
    (hf : f ∈ˢ treePaths T) : f ∈ˢ (cantorSpace : V) := by
  have hp := mem_treePaths.mp hf
  have hF := mem_baireSpace.mp hp.1
  refine mem_cantorSpace.mpr ⟨hF.1, hF.2.1, ?_⟩
  intro y hy
  obtain ⟨i, hip⟩ := mem_ran.mp hy
  have hiω : i ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨y, hip⟩
  have hpref := hT _ (hp.2 (vsucc i) (vsucc_mem_omega hiω))
  obtain ⟨n, _, hpn⟩ := mem_finiteSequences.mp hpref
  have hpF := bairePrefix_function hp.1 (vsucc_mem_omega hiω)
  have hid : i ∈ˢ dom (bairePrefix f (vsucc i)) := hpF.2.1.symm ▸ self_mem_vsucc i
  have hv := function_value_mem hpn (hpn.2.1 ▸ hid)
  rw [bairePrefix_value hp.1 (vsucc_mem_omega hiω) (self_mem_vsucc i), value_eq_of_pair hF.1 hip] at hv
  exact hv

/-- **Source:** Jech, Chapter 4, binary-cylinder refinement, pp.44–45.
**Statement:** Extending a binary prefix shrinks its cylinder.
**Proof:** Compose graph inclusions.
**Formalization:** The law is valid for arbitrary internal prefixes. -/
theorem cantorCylinder_antitone {s t : V} (hst : s ⊆ˢ t) :
    cantorCylinder t ⊆ˢ cantorCylinder s :=
  fun _ hf => mem_cantorCylinder.mpr ⟨(mem_cantorCylinder.mp hf).1,
    Subset.trans hst (mem_cantorCylinder.mp hf).2⟩

/-- **Source:** Jech, Chapter 4, empty binary cylinder, pp.44–45.
**Statement:** The empty prefix's cylinder is all of Cantor space.
**Proof:** Every infinite graph contains the empty graph.
**Formalization:** This is the root cylinder used in the compactness argument. -/
theorem cantorCylinder_empty : cantorCylinder (empty : V) = cantorSpace :=
  ext (fun _ => ⟨fun h => (mem_cantorCylinder.mp h).1,
    fun h => mem_cantorCylinder.mpr ⟨h, empty_subset _⟩⟩)

/-- **Source:** Jech, Chapter 4, binary splitting in Cantor-space constructions,
pp.40,44–45. **Statement:** Appending a new coordinate properly extends
a finite binary sequence.
**Proof:** The appended graph has the old length as a new domain member,
which cannot belong to its own natural ordinal.
**Formalization:** Properness follows from ordinal well-ordering, without global Regularity. -/
theorem binarySequence_append_ne {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) (a : V) :
    s ≠ sequenceAppend s (dom s) a := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  intro he
  have hp : kpair (dom s) a ∈ˢ sequenceAppend s (dom s) a :=
    kpair_mem_sequenceAppend.mpr (Or.inr ⟨rfl, rfl⟩)
  rw [← he] at hp
  have hd : dom s ∈ˢ dom s := mem_dom.mpr ⟨a, hp⟩
  rw [hsn.2.1] at hd
  exact (ordinal_natural hn).not_mem_self hd

/-- **Source:** Jech, Chapter 4, binary-cylinder splitting, pp.40,44–45.
**Statement:** A finite binary cylinder is the union of its two immediate
successor cylinders, obtained by appending zero or one.
**Proof:** Every extending binary point has exactly one of the two values
at the next coordinate; either child still extends the parent graph.
**Formalization:** This exact internal union identity drives the finite-subcover proof. -/
theorem cantorCylinder_children {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    cantorCylinder s = binUnion (cantorCylinder (sequenceAppend s (dom s) empty))
      (cantorCylinder (sequenceAppend s (dom s) (vsucc empty))) := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  apply ext
  intro f
  constructor
  · intro hf
    have hp := mem_cantorCylinder.mp hf
    have hF := mem_cantorSpace.mp hp.1
    have hdom : dom s ∈ˢ (omega : V) := hsn.2.1.symm ▸ hn
    have hvalue : value f (dom s) ∈ˢ (vnat 2 : V) := function_value_mem hF hdom
    have hext : sequenceAppend s (dom s) (value f (dom s)) ⊆ˢ f := by
      intro p hps
      rcases mem_binUnion.mp hps with hps | hps
      · exact hp.2 p hps
      · rw [mem_sing.mp hps]
        exact pair_value_mem hF.1 (hF.2.1.symm ▸ hdom)
    rcases mem_two_iff.mp hvalue with hv | hv
    · exact mem_binUnion.mpr (Or.inl (mem_cantorCylinder.mpr ⟨hp.1, hv ▸ hext⟩))
    · exact mem_binUnion.mpr (Or.inr (mem_cantorCylinder.mpr ⟨hp.1, hv ▸ hext⟩))
  · intro hf
    have hzero : s ⊆ˢ sequenceAppend s (dom s) empty := fun _ hp => mem_binUnion.mpr (Or.inl hp)
    have hone : s ⊆ˢ sequenceAppend s (dom s) (vsucc empty) := fun _ hp => mem_binUnion.mpr (Or.inl hp)
    exact (mem_binUnion.mp hf).elim (cantorCylinder_antitone hzero f) (cantorCylinder_antitone hone f)

/-!
## Compactness of Cantor space

Every open cover of Cantor space has a finite subcover. This is
**compactness**, and here it is proved directly from binary branching.
The cover is an actual internal family of open sets, and the finite
subcover is a finite internal subfamily of it.

<details class="proof" markdown="1">
<summary>Proof by a branch through uncovered cylinders</summary>

Suppose no finite subfamily covers the whole space. Mark a finite
binary prefix as bad when its cylinder has no finite subcover from the
given cover. The empty prefix is bad. If both children of a bad node
had finite subcovers, their union would cover the parent's cylinder,
contradicting badness. Thus every bad node has a bad child.

Bad nodes are closed under taking prefixes, because the cylinder of
a shorter prefix is larger. They form a sequential tree without
maximal nodes. The earlier least-successor construction therefore
gives an infinite path through the bad tree. All its prefixes are
binary, so the path is a Cantor point.

Some member of the proposed open cover contains this point. A prefix
cylinder lies inside that open set. This cylinder has a one-member
subcover, although its prefix belongs to the bad tree—a contradiction.
The branch was built by least natural successors, so the proof does
not appeal to a general countable-choice or compactness axiom.

</details>
-/

/-- **Source:** Jech, Chapter 4, compact Cantor space used in closed Cantor
copies and the Polish-space examples, pp.44–45.
**Statement:** Every internal open cover of Cantor space has a finite internal subcover.
**Proof:** Otherwise cylinders without finite subcovers form a pruned binary
tree; its canonical branch lies in a covered prefix cylinder, a contradiction.
**Formalization:** Uses the generic compact-set predicate and explicit least-successor tree recursion. -/
theorem cantor_compact : IsCompactSet (cantorTopology : V) cantorSpace cantorSpace := by
  classical
  refine ⟨Subset.refl _, ?_⟩
  intro C hC hcover
  apply Classical.byContradiction
  intro hnone
  let Covered : V → Prop := fun s => ∃ D, FiniteSet D ∧ D ⊆ˢ C ∧ cantorCylinder s ⊆ˢ sUnion D
  let T := sep (finiteSequences (vnat 2 : V)) (fun s => ¬ Covered s)
  have hTbinary : T ⊆ˢ finiteSequences (vnat 2 : V) := sep_subset
  have hroot : (empty : V) ∈ˢ T := by
    apply mem_sep.mpr
    refine ⟨empty_mem_finiteSequences_two, ?_⟩
    intro hcov
    apply hnone
    simpa only [Covered, cantorCylinder_empty] using hcov
  have hT : IsSequentialTree T := by
    refine ⟨Subset.trans hTbinary binarySequences_subset_natural, ?_⟩
    intro s t hs ht hst
    have ht' := mem_sep.mp ht
    refine mem_sep.mpr ⟨binarySequence_of_subgraph hs ht'.1 hst, ?_⟩
    rintro ⟨D, hD, hDC, hcov⟩
    exact ht'.2 ⟨D, hD, hDC, Subset.trans (cantorCylinder_antitone hst) hcov⟩
  have hno : HasNoMaximalNodes T := by
    intro s hs
    have hs' := mem_sep.mp hs
    let s₀ := sequenceAppend s (dom s) empty
    let s₁ := sequenceAppend s (dom s) (vsucc empty)
    have hs₀ : s₀ ∈ˢ finiteSequences (vnat 2 : V) :=
      binarySequence_append hs'.1 (mem_two_iff.mpr (Or.inl rfl))
    have hs₁ : s₁ ∈ˢ finiteSequences (vnat 2 : V) :=
      binarySequence_append hs'.1 (mem_two_iff.mpr (Or.inr rfl))
    have hchild : ¬ Covered s₀ ∨ ¬ Covered s₁ := by
      by_cases hzero : Covered s₀
      · right
        intro hone
        obtain ⟨D₀, hD₀, hD₀C, hcov₀⟩ := hzero
        obtain ⟨D₁, hD₁, hD₁C, hcov₁⟩ := hone
        apply hs'.2
        refine ⟨binUnion D₀ D₁, finiteSet_binUnion hD₀ hD₁,
          fun U hU => (mem_binUnion.mp hU).elim (hD₀C U) (hD₁C U), ?_⟩
        intro f hf
        rw [cantorCylinder_children hs'.1] at hf
        rcases mem_binUnion.mp hf with hf | hf
        · obtain ⟨U, hU, hfU⟩ := mem_sUnion.mp (hcov₀ f hf)
          exact mem_sUnion.mpr ⟨U, mem_binUnion.mpr (Or.inl hU), hfU⟩
        · obtain ⟨U, hU, hfU⟩ := mem_sUnion.mp (hcov₁ f hf)
          exact mem_sUnion.mpr ⟨U, mem_binUnion.mpr (Or.inr hU), hfU⟩
      · exact Or.inl hzero
    rcases hchild with hzero | hone
    · exact ⟨s₀, mem_sep.mpr ⟨hs₀, hzero⟩,
        fun _ hp => mem_binUnion.mpr (Or.inl hp), binarySequence_append_ne hs'.1 empty⟩
    · exact ⟨s₁, mem_sep.mpr ⟨hs₁, hone⟩,
        fun _ hp => mem_binUnion.mpr (Or.inl hp), binarySequence_append_ne hs'.1 (vsucc empty)⟩
  have hpath := (treeBranch_spec hT hno hroot).1
  have hfC := binary_path_mem_cantor hTbinary hpath
  obtain ⟨O, hOC, hfO⟩ := mem_sUnion.mp (hcover _ hfC)
  obtain ⟨n, hn, hprefix⟩ := cantor_open_prefix (hC O hOC) hfO
  have hbad := (mem_sep.mp ((mem_treePaths.mp hpath).2 n hn)).2
  apply hbad
  refine ⟨sing O, finiteSet_singleton O, ?_, ?_⟩
  · intro U hU
    exact (mem_sing.mp hU).symm ▸ hOC
  · intro f hf
    exact mem_sUnion.mpr ⟨O, mem_sing.mpr rfl, hprefix f hf⟩

end Jech.Chapter04
