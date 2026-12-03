import Jech.Chapter08.Stationary
import Jech.Chapter07.FilterCompleteness
import Jech.Chapter07.GeneratedFilters

/-!
# The club filter and normality

## From clubs to a filter

The **club filter** consists of the subsets of $\kappa$ that
contain a club. Its members need not themselves be closed. They
are large because they retain at least one closed unbounded set.
The two-club intersection theorem proves finite filter closure,
and no club is empty in a regular uncountable cardinal.

The dual notion of smallness is exactly nonstationarity. A set is
small when a club avoids it, equivalently when its complement
contains a club. Thus the **nonstationary ideal** is the actual
complement-dual of the club filter, using Chapter 7's proper
filter and ideal conventions.

<details class="proof" markdown="1">
<summary>Filter axioms and completeness</summary>

The whole carrier is club. Two supersets of clubs contain the
intersection of their witnessing clubs, and enlarging such a
superset preserves its witness. Empty membership would force an
unbounded club to be empty, contradicting the nonzero carrier.

For a family of fewer than $\kappa$ filter members, choose one
club inside each member. Their image family still has size less
than $\kappa$, so Theorem 8.3 makes its intersection club.
That club is contained in the original family intersection.
The simultaneous witness selection uses the explicit Choice
premise. Complement duality then gives the matching completeness
of the nonstationary ideal.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, club filter following Lemma 8.2, p.91.
**Definition:** The club filter consists of carrier subsets containing a club.
**Rationale:** Passing to supersets turns the club intersection property into a filter.
**Formalization:** Separation inside the internal power set constructs the actual filter carrier. -/
noncomputable def clubFilter (k : V) : V :=
  sep (power k) (fun X => ∃ C, IsClub k C ∧ C ⊆ˢ X)

/-- **Source:** Jech, Chapter 8, club filter membership, p.91.
**Statement:** Club-filter membership is precisely the carrier bound and an included club witness.
**Proof:** Expand Separation and power-set membership.
**Formalization:** Returns the actual witnessing club. -/
theorem mem_clubFilter {k X : V} :
    X ∈ˢ clubFilter k ↔ X ⊆ˢ k ∧ ∃ C, IsClub k C ∧ C ⊆ˢ X := by
  rw [clubFilter, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 8, nonstationary ideal after Corollary 8.5, p.93.
**Definition:** The nonstationary ideal is the family of carrier subsets which fail stationarity.
**Rationale:** Its members are exactly the sets avoided by some club.
**Formalization:** This explicit predicate carrier will be proved equal to the complement-dual filter. -/
noncomputable def nonstationaryIdeal (k : V) : V :=
  sep (power k) (fun S => ¬ IsStationary k S)

/-- **Source:** Jech, Chapter 8, nonstationary ideal membership, p.93.
**Statement:** Membership is the carrier subset condition and nonstationarity.
**Proof:** Expand Separation and power-set membership.
**Formalization:** Separates failure of stationarity from failure to be a carrier subset. -/
theorem mem_nonstationaryIdeal {k S : V} :
    S ∈ˢ nonstationaryIdeal k ↔ S ⊆ˢ k ∧ ¬ IsStationary k S := by
  rw [nonstationaryIdeal, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 8, properness of the club filter, p.91.
**Statement:** The club carrier's upward closure is a proper filter on a regular uncountable cardinal.
**Proof:** Use the whole club, binary club intersection, and unboundedness to verify the proper filter fields.
**Formalization:** Reuses Chapter 7's structure without adding a second filter convention. -/
theorem clubFilter_isFilter {k : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsFilterOn (clubFilter k) k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact mem_clubFilter.mpr ⟨Subset.refl k, k, isClub_whole hlim, Subset.refl k⟩
  · intro h
    obtain ⟨_, C, hC, hCe⟩ := mem_clubFilter.mp h
    have hzero := hk.2.1 empty empty_mem_omega
    obtain ⟨x, hxC, _⟩ := (cofinalSubset_iff_above hk.1.ordinal hC.subset).mp hC.unbounded empty hzero
    exact not_mem_empty x (hCe x hxC)
  · intro A B hA hB
    obtain ⟨hAk, C, hC, hCA⟩ := mem_clubFilter.mp hA
    obtain ⟨_, D, hD, hDB⟩ := mem_clubFilter.mp hB
    refine mem_clubFilter.mpr ⟨Subset.trans (inter_subset_left A B) hAk,
      inter C D, hC.inter hD hk hu, ?_⟩
    intro x hx
    exact mem_inter.mpr ⟨hCA x (mem_inter.mp hx).1, hDB x (mem_inter.mp hx).2⟩
  · intro A B hA hBk hAB
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp hA
    exact mem_clubFilter.mpr ⟨hBk, C, hC, Subset.trans hCA hAB⟩

/-- **Source:** Jech, Chapter 8, duality of the nonstationary ideal, p.93.
**Statement:** The explicit nonstationary family equals the complement-dual of the club filter.
**Proof:** An avoiding club is contained in the complement, and a club in the complement avoids the original set.
**Formalization:** Proves equality of the actual internal family carriers. -/
theorem nonstationaryIdeal_eq_dual (k : V) :
    nonstationaryIdeal k = dualFamily k (clubFilter k) := by
  apply ext
  intro S
  rw [mem_nonstationaryIdeal, mem_dualFamily]
  constructor
  · rintro ⟨hSk, hn⟩
    obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub hSk).mp hn
    refine ⟨hSk, mem_clubFilter.mpr ⟨sep_subset, C, hC, ?_⟩⟩
    intro x hxC
    exact mem_diff.mpr ⟨hC.subset x hxC, fun hxS => hav x hxS hxC⟩
  · rintro ⟨hSk, hcomp⟩
    obtain ⟨_, C, hC, hCcomp⟩ := mem_clubFilter.mp hcomp
    refine ⟨hSk, (nonstationary_iff_avoidingClub hSk).mpr ⟨C, hC, ?_⟩⟩
    intro x hxS hxC
    exact (mem_diff.mp (hCcomp x hxC)).2 hxS

/-- **Source:** Jech, Chapter 8, nonstationary ideal, p.93.
**Statement:** The nonstationary family is a proper ideal.
**Proof:** Transport the club filter's properness and finite closure through the exact duality equality.
**Formalization:** Uses the proved Chapter 7 duality theorem. -/
theorem nonstationaryIdeal_isIdeal {k : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) : IsIdealOn (nonstationaryIdeal k) k := by
  rw [nonstationaryIdeal_eq_dual]
  exact (clubFilter_isFilter hk hu).dual

/-- **Source:** Jech, Chapter 8, k-completeness following Theorem 8.3, p.92.
**Statement:** The club filter is k-complete under explicit Choice.
**Proof:** Select witnessing clubs from the power set, bound their image cardinality, and apply the small-family club intersection theorem.
**Formalization:** Handles arbitrary internal families and the empty-family boundary, using the Chapter 7 cardinal-family completeness convention.
**Axiom note:** The only new simultaneous selection is the displayed AxiomOfChoice argument. -/
theorem clubFilter_kappaComplete (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsKappaCompleteFilterOn (clubFilter k) k k := by
  refine ⟨clubFilter_isFilter hk hu, ?_⟩
  intro H hH hsmall
  obtain ⟨F, _, hF⟩ := hAC.select H (power k) (fun X C => IsClub k C ∧ C ⊆ˢ X) (by
    intro X hX
    obtain ⟨_, C, hC, hCX⟩ := mem_clubFilter.mp (hH X hX)
    exact ⟨C, mem_power.mpr hC.subset, hC, hCX⟩)
  let K := image (value F) H
  have hKH : CardinalLE K H := (cardinality_le_iff hAC).mp (cardinality_image_le hAC H (value F))
  have hKsmall : CardinalLT K k := cardinalLT_iff.mpr
    ⟨hKH.trans hsmall.1, fun h => (cardinalLT_iff.mp hsmall).2 (h.trans hKH)⟩
  have hclubs : ∀ C, C ∈ˢ K → IsClub k C := by
    intro C hC
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hC
    exact (hF X hX).1
  refine mem_clubFilter.mpr ⟨familyInter_subset k H,
    familyInter k K, isClub_familyInter hk hu hKsmall hclubs, ?_⟩
  intro x hx
  refine mem_familyInter.mpr ⟨(mem_familyInter.mp hx).1, ?_⟩
  intro X hX
  exact (hF X hX).2 x ((mem_familyInter.mp hx).2 _ (mem_image.mpr ⟨X, hX, rfl⟩))

/-- **Source:** Jech, Chapter 8, k-completeness of the nonstationary ideal, p.93.
**Statement:** The nonstationary ideal is k-complete under explicit Choice.
**Proof:** Dualize the proved k-complete club filter.
**Formalization:** The result concerns unions of arbitrary internal families of cardinality below k. -/
theorem nonstationaryIdeal_kappaComplete (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsKappaCompleteIdealOn (nonstationaryIdeal k) k k := by
  rw [nonstationaryIdeal_eq_dual]
  exact (clubFilter_kappaComplete hAC hk hu).dual

/-!
## Equation (8.7): normality

A filter on an ordinal carrier is **normal** when it is closed
under diagonal intersections of carrier-length sequences of its
members. An ideal is normal when its dual filter is normal.
Normality is a separate condition from cardinal completeness.

**Corollary 8.5.** The club filter is closed under diagonal
intersections. Choose an included club at each coordinate and
apply Lemma 8.4; its diagonal is contained in the original
diagonal. This proves normality of the club filter and, by
duality, normality of the nonstationary ideal.

<details class="proof" markdown="1">
<summary>Normality of the club filter</summary>

Given an actual sequence of filter members, Choice supplies an
actual sequence of included clubs. At a point of the clubs'
diagonal, every required earlier coordinate test also succeeds
in the containing filter member. Thus the diagonal of filter
members contains a club and belongs to the filter.

</details>
-/

/-- **Source:** Jech, Chapter 8, equation (8.7), p.96.
**Definition:** A normal filter is a proper filter closed under diagonal intersections of its carrier-indexed internal sequences.
**Rationale:** Expresses the additional moving-intersection closure separately from ordinary completeness.
**Formalization:** The sequence is an actual function graph with values in the filter carrier. -/
structure IsNormalFilterOn (F k : V) : Prop extends IsFilterOn F k where
  diagonal_mem : ∀ {s : V}, IsFunctionFrom s k F → diagonalInter k s ∈ˢ F

/-- **Source:** Jech, Chapter 8, normal ideal definition, p.96.
**Definition:** A normal ideal is a proper ideal whose complement-dual filter is normal.
**Rationale:** Keeps the source's definition by duality.
**Formalization:** The dual is the existing internal complement-family construction. -/
structure IsNormalIdealOn (I k : V) : Prop extends IsIdealOn I k where
  normal_dual : IsNormalFilterOn (dualFamily k I) k

/-- **Source:** Jech, Chapter 8, dual normality, p.96.
**Statement:** The dual ideal of a normal filter is normal.
**Proof:** Double complementation recovers the original normal filter.
**Formalization:** Uses exact equality of internal families, not an abstract identification. -/
theorem IsNormalFilterOn.dual {F k : V} (hF : IsNormalFilterOn F k) :
    IsNormalIdealOn (dualFamily k F) k := by
  refine ⟨hF.toIsFilterOn.dual, ?_⟩
  rw [dualFamily_involutive hF.subset_power]
  exact hF

/-- **Source:** Jech, Chapter 8, Corollary 8.5 and equation (8.7), pp.93,96.
**Statement:** The club filter on a regular uncountable cardinal is normal under explicit Choice.
**Proof:** Select an included club at each coordinate; their club diagonal is included in the requested diagonal.
**Formalization:** Both sequences are actual internal graphs and the candidate club carrier is the power set.
**Axiom note:** The stated Choice argument supplies the simultaneous club witnesses. -/
theorem clubFilter_normal (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsNormalFilterOn (clubFilter k) k := by
  refine ⟨clubFilter_isFilter hk hu, ?_⟩
  intro s hs
  obtain ⟨F, _, hF⟩ := hAC.select k (power k)
    (fun i C => IsClub k C ∧ C ⊆ˢ value s i) (by
      intro i hi
      obtain ⟨_, C, hC, hCi⟩ := mem_clubFilter.mp (function_value_mem hs hi)
      exact ⟨C, mem_power.mpr hC.subset, hC, hCi⟩)
  exact mem_clubFilter.mpr ⟨sep_subset, diagonalInter k F,
    isClub_diagonalInter hk hu (fun i hi => (hF i hi).1),
    diagonalInter_mono hk.1.ordinal (fun i hi => (hF i hi).2)⟩

/-- **Source:** Jech, Chapter 8, normality of the nonstationary ideal, pp.93,96.
**Statement:** The nonstationary ideal is normal under explicit Choice.
**Proof:** It is the exact dual of the normal club filter.
**Formalization:** Retains the proper ideal fields inherited from the Chapter 7 duality proof. -/
theorem nonstationaryIdeal_normal (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsNormalIdealOn (nonstationaryIdeal k) k := by
  rw [nonstationaryIdeal_eq_dual]
  exact (clubFilter_normal hAC hk hu).dual

/-- **Source:** Jech, Chapter 8, diagonal union duality, p.93.
**Statement:** Pointwise equal coordinate values give equal diagonal unions.
**Proof:** Rewrite the witnessing earlier coordinate in both membership tests.
**Formalization:** Equality is required only on the actual ordinal domain. -/
theorem diagonalUnion_congr {k F G : V} (hk : IsOrdinal k)
    (he : ∀ i, i ∈ˢ k → value F i = value G i) : diagonalUnion k F = diagonalUnion k G := by
  apply ext
  intro x
  rw [mem_diagonalUnion, mem_diagonalUnion]
  constructor
  · rintro ⟨hx, i, hi, hh⟩
    exact ⟨hx, i, hi, he i (hk.transitive _ _ hx hi) ▸ hh⟩
  · rintro ⟨hx, i, hi, hh⟩
    exact ⟨hx, i, hi, (he i (hk.transitive _ _ hx hi)).symm ▸ hh⟩

/-- **Source:** Jech, Chapter 8, diagonal-union closure of normal ideals, pp.93,96.
**Statement:** A normal ideal is closed under diagonal unions of its internal ordinal-indexed sequences.
**Proof:** Complement the sequence, use the dual filter's normality, and apply the diagonal De Morgan law and double complementation.
**Formalization:** Every complement sequence is an actual graph; no selection principle is needed for duality. -/
theorem IsNormalIdealOn.diagonal_union_mem {I k s : V} (hI : IsNormalIdealOn I k)
    (hk : IsOrdinal k) (hs : IsFunctionFrom s k I) : diagonalUnion k s ∈ˢ I := by
  let t := graph k (fun i => diff k (value s i))
  have ht : IsFunctionFrom t k (dualFamily k I) := by
    apply graph_isFunctionFrom
    intro i hi
    have hsi := function_value_mem hs hi
    refine mem_dualFamily.mpr ⟨sep_subset, ?_⟩
    rw [relativeComplement_involution (hI.mem_subset hsi)]
    exact hsi
  have hd := (mem_dualFamily.mp (hI.normal_dual.diagonal_mem ht)).2
  rw [complement_diagonalInter hk] at hd
  have he : diagonalUnion k (graph k (fun i => diff k (value t i))) = diagonalUnion k s := by
    apply diagonalUnion_congr hk
    intro i hi
    rw [value_graph_on k _ hi, show value t i = diff k (value s i) from value_graph_on k _ hi,
      relativeComplement_involution (hI.mem_subset (function_value_mem hs hi))]
  exact he ▸ hd

/-- **Source:** Jech, Chapter 8, diagonal closure of the nonstationary ideal, p.93.
**Statement:** The diagonal union of a cardinal-length sequence of nonstationary sets is nonstationary.
**Proof:** Apply the proved normality of the ideal and its explicit diagonal-union closure.
**Formalization:** The conclusion is membership in the actual nonstationary carrier. -/
theorem nonstationaryIdeal_diagonal_union (hAC : AxiomOfChoice V) {k s : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hs : IsFunctionFrom s k (nonstationaryIdeal k)) :
    diagonalUnion k s ∈ˢ nonstationaryIdeal k :=
  (nonstationaryIdeal_normal hAC hk hu).diagonal_union_mem hk.1.ordinal hs

/-!
## Lemma 8.11: the smallest normal filter containing final segments

**Statement.** A normal filter on regular uncountable
$\kappa$ that contains every strict final segment contains
every club, and therefore contains the club filter.

The final-segment hypothesis matters. Normality on its own does
not require every bounded set to be small. Under this hypothesis
the diagonal operation recovers closure properties, and every
club becomes large for the filter.

<details class="proof" markdown="1">
<summary>Proof, including the zero boundary</summary>

First diagonalize the final segments starting above $i+1$.
The result is the set of limit ordinals below $\kappa$, with
zero included under our limit convention.

Now fix a club $C$. For each $i<\kappa$, let $c_i$ be its
least point strictly above $i$ and diagonalize the final segments
starting above $c_i$. At a positive point $\beta$ of this
diagonal, each $i<\beta$ has a point $c_i\in C$ satisfying
$i<c_i<\beta$. This makes $\beta$ a positive limit point
of $C$, so closedness gives $\beta\in C$. The diagonal,
intersected with the final segment above zero, is a filter member
contained in $C$; upward closure finishes the proof.

The book expresses the same approximation using the increasing
enumeration of $C$. The canonical next-point construction avoids
an extra enumeration dependency. We also state explicitly the
removal of zero: every diagonal includes zero, whereas an
arbitrary club need not. The available final-segment hypothesis
supplies precisely this correction.

</details>
-/

/-- **Source:** Jech, Chapter 8, first step in Lemma 8.11, p.96.
**Statement:** The diagonal of final segments above successor indices is exactly the set of limit ordinals below the ambient ordinal.
**Proof:** The diagonal condition says that every predecessor's successor is still a predecessor, which characterizes limit ordinals.
**Formalization:** Both sides include zero; this boundary is retained explicitly. -/
theorem diagonal_successorTails_eq_limitOrdinals {k : V} (hk : IsOrdinal k) :
    diagonalInter k (graph k (fun i => finalSegment k (vsucc i))) = limitOrdinals k := by
  apply ext
  intro a
  rw [mem_diagonalInter, limitOrdinals, mem_sep]
  constructor
  · rintro ⟨ha, hh⟩
    refine ⟨ha, (hk.mem ha).limit_iff_succ_closed.mpr ?_⟩
    intro i hi
    have h := hh i hi
    rw [value_graph_on k _ (hk.transitive _ _ ha hi)] at h
    exact (mem_finalSegment.mp h).2
  · rintro ⟨ha, hl⟩
    refine ⟨ha, ?_⟩
    intro i hi
    rw [value_graph_on k _ (hk.transitive _ _ ha hi)]
    exact mem_finalSegment.mpr ⟨ha, hl.succ_mem hi⟩

/-- **Source:** Jech, Chapter 8, first step in Lemma 8.11, p.96.
**Statement:** A normal filter containing all final segments contains the set of limit ordinals below its limit carrier.
**Proof:** Use the final-segment sequence through successors and its exact diagonal identity.
**Formalization:** This preliminary step requires only a limit ordinal carrier. -/
theorem IsNormalFilterOn.limitOrdinals_mem {F k : V} (hF : IsNormalFilterOn F k)
    (hk : IsLimitOrdinal k) (htail : ∀ a, a ∈ˢ k → finalSegment k a ∈ˢ F) :
    limitOrdinals k ∈ˢ F := by
  have h := hF.diagonal_mem (graph_isFunctionFrom
    (fun i hi => htail (vsucc i) (hk.succ_mem hi)))
  rwa [diagonal_successorTails_eq_limitOrdinals hk.1] at h

/-- **Source:** Jech, Chapter 8, Lemma 8.11, p.96.
**Statement:** A normal filter containing all strict final segments contains every club in its positive limit ordinal carrier.
**Proof:** Diagonalize the final segments above canonical next-club points and remove zero; each remaining point is a limit point of the club.
**Formalization:** Proves the stronger limit-carrier form, and explicitly corrects the zero boundary in the source's displayed containment. -/
theorem IsNormalFilterOn.contains_club {F k C : V} (hF : IsNormalFilterOn F k)
    (hk : IsLimitOrdinal k) (hkn : k ≠ empty)
    (htail : ∀ a, a ∈ˢ k → finalSegment k a ∈ˢ F) (hC : IsClub k C) : C ∈ˢ F := by
  let s := graph k (fun i => finalSegment k (nextIn k C i))
  have hnxt : ∀ i, i ∈ˢ k → nextIn k C i ∈ˢ k ∧ nextIn k C i ∈ˢ C ∧ i ∈ˢ nextIn k C i :=
    fun i hi => nextIn_spec hk.1 hC.unbounded hi
  have hs : IsFunctionFrom s k F := graph_isFunctionFrom
    (fun i hi => htail _ (hnxt i hi).1)
  have hd := hF.diagonal_mem hs
  have ht := htail empty (hk.1.zero_mem_iff.mpr hkn)
  apply hF.upwards (hF.inter_mem hd ht) hC.subset
  intro a ha
  have haD := (mem_inter.mp ha).1
  have haT := mem_finalSegment.mp (mem_inter.mp ha).2
  have hao := hk.1.mem haT.1
  have hpos := ne_empty_of_mem haT.2
  have hbetween : ∀ i, i ∈ˢ a → ∃ y, y ∈ˢ C ∧ y ∈ˢ a ∧ i ∈ˢ y := by
    intro i hi
    have hik := hk.1.transitive _ _ haT.1 hi
    have h := (mem_diagonalInter.mp haD).2 i hi
    rw [show value s i = finalSegment k (nextIn k C i) from value_graph_on k _ hik] at h
    exact ⟨nextIn k C i, (hnxt i hik).2.1, (mem_finalSegment.mp h).2, (hnxt i hik).2.2⟩
  have hlim : IsLimitOrdinal a := hao.limit_iff_succ_closed.mpr (by
    intro i hi
    obtain ⟨y, _, hya, hiy⟩ := hbetween i hi
    have hiO := hao.mem hi
    have hyO := hao.mem hya
    have hsub : vsucc i ⊆ˢ y := hyO.succ_subset_iff.mpr hiy
    rcases (hiO.succ.subset_iff hyO).mp hsub with he | h
    · exact he.symm ▸ hya
    · exact hao.transitive _ _ hya h)
  exact hC.mem_of_limitPoint a haT.1 ((isLimitPoint_iff_above hlim hpos).mpr hbetween)

/-- **Source:** Jech, Chapter 8, least normal filter characterization after equation (8.7), p.96.
**Statement:** The club filter is contained in every normal filter containing final segments on a positive limit ordinal.
**Proof:** Every club witness belongs to that filter, and upward closure puts in its containing carrier subset.
**Formalization:** This is literal inclusion of the two internal filter families. -/
theorem clubFilter_least_normal {F k : V} (hF : IsNormalFilterOn F k)
    (hk : IsLimitOrdinal k) (hkn : k ≠ empty)
    (htail : ∀ a, a ∈ˢ k → finalSegment k a ∈ˢ F) : clubFilter k ⊆ˢ F := by
  intro X hX
  obtain ⟨hXk, C, hC, hCX⟩ := mem_clubFilter.mp hX
  exact hF.upwards (hF.contains_club hk hkn htail hC) hXk hCX

/-- **Source:** Jech, Chapter 8, bounded complements in the club filter, p.96.
**Statement:** The complement of every bounded carrier subset belongs to the club filter.
**Proof:** The final segment above its supremum is club and disjoint from that subset.
**Formalization:** Boundedness is the existing subset-and-strict-supremum predicate. -/
theorem bounded_complement_mem_clubFilter {k B : V} (hk : IsLimitOrdinal k)
    (hB : IsBoundedSubset B k) : diff k B ∈ˢ clubFilter k := by
  have hsup := hk.1.mem hB.2
  refine mem_clubFilter.mpr ⟨sep_subset, finalSegment k (sUnion B),
    isClub_finalSegment hk hB.2, ?_⟩
  intro x hx
  have h := mem_finalSegment.mp hx
  refine mem_diff.mpr ⟨h.1, ?_⟩
  intro hxB
  exact hsup.not_mem_self (mem_sUnion.mpr ⟨x, hxB, h.2⟩)

/-!
## The generating family

The family of clubs itself has the finite intersection property,
and the filter generated from it by Chapter 7's finite-witness
construction is exactly the club filter defined above. This
identifies the source's two descriptions as equal internal sets.
-/

/-- **Source:** Jech, Chapter 8, finite intersection property after Lemma 8.2, p.91.
**Definition:** The club family is the internal collection of all clubs in the ambient carrier.
**Rationale:** Supplies the actual generators for the club filter.
**Formalization:** Separation is bounded by the carrier power set. -/
noncomputable def clubFamily (k : V) : V := sep (power k) (IsClub k)

/-- **Source:** Jech, Chapter 8, club generating family, p.91.
**Statement:** Membership in the generating family is exactly being a club.
**Proof:** The club subset condition supplies power-set membership in one direction; Separation gives the other.
**Formalization:** No ambient regularity is needed for this membership identity. -/
theorem mem_clubFamily {k C : V} : C ∈ˢ clubFamily k ↔ IsClub k C := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · exact fun h => mem_sep.mpr ⟨mem_power.mpr h.subset, h⟩

/-- **Source:** Jech, Chapter 8, finite intersection property of clubs, p.91.
**Statement:** The internal club family has the finite intersection property in a regular uncountable cardinal.
**Proof:** Every club is a club-filter member; finite filter intersections are members and hence nonempty.
**Formalization:** Includes the empty finite family and reuses Chapter 7's exact finite-intersection predicate. -/
theorem clubFamily_finiteIntersectionProperty {k : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) : HasFiniteIntersectionProperty (clubFamily k) k := by
  have hfil := clubFilter_isFilter hk hu
  refine ⟨sep_subset, ?_⟩
  intro H hfin hH
  apply hfil.member_ne_empty
  apply hfil.finite_familyInter hfin
  intro C hC
  have hc := mem_clubFamily.mp (hH C hC)
  exact mem_clubFilter.mpr ⟨hc.subset, C, hc, Subset.refl C⟩

/-- **Source:** Jech, Chapter 8, generated-filter description of the club filter, p.91.
**Statement:** The club filter equals the proper filter generated by all clubs.
**Proof:** The generated filter contains every club and their supersets, while the club filter itself is a filter containing the generators and hence contains the generated filter.
**Formalization:** Proves exact equality of the two independently defined internal family carriers. -/
theorem clubFilter_eq_generatedFilter {k : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) : clubFilter k = generatedFilter k (clubFamily k) := by
  have hgen := generatedFilter_isFilter (clubFamily_finiteIntersectionProperty hk hu)
  have hcontains := generatedFilter_contains (sep_subset : clubFamily k ⊆ˢ power k)
  apply Subset.antisymm
  · intro X hX
    obtain ⟨hXk, C, hC, hCX⟩ := mem_clubFilter.mp hX
    exact hgen.upwards (hcontains C (mem_clubFamily.mpr hC)) hXk hCX
  · apply generatedFilter_least (clubFilter_isFilter hk hu)
    intro C hC
    have hc := mem_clubFamily.mp hC
    exact mem_clubFilter.mpr ⟨hc.subset, C, hc, Subset.refl C⟩

end Jech.Chapter08
