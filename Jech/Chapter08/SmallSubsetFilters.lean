import Jech.Chapter08.SmallSubsetNormality

/-!
# Fine normal filters and positive families

## The filter formulation on the small-subset space

A filter on $P_\kappa(A)$ is **fine** if, for every $a\in A$,
the small subsets containing $a$ form a filter member. It is
**normal** in the chapter's convention when it is fine,
$\kappa$-complete, and closed under the diagonal intersections
indexed by $A$.

A subfamily $S$ is **positive** for the filter when its
complement does not belong to the filter. Equivalently, $S$
meets every filter member. For the club filter, positivity is
exactly the stationarity already defined by meeting all clubs.

Normality has an equivalent selection formulation. For a fine
$\kappa$-complete filter, every function on a positive family
which chooses an element of each nonempty input set is
constant on a positive subfamily if and only if the filter is
closed under diagonal intersections. This formulation will
also be useful for fine ultrafilters in the later chapter on
large cardinals.

<details class="proof" markdown="1">
<summary>The selection and diagonal formulations agree</summary>

From diagonal closure, suppose every fibre is nonpositive.
The complement fibres are filter members. Their diagonal,
intersected with a singleton cone, must meet the positive
domain. At the resulting nonempty input $x$, the chosen value
belongs to $x$, so the diagonal tests the very complement
fibre which excludes $x$.

Conversely, suppose a diagonal of filter members fails to
belong to the filter. Its complement is positive. At each
point of that complement choose one element whose coordinate
test fails. This is an actual bounded selection into $A$.
The selection principle gives a positive constant subfamily.
The coordinate filter member for its common value avoids that
subfamily, contradicting positivity.

For the club filter, fineness follows from singleton cones.
To prove diagonal closure of arbitrary filter members, select
an included club at each coordinate and apply Lemma 8.23.
The resulting club diagonal is contained in the original
diagonal. Thus the club filter satisfies the full normal-filter
definition on the same internal carrier.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, fine normal filters preceding Exercise 8.16, p.104.
**Definition:** Fineness means that the cone requiring any one element of A belongs to the filter family.
**Rationale:** Every individual element is present on a large family of small subsets.
**Formalization:** Uses the existing singleton-cone carrier; proper filter axioms are supplied separately. -/
def IsFineSmallSubsetFilter (hAC : AxiomOfChoice V) (F k A : V) : Prop :=
  ∀ a, a ∈ˢ A → smallSubsetCone hAC k A (sing a) ∈ˢ F

/-- **Source:** Jech, Chapter 8, positive families preceding Exercise 8.16, p.104.
**Definition:** A positive family is a subfamily of P_kappa(A) whose relative complement does not belong to the filter.
**Rationale:** Positivity generalizes stationarity to arbitrary filters on the same carrier.
**Formalization:** The carrier bound and the complement test are both explicit internal-set conditions. -/
def IsSmallSubsetFilterPositive (hAC : AxiomOfChoice V) (F k A S : V) : Prop :=
  S ⊆ˢ smallCardinalSubsets hAC A k ∧ ¬ diff (smallCardinalSubsets hAC A k) S ∈ˢ F

/-- **Source:** Jech, Chapter 8, normal filters preceding Exercise 8.16, p.104.
**Definition:** A normal filter on the small-subset space is k-complete, fine, and closed under diagonals of A-indexed member families.
**Rationale:** This is the inclusion-space version of normality and the source's precise filter convention.
**Formalization:** Extends Chapter 7's existing proper completeness structure and uses actual function graphs for indexed families. -/
structure IsNormalSmallSubsetFilterOn (hAC : AxiomOfChoice V) (F k A : V) : Prop
    extends IsKappaCompleteFilterOn F (smallCardinalSubsets hAC A k) k where
  fine : IsFineSmallSubsetFilter hAC F k A
  diagonal_mem : ∀ {t : V}, IsFunctionFrom t A F → smallSubsetDiagonal hAC k A t ∈ˢ F

/-- **Source:** Jech, Chapter 8, positivity and club-meeting background, pp.101,104.
**Statement:** A positive family meets every member of its proper filter.
**Proof:** A filter member avoiding the family would be included in its complement, making that complement a filter member.
**Formalization:** Gives an actual point in the two internal families. -/
theorem IsSmallSubsetFilterPositive.meets {hAC : AxiomOfChoice V} {F k A S X : V}
    (hS : IsSmallSubsetFilterPositive hAC F k A S)
    (hF : IsFilterOn F (smallCardinalSubsets hAC A k)) (hX : X ∈ˢ F) :
    ∃ x, x ∈ˢ S ∧ x ∈ˢ X := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hS.2
  apply hF.upwards hX sep_subset
  intro x hx
  exact mem_diff.mpr ⟨hF.mem_subset hX x hx, fun hs => hn ⟨x, hs, hx⟩⟩

/-- **Source:** Jech, Chapter 8, nonemptiness of positive families, p.104.
**Statement:** Every positive family for a proper filter is inhabited.
**Proof:** It meets the whole carrier, which is a filter member.
**Formalization:** Distinguishes a nonempty family from the possible empty set among its points. -/
theorem IsSmallSubsetFilterPositive.inhabited {hAC : AxiomOfChoice V} {F k A S : V}
    (hS : IsSmallSubsetFilterPositive hAC F k A S)
    (hF : IsFilterOn F (smallCardinalSubsets hAC A k)) : ∃ x, x ∈ˢ S := by
  obtain ⟨x, hx, _⟩ := hS.meets hF hF.whole_mem
  exact ⟨x, hx⟩

/-- **Source:** Jech, Chapter 8, monotonicity of positivity, p.104.
**Statement:** A carrier subfamily containing a positive family is positive.
**Proof:** Its complement is included in the smaller family's complement; upward filter closure would contradict the original positivity.
**Formalization:** Keeps the larger family's carrier bound explicit. -/
theorem IsSmallSubsetFilterPositive.mono {hAC : AxiomOfChoice V} {F k A S T : V}
    (hS : IsSmallSubsetFilterPositive hAC F k A S)
    (hF : IsFilterOn F (smallCardinalSubsets hAC A k)) (hST : S ⊆ˢ T)
    (hT : T ⊆ˢ smallCardinalSubsets hAC A k) : IsSmallSubsetFilterPositive hAC F k A T := by
  refine ⟨hT, ?_⟩
  intro ht
  apply hS.2
  apply hF.upwards ht sep_subset
  intro x hx
  exact mem_diff.mpr ⟨(mem_diff.mp hx).1, fun hs => (mem_diff.mp hx).2 (hST x hs)⟩

/-- **Source:** Jech, Chapter 8, positivity for the club filter, pp.100–101,104.
**Statement:** Positivity for the club filter is exactly generalized stationarity.
**Proof:** A club contained in a complement avoids the family, and a stationary family cannot meet such a club.
**Formalization:** Proves equality of the two meanings without a new notion of stationary point. -/
theorem smallSubsetClubFilter_positive_iff_stationary (hAC : AxiomOfChoice V) {k A S : V} :
    IsSmallSubsetFilterPositive hAC (smallSubsetClubFilter hAC k A) k A S ↔
      IsStationaryOnSmallSubsets hAC k A S := by
  classical
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    intro C hC
    apply Classical.byContradiction
    intro hn
    apply hp.2
    refine (mem_smallSubsetClubFilter hAC).mpr ⟨sep_subset, C, hC, ?_⟩
    intro x hx
    exact mem_diff.mpr ⟨hC.subset x hx, fun hs => hn ⟨x, hs, hx⟩⟩
  · intro hs
    refine ⟨hs.subset, ?_⟩
    intro hcomp
    obtain ⟨_, C, hC, hCc⟩ := (mem_smallSubsetClubFilter hAC).mp hcomp
    obtain ⟨x, hxS, hxC⟩ := hs.meets C hC
    exact (mem_diff.mp (hCc x hxC)).2 hxS

/-- **Source:** Jech, Chapter 8, filter form of generalized pressing down, pp.101,104.
**Definition:** Positive pressing down requires an element-selecting function on a positive family to be constant on a positive subfamily.
**Rationale:** Gives the selection formulation of diagonal normality used by later fine measures.
**Formalization:** The source function has exact internal domain, and the common value is required to belong to A; the empty input is explicitly exempted. -/
def HasSmallSubsetPressingDown (hAC : AxiomOfChoice V) (F k A : V) : Prop :=
  ∀ S, IsSmallSubsetFilterPositive hAC F k A S → ∀ f, IsFunctionOn f S →
    (∀ x, x ∈ˢ S → x ≠ empty → value f x ∈ˢ x) →
      ∃ T, T ⊆ˢ S ∧ IsSmallSubsetFilterPositive hAC F k A T ∧
        ∃ a, a ∈ˢ A ∧ ∀ x, x ∈ˢ T → value f x = a

/-- **Source:** Jech, Chapter 8, fine-filter generalization of Theorem 8.24, pp.101,104.
**Statement:** Normality gives a positive exact fibre for every element-selecting function on a positive family.
**Proof:** If all fibres fail positivity, diagonalize their complement filter members and intersect with one singleton cone before meeting the positive domain.
**Formalization:** Only one element of A is needed for the nonempty-input boundary; no regularity or size hypothesis is hidden in the filter argument. -/
theorem IsNormalSmallSubsetFilterOn.positive_fibre {hAC : AxiomOfChoice V} {F k A S f : V}
    (hF : IsNormalSmallSubsetFilterOn hAC F k A) (hA : ∃ a, a ∈ˢ A)
    (hS : IsSmallSubsetFilterPositive hAC F k A S) (_hf : IsFunctionOn f S)
    (hchoice : ∀ x, x ∈ˢ S → x ≠ empty → value f x ∈ˢ x) :
    ∃ a, a ∈ˢ A ∧ IsSmallSubsetFilterPositive hAC F k A (stationaryFiber f S a) := by
  classical
  apply Classical.byContradiction
  intro hn
  let P := smallCardinalSubsets hAC A k
  have hcomp : ∀ a, a ∈ˢ A → diff P (stationaryFiber f S a) ∈ˢ F := by
    intro a ha
    apply Classical.byContradiction
    intro hnot
    exact hn ⟨a, ha, Subset.trans sep_subset hS.1, hnot⟩
  let t := graph A (fun a => diff P (stationaryFiber f S a))
  have ht : IsFunctionFrom t A F := graph_isFunctionFrom hcomp
  have hdiag := hF.diagonal_mem ht
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨x, hxS, hxDC⟩ := hS.meets hF.toIsFilterOn (hF.inter_mem hdiag (hF.fine a₀ ha₀))
  have hcone := (mem_smallSubsetCone hAC).mp (mem_inter.mp hxDC).2
  have hxne : x ≠ empty := ne_empty_of_mem (hcone.2 _ (mem_sing.mpr rfl))
  have hfx := hchoice x hxS hxne
  have hfxA := ((mem_smallCardinalSubsets hAC).mp (hS.1 x hxS)).1 _ hfx
  have hd := ((mem_smallSubsetDiagonal hAC).mp (mem_inter.mp hxDC).1).2 _ hfx
  rw [show value t (value f x) = diff P (stationaryFiber f S (value f x)) from
    value_graph_on A _ hfxA] at hd
  exact (mem_diff.mp hd).2 (mem_stationaryFiber.mpr ⟨hxS, rfl⟩)

/-- **Source:** Jech, Chapter 8, selection form of normality, pp.101,104.
**Statement:** Every normal small-subset filter over a nonempty base has the positive pressing-down property.
**Proof:** Use the positive exact fibre as the required constant subfamily.
**Formalization:** Includes the actual common value and all source-domain conditions. -/
theorem IsNormalSmallSubsetFilterOn.pressingDown {hAC : AxiomOfChoice V} {F k A : V}
    (hF : IsNormalSmallSubsetFilterOn hAC F k A) (hA : ∃ a, a ∈ˢ A) :
    HasSmallSubsetPressingDown hAC F k A := by
  intro S hS f hf hc
  obtain ⟨a, ha, hT⟩ := hF.positive_fibre hA hS hf hc
  exact ⟨stationaryFiber f S a, sep_subset, hT, a, ha,
    fun x hx => (mem_stationaryFiber.mp hx).2⟩

/-- **Source:** Jech, Chapter 8, exact fibres in the selection characterization of normality, p.104.
**Statement:** Positive pressing down also gives a positive full fibre.
**Proof:** The supplied constant positive subfamily is contained in its full fibre, and positivity passes to carrier supersets.
**Formalization:** Converts the source constant-subfamily formulation to the reusable fibre formulation. -/
theorem HasSmallSubsetPressingDown.positive_fibre {hAC : AxiomOfChoice V} {F k A S f : V}
    (hp : HasSmallSubsetPressingDown hAC F k A)
    (hF : IsFilterOn F (smallCardinalSubsets hAC A k))
    (hS : IsSmallSubsetFilterPositive hAC F k A S) (hf : IsFunctionOn f S)
    (hc : ∀ x, x ∈ˢ S → x ≠ empty → value f x ∈ˢ x) :
    ∃ a, a ∈ˢ A ∧ IsSmallSubsetFilterPositive hAC F k A (stationaryFiber f S a) := by
  obtain ⟨T, hTS, hT, a, ha, he⟩ := hp S hS f hf hc
  exact ⟨a, ha, hT.mono hF (fun x hx => mem_stationaryFiber.mpr ⟨hTS x hx, he x hx⟩)
    (Subset.trans sep_subset hS.1)⟩

/-- **Source:** Jech, Chapter 8, converse selection characterization of normality, p.104.
**Statement:** A fine k-complete filter with positive pressing down is normal.
**Proof:** On the positive complement of a failed diagonal, choose one failing coordinate from each point; a positive constant subfamily is avoided by the corresponding filter member, a contradiction.
**Formalization:** Bounded Choice produces an actual graph into A, rather than an external assignment of failing coordinates. -/
theorem HasSmallSubsetPressingDown.normal {hAC : AxiomOfChoice V} {F k A : V}
    (hp : HasSmallSubsetPressingDown hAC F k A)
    (hF : IsKappaCompleteFilterOn F (smallCardinalSubsets hAC A k) k)
    (hfine : IsFineSmallSubsetFilter hAC F k A) : IsNormalSmallSubsetFilterOn hAC F k A := by
  classical
  refine ⟨hF, hfine, ?_⟩
  intro t ht
  apply Classical.byContradiction
  intro hn
  let P := smallCardinalSubsets hAC A k
  let S := diff P (smallSubsetDiagonal hAC k A t)
  have hS : IsSmallSubsetFilterPositive hAC F k A S := by
    refine ⟨sep_subset, ?_⟩
    intro h
    rw [show diff P S = smallSubsetDiagonal hAC k A t from relativeComplement_involution sep_subset] at h
    exact hn h
  have hex : ∀ x, x ∈ˢ S → ∃ a, a ∈ˢ A ∧ a ∈ˢ x ∧ ¬ x ∈ˢ value t a := by
    intro x hx
    have hd := mem_diff.mp hx
    apply Classical.byContradiction
    intro hnone
    apply hd.2
    refine (mem_smallSubsetDiagonal hAC).mpr ⟨hd.1, ?_⟩
    intro a ha
    apply Classical.byContradiction
    intro hnot
    exact hnone ⟨a, ((mem_smallCardinalSubsets hAC).mp hd.1).1 a ha, ha, hnot⟩
  obtain ⟨f, hf, hfails⟩ := hAC.select S A (fun x a => a ∈ˢ x ∧ ¬ x ∈ˢ value t a) hex
  obtain ⟨T, hTS, hT, a, ha, he⟩ := hp S hS f ⟨hf.1, hf.2.1⟩
    (fun x hx _ => (hfails x hx).1)
  obtain ⟨x, hxT, hxta⟩ := hT.meets hF.toIsFilterOn (function_value_mem ht ha)
  have hbad := (hfails x (hTS x hxT)).2
  rw [he x hxT] at hbad
  exact hbad hxta

/-- **Source:** Jech, Chapter 8, normality and generalized pressing down, pp.101,104.
**Statement:** For a fine k-complete filter over a nonempty base, diagonal normality is equivalent to the positive constant-selection property.
**Proof:** Combine the two proved directions.
**Formalization:** This exact interface applies to later fine ultrafilters on the same canonical small-subset carrier. -/
theorem smallSubset_normal_iff_pressingDown (hAC : AxiomOfChoice V) {F k A : V}
    (hF : IsKappaCompleteFilterOn F (smallCardinalSubsets hAC A k) k)
    (hfine : IsFineSmallSubsetFilter hAC F k A) (hA : ∃ a, a ∈ˢ A) :
    IsNormalSmallSubsetFilterOn hAC F k A ↔ HasSmallSubsetPressingDown hAC F k A :=
  ⟨fun h => h.pressingDown hA, fun h => h.normal hF hfine⟩

/-- **Source:** Jech, Chapter 8, normality of the generalized club filter, pp.101,104.
**Statement:** The club filter on P_kappa(A) is a fine normal k-complete filter.
**Proof:** Theorem 8.22 gives completeness, singleton cones give fineness, and chosen coordinate clubs together with Lemma 8.23 give diagonal closure.
**Formalization:** All four parts refer to the same actual filter carrier and existing point carrier. -/
theorem smallSubsetClubFilter_normal (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) :
    IsNormalSmallSubsetFilterOn hAC (smallSubsetClubFilter hAC k A) k A := by
  refine ⟨theorem_8_22 hAC hk hu hlarge, ?_, ?_⟩
  · intro a ha
    exact (mem_smallSubsetClubFilter hAC).mpr ⟨sep_subset, _,
      smallSubset_singletonCone_isClub hAC hk hlarge ha, Subset.refl _⟩
  · intro t ht
    let P := smallCardinalSubsets hAC A k
    obtain ⟨E, _, hE⟩ := hAC.select A (power P)
      (fun a C => IsClubOnSmallSubsets hAC k A C ∧ C ⊆ˢ value t a) (by
        intro a ha
        obtain ⟨_, C, hC, hCt⟩ := (mem_smallSubsetClubFilter hAC).mp (function_value_mem ht ha)
        exact ⟨C, mem_power.mpr hC.subset, hC, hCt⟩)
    refine (mem_smallSubsetClubFilter hAC).mpr ⟨sep_subset, smallSubsetDiagonal hAC k A E,
      lemma_8_23 hAC hk hu hlarge (fun a ha => (hE a ha).1), ?_⟩
    intro x hx
    have hd := (mem_smallSubsetDiagonal hAC).mp hx
    refine (mem_smallSubsetDiagonal hAC).mpr ⟨hd.1, ?_⟩
    intro a ha
    exact (hE a (((mem_smallCardinalSubsets hAC).mp hd.1).1 a ha)).2 x (hd.2 a ha)

end Jech.Chapter08
