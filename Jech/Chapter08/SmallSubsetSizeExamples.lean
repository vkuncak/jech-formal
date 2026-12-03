import Jech.Chapter08.SmallSubsetClosure

/-!
# Size restrictions and one-operation closure

## Exercise 8.18: a club excluding countable points

**Statement.** If $\kappa>\omega_1$, the family

$$\{x\in P_\kappa(A):|x|\ge\aleph_1\}$$

is closed unbounded. In contrast, every operation
$F:[A]^{<\omega}\to A$ has a countably infinite closed
subset, under the standing large-ambient-set hypothesis.
Thus the single-operation basis of Theorem 8.28 cannot extend
unchanged to larger regular cardinals.

<details class="proof" markdown="1">
<summary>Solution and the contrast with operation closure</summary>

Choose one subset $b\subseteq A$ of size $\aleph_1$.
Adjoining $b$ to any small point proves unboundedness of the
displayed family. The union of a nonempty increasing chain
contains one of its stages, so its size remains at least
$\aleph_1$; regularity keeps that union below $\kappa$.

For an operation $F$, start with a countably infinite seed.
Regard $e\mapsto\{F(e)\}$ as a small-valued finite-support
function at $\omega_1$ and form its least closure hull. The
hull is at most countable and still contains its countably
infinite seed, so it is countably infinite. It is closed under
$F$ but cannot have cardinality at least $\aleph_1$.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, the size-restricted club in Exercise 8.18, p.104.
**Definition:** Retain the small subsets of A into which the prescribed size l injects.
**Rationale:** Gives the exact lower-cardinality condition used by the exercise.
**Formalization:** Cardinal comparison continues to mean an internal injection graph. -/
noncomputable def largeSmallSubsets (hAC : AxiomOfChoice V) (k A l : V) : V :=
  sep (smallCardinalSubsets hAC A k) (fun x => CardinalLE l x)

/-- **Source:** Jech, Chapter 8, membership in the size-restricted club, p.104.
**Statement:** Membership is exactly smallness over A and the lower cardinal bound.
**Proof:** Expand Separation.
**Formalization:** Exposes both sides of the cardinal-size interval. -/
theorem mem_largeSmallSubsets (hAC : AxiomOfChoice V) {k A l x : V} :
    x ∈ˢ largeSmallSubsets hAC k A l ↔ x ∈ˢ smallCardinalSubsets hAC A k ∧ CardinalLE l x := mem_sep

/-- **Source:** Jech, Chapter 8, size-restriction argument in Exercise 8.18, p.104.
**Statement:** For every cardinal l below a regular k, the small subsets of A of size at least l form a club.
**Proof:** Use an internal image of l inside A as a fixed seed; adjoin it for unboundedness and retain one stage for nonempty-chain closure.
**Formalization:** Includes the finite and zero lower bounds as well as the uncountable case. -/
theorem largeSmallSubsets_isClub (hAC : AxiomOfChoice V) {k A l : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (hl : IsCardinal l) (hlk : l ∈ˢ k) :
    IsClubOnSmallSubsets hAC k A (largeSmallSubsets hAC k A l) := by
  obtain ⟨j, hj⟩ := hlarge
  let b := image (value j) l
  have hlsub := hk.1.ordinal.subset_of_mem hlk
  have heb := image_equinumerous_of_injection hj hlsub
  have hb : b ∈ˢ smallCardinalSubsets hAC A k := by
    refine (mem_smallCardinalSubsets hAC).mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact function_value_mem hj.1 (hlsub a ha)
    · rw [cardinality_congr hAC heb.symm, cardinality_of_cardinal hAC hl]
      exact hlk
  refine ⟨⟨sep_subset, ?_⟩, ?_⟩
  · intro a f ha han hak hf _
    have hfP : IsFunctionFrom f a (smallCardinalSubsets hAC A k) :=
      ⟨hf.1, hf.2.1, Subset.trans hf.2.2 sep_subset⟩
    refine (mem_largeSmallSubsets hAC).mpr
      ⟨smallSubsets_sequenceUnion_mem hAC hk ⟨j, hj⟩ ha hak hfP, ?_⟩
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr han
    exact ((mem_largeSmallSubsets hAC).mp (function_value_mem hf hi)).2.trans
      (cardinalLE_of_subset (value_subset_sequenceSup hf.1 (hf.2.1.symm ▸ hi)))
  · intro x hx
    exact ⟨binUnion x b, (mem_largeSmallSubsets hAC).mpr
      ⟨(smallCardinalSubsets_kappaComplete hAC hk ⟨j, hj⟩).union_mem hx hb,
        heb.cardinalLE.trans (cardinalLE_of_subset (subset_binUnion_right _ _))⟩,
      subset_binUnion_left _ _⟩

/-- **Source:** Jech, Chapter 8, Exercise 8.18, p.104.
**Statement:** Above omega one, the small subsets whose cardinality is at least aleph one form a club.
**Proof:** Apply the general lower-size club theorem with the successor cardinal of omega.
**Formalization:** Omega one is the established canonical cardinal successor, not a newly postulated ordinal. -/
theorem exercise_8_18 (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A)
    (hone : cardinalSuccessor (omega : V) ∈ˢ k) :
    IsClubOnSmallSubsets hAC k A (largeSmallSubsets hAC k A (cardinalSuccessor omega)) :=
  largeSmallSubsets_isClub hAC hk hlarge (cardinalSuccessor_isCardinal omega) hone

/-- **Source:** Jech, Chapter 8, single operations in Theorem 8.28 and Exercise 8.18, pp.102–104.
**Definition:** An operation-closed point contains the operation's value at each of its finite supports.
**Rationale:** The operation outputs an element, whereas the earlier closure functions output a whole small subset.
**Formalization:** This actual Separation family includes the empty-support requirement. -/
noncomputable def operationClosurePoints (hAC : AxiomOfChoice V) (k A F : V) : V :=
  sep (smallCardinalSubsets hAC A k) (fun x => ∀ e, e ∈ˢ finiteSubsets x → value F e ∈ˢ x)

/-- **Source:** Jech, Chapter 8, operation-closed point membership, pp.102–104.
**Statement:** A point is operation-closed exactly when it is small and contains each finite-support value.
**Proof:** Expand Separation.
**Formalization:** Keeps the actual point-carrier and closure conditions visible. -/
theorem mem_operationClosurePoints (hAC : AxiomOfChoice V) {k A F x : V} :
    x ∈ˢ operationClosurePoints hAC k A F ↔ x ∈ˢ smallCardinalSubsets hAC A k ∧
      ∀ e, e ∈ˢ finiteSubsets x → value F e ∈ˢ x := mem_sep

/-- **Source:** Jech, Chapter 8, countable closure observation following Exercise 8.18, p.104.
**Statement:** Every single operation on a sufficiently large A has a countably infinite closed subset of A.
**Proof:** Apply the small-valued hull construction at omega one to singleton operation values and a countably infinite internal image seed.
**Formalization:** The hull is internally coded, its countability is proved by injections in both directions, and no enumeration of all of A is used. -/
theorem operation_countable_closed_subset (hAC : AxiomOfChoice V) {A F : V}
    (hlarge : CardinalLE (cardinalSuccessor (omega : V)) A)
    (hF : IsFunctionFrom F (finiteSubsets A) A) :
    ∃ x, x ⊆ˢ A ∧ CountableSet x ∧ ∀ e, e ∈ˢ finiteSubsets x → value F e ∈ˢ x := by
  let k := cardinalSuccessor (omega : V)
  have hk : IsRegularCardinal k := cardinalSuccessor_regular hAC omega_isCardinal (Subset.refl _)
  have hwk : (omega : V) ∈ˢ k := cardinalSuccessor_gt ordinal_omega
  obtain ⟨j, hj⟩ := hlarge
  have hwsub := hk.1.ordinal.subset_of_mem hwk
  let b := image (value j) omega
  have heb : EquinumerousSets (omega : V) b := image_equinumerous_of_injection hj hwsub
  have hb : b ∈ˢ smallCardinalSubsets hAC A k := by
    refine (mem_smallCardinalSubsets hAC).mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      exact function_value_mem hj.1 (hwsub n hn)
    · rw [cardinality_congr hAC heb.symm, cardinality_omega]
      exact hwk
  let f := graph (finiteSubsets A) (fun e => sing (value F e))
  have hf : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k) :=
    graph_isFunctionFrom (fun e he => singleton_mem_smallCardinalSubsets hAC hk
      (function_value_mem hF he))
  let x := finiteClosureHull f b
  have hx := (mem_smallSubsetClosurePoints hAC).mp (finiteClosureHull_mem hAC hk hwk ⟨j, hj⟩ hf hb)
  have hx' := (mem_smallCardinalSubsets hAC).mp hx.1
  have hxsmall : CardinalLT x k := by
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hk.1]
    exact hx'.2
  have hcount : CountableSet x := cantor_bernstein (cardinalLE_of_lt_successor hAC hxsmall)
    (heb.cardinalLE.trans (cardinalLE_of_subset (subset_finiteClosureHull f b)))
  refine ⟨x, hx'.1, hcount, ?_⟩
  intro e he
  have he' := mem_finiteSubsets.mp he
  have heA := mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hx'.1, he'.2⟩
  have hc := hx.2 e he
  rw [show value f e = sing (value F e) from value_graph_on (finiteSubsets A) _ heA] at hc
  exact hc _ (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 8, failure of a single-operation basis above omega one, Exercise 8.18, p.104.
**Statement:** No single operation can have all its small closed points inside the club of uncountable points when k is greater than omega one.
**Proof:** Its countably infinite closed subset is a point of P_kappa(A) and cannot admit an injection of omega one.
**Formalization:** Gives the precise obstruction to replacing a small-set-valued closure function by one element-valued operation at higher cardinals. -/
theorem no_single_operation_basis_above_omegaOne (hAC : AxiomOfChoice V) {k A F : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A)
    (hone : cardinalSuccessor (omega : V) ∈ˢ k) (hF : IsFunctionFrom F (finiteSubsets A) A) :
    ¬ operationClosurePoints hAC k A F ⊆ˢ largeSmallSubsets hAC k A (cardinalSuccessor omega) := by
  have hlargeOne := (cardinalLE_of_subset (hk.1.ordinal.subset_of_mem hone)).trans hlarge
  obtain ⟨x, hxA, hcount, hclosed⟩ := operation_countable_closed_subset hAC hlargeOne hF
  have hx : x ∈ˢ smallCardinalSubsets hAC A k := by
    refine (mem_smallCardinalSubsets hAC).mpr ⟨hxA, ?_⟩
    rw [cardinality_congr hAC hcount, cardinality_omega]
    exact hk.1.ordinal.transitive _ _ hone (cardinalSuccessor_gt ordinal_omega)
  intro hsub
  have hle := ((mem_largeSmallSubsets hAC).mp (hsub x
    ((mem_operationClosurePoints hAC).mpr ⟨hx, hclosed⟩))).2.trans hcount.cardinalLE
  exact (cardinalSuccessor_isCardinal omega).not_cardinalLE_smaller
    (cardinalSuccessor_gt ordinal_omega) hle

end Jech.Chapter08
