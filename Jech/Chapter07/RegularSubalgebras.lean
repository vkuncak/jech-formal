import Jech.Chapter07.BooleanAntichains

/-!
# Regular subalgebras and open dense families

## Preserving maximal antichains

An antichain in a subalgebra remains an antichain in the ambient
algebra: the operations and zero are unchanged. Its maximality
can fail, however, because a new ambient positive element may
be disjoint from all its members. A subalgebra is **regular**
when this failure never occurs. Equivalently, every partition
of its own unit remains a partition in the ambient algebra.

Two important kinds of subalgebras are regular. First, a complete
subalgebra of a complete algebra preserves the sum of every
antichain; a sum of one stays one. Second, a dense subalgebra
is regular even if neither algebra is complete. Any positive
ambient element has a positive old refinement, and an old
maximal antichain meets that refinement. Therefore it also meets
the original ambient element.

<details class="proof" markdown="1">
<summary>Proof of regularity for complete and dense subalgebras</summary>

In the complete case, convert maximality to the supremum-one
condition, transport that supremum along the complete inclusion,
and convert back to maximality. In the dense case, take a positive
ambient $b$, refine it by an old positive $a\le b$, and use
old maximality to obtain a member $w$ with $a\cdot w\ne0$.
Monotonicity gives $a\cdot w\le b\cdot w$, so the latter
meet is nonzero as well. The ambient meeting test finishes.
Neither argument uses an additional Choice premise.

</details>

## Refinement and the open dense family below a partition

A family $W$ **refines** a family $Z$ if every member of $W$
lies below some member of $Z$. For partitions, this says that
each new piece is contained in an old piece.

A family of positive elements is **open dense** in the Boolean
order when it is downward closed among positive elements and
every positive element has a refinement in it. The word open
here refers to this order convention. Given a partition $W$,
the positive elements lying below some member of $W$ form an
open dense family. Downward closure is transitivity. Density
comes from taking the nonzero meet with a compatible partition
member. These are the families used in the equivalence of
distributivity, dense intersections, and common refinements.

<details class="proof" markdown="1">
<summary>Proof of density below a partition</summary>

For any positive $b$, maximality of the partition supplies a
member $w$ with $b\cdot w\ne0$. This meet is below both $b$
and $w$, so it belongs to the constructed family and refines
$b$. If a positive $p$ lies below a member already below $w$,
then transitivity puts $p$ below the same $w$. A family of
pieces belongs to this downward family exactly when it refines
$W$ and all of its members are positive.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {A B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, antichains in a subalgebra, p.84.
**Statement:** A subalgebra antichain remains an ambient antichain.
**Proof:** Enlarge only the carrier bound; nonzeroness and all meet equations stay unchanged.
**Formalization:** Distinguishes antichain preservation from preservation of maximality. -/
theorem IsBooleanSubalgebra.antichain_ambient
    (hA : IsBooleanSubalgebra A B zero one join meet neg) {W : V}
    (hW : IsBooleanAntichain (hA.booleanAlgebra hB) W) : IsBooleanAntichain hB W := by
  refine ⟨?_, hW.2⟩
  intro x hx
  have hh := mem_booleanPositive.mp (hW.1 x hx)
  exact mem_booleanPositive.mpr ⟨hA.subset x hh.1, hh.2⟩

/-- **Source:** Jech, Chapter 7, the inherited antichain condition, p.84.
**Statement:** An ambient antichain contained in a subalgebra is an antichain there.
**Proof:** Restrict the positive carrier bound and retain the meet equations.
**Formalization:** The subcarrier-containment premise is explicit. -/
theorem IsBooleanSubalgebra.antichain_restrict
    (hA : IsBooleanSubalgebra A B zero one join meet neg) {W : V}
    (hW : IsBooleanAntichain hB W) (hWA : W ⊆ˢ A) :
    IsBooleanAntichain (hA.booleanAlgebra hB) W :=
  ⟨fun x hx => mem_booleanPositive.mpr ⟨hWA x hx, hW.ne_zero hx⟩, hW.2⟩

/-- **Source:** Jech, Chapter 7, regular subalgebras, p.84.
**Definition:** A subalgebra is regular when all its maximal antichains remain maximal in the ambient algebra.
**Rationale:** New positive elements cannot escape an old partition.
**Formalization:** The inherited source algebra and ambient target algebra are explicit. -/
structure IsRegularBooleanSubalgebra
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (A : V) : Prop where
  subalgebra : IsBooleanSubalgebra A B zero one join meet neg
  maximal_preserving : ∀ {W}, IsMaximalBooleanAntichain (subalgebra.booleanAlgebra hB) W →
    IsMaximalBooleanAntichain hB W

/-- **Source:** Jech, Chapter 7, partition formulation of regularity, p.84.
**Statement:** A regular subalgebra carries each of its partitions to an ambient partition.
**Proof:** Convert partition to maximal antichain, preserve maximality, and convert back.
**Formalization:** Establishes the same supremum-one condition in the larger carrier. -/
theorem IsRegularBooleanSubalgebra.partition_preserving
    (hA : IsRegularBooleanSubalgebra hB A) {W : V}
    (hW : IsBooleanPartition (hA.subalgebra.booleanAlgebra hB) W one) :
    IsBooleanPartition hB W one :=
  maximalBooleanAntichain_iff_partition.mp
    (hA.maximal_preserving (maximalBooleanAntichain_iff_partition.mpr hW))

/-- **Source:** Jech, Chapter 7, complete subalgebras are regular, p.84.
**Statement:** A complete subalgebra of a complete Boolean algebra is regular.
**Proof:** Its inclusion preserves the supremum one of each source maximal antichain.
**Formalization:** Uses the verified agreement of ambient and internal bounds; no Choice is needed. -/
theorem IsCompleteBooleanSubalgebra.regular
    (hA : IsCompleteBooleanSubalgebra hB A) (hc : IsCompleteBooleanAlgebra hB) :
    IsRegularBooleanSubalgebra hB A := by
  refine ⟨hA.subalgebra, ?_⟩
  intro W hW
  have hp := maximalBooleanAntichain_iff_partition.mp hW
  exact maximalBooleanAntichain_iff_partition.mpr
    ⟨hA.subalgebra.antichain_ambient hp.1, (hA.supremum_iff hc hp.2.1).mp hp.2⟩

/-- **Source:** Jech, Chapter 7, dense subalgebras are regular, p.84.
**Statement:** Every dense Boolean subalgebra is regular.
**Proof:** Refine a positive ambient element by a positive old element,
meet the latter with an old maximal-antichain member, and use monotonicity.
**Formalization:** Requires neither ambient completeness nor an additional Choice principle. -/
theorem IsDenseBooleanSubalgebra.regular (hA : IsDenseBooleanSubalgebra hB A) :
    IsRegularBooleanSubalgebra hB A := by
  refine ⟨hA.1, ?_⟩
  intro W hW
  have hamb := hA.1.antichain_ambient (hB := hB) hW.1
  apply (maximalBooleanAntichain_iff_meets hamb).mpr
  intro b hb
  have hbB := (mem_booleanPositive.mp hb).1
  obtain ⟨a, ha, hane, hab⟩ := hA.2.2 b hbB (mem_booleanPositive.mp hb).2
  obtain ⟨w, hw, hne⟩ := (maximalBooleanAntichain_iff_meets hW.1).mp hW
    a (mem_booleanPositive.mpr ⟨ha, hane⟩)
  refine ⟨w, hw, ?_⟩
  intro hz
  have haB := hA.1.subset a ha
  have hh := hB.meet_mono haB (hamb.subset w hw) hbB (hamb.subset w hw)
    hab (hB.le_refl (hamb.subset w hw))
  rw [hz] at hh
  exact hne ((hB.le_zero_iff (hB.meet_closed haB (hamb.subset w hw))).mp hh)

/-- **Source:** Jech, Chapter 7, refinement of partitions, p.85.
**Definition:** Every member of the first family lies below some member of the second.
**Rationale:** Each new piece refines one old piece.
**Formalization:** The family relation is meaningful independently; partition premises are added where required. -/
def BooleanRefines (_hB : IsBooleanAlgebraOn B zero one join meet neg) (W Z : V) : Prop :=
  ∀ w, w ∈ˢ W → ∃ z, z ∈ˢ Z ∧ BooleanLE zero meet neg w z

/-- **Source:** Jech, Chapter 7, open dense subsets of a Boolean algebra, p.85.
**Definition:** A positive downward cut that is also dense in the Boolean order.
**Rationale:** Every positive element has a refinement in the family, and further positive refinements stay in it.
**Formalization:** Reuses the actual positive-carrier cut and density predicates. -/
def IsOpenDenseBooleanSubset (hB : IsBooleanAlgebraOn B zero one join meet neg) (D : V) : Prop :=
  IsBooleanCut hB D ∧ IsDenseBooleanSubset hB D

/-- **Source:** Jech, Chapter 7, the family below a partition in Lemma 7.16, p.85.
**Definition:** Positive elements below at least one member of the given family.
**Rationale:** Converts a partition requirement into an open dense refinement requirement.
**Formalization:** Separation bounds the result by the actual positive carrier. -/
noncomputable def booleanFamilyDownward
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (W : V) : V :=
  sep (booleanPositive B zero) (fun x => ∃ w, w ∈ˢ W ∧ BooleanLE zero meet neg x w)

/-- **Source:** Jech, Chapter 7, downward closure of the partition family, p.85.
**Statement:** The positive family below any carrier family is a cut.
**Proof:** Compose its witnessed comparison with a further positive refinement.
**Formalization:** All intermediate comparisons have explicit carrier bounds. -/
theorem booleanFamilyDownward_isCut {W : V} (hW : W ⊆ˢ B) :
    IsBooleanCut hB (booleanFamilyDownward hB W) := by
  refine ⟨sep_subset, ?_⟩
  intro p hp q hq hpq
  obtain ⟨hqpos, w, hw, hqw⟩ := mem_sep.mp hq
  exact mem_sep.mpr ⟨hp, w, hw,
    hB.le_trans (mem_booleanPositive.mp hp).1 (mem_booleanPositive.mp hqpos).1
      (hW w hw) hpq hqw⟩

/-- **Source:** Jech, Chapter 7, open density below a partition, Lemma 7.16, p.85.
**Statement:** The positive family below a partition is open dense.
**Proof:** Downward closure was proved; density uses a nonzero meet with a partition member.
**Formalization:** No choice function for all positive elements is required. -/
theorem IsBooleanPartition.downward_openDense {W : V} (hW : IsBooleanPartition hB W one) :
    IsOpenDenseBooleanSubset hB (booleanFamilyDownward hB W) := by
  refine ⟨booleanFamilyDownward_isCut hW.1.subset, ?_, ?_⟩
  · intro x hx
    exact (mem_booleanPositive.mp (mem_sep.mp hx).1).1
  · intro b hb hbne
    obtain ⟨w, hw, hbwne⟩ := (maximalBooleanAntichain_iff_meets hW.1).mp
      (maximalBooleanAntichain_iff_partition.mpr hW) b
      (mem_booleanPositive.mpr ⟨hb, hbne⟩)
    have hwB := hW.1.subset w hw
    refine ⟨meet b w, mem_sep.mpr ⟨mem_booleanPositive.mpr
      ⟨hB.meet_closed hb hwB, hbwne⟩, w, hw, hB.meet_le_right hb hwB⟩,
      hbwne, hB.meet_le_left hb hwB⟩

/-- **Source:** Jech, Chapter 7, common-refinement interpretation of open dense families, p.85.
**Statement:** A positive family is contained in the downward family exactly when it refines the original family.
**Proof:** Unpack the witnessed membership condition.
**Formalization:** The positive-carrier condition is retained explicitly. -/
theorem booleanRefines_iff_subset_downward {W Z : V} (hW : W ⊆ˢ booleanPositive B zero) :
    BooleanRefines hB W Z ↔ W ⊆ˢ booleanFamilyDownward hB Z := by
  constructor
  · intro h w hw
    exact mem_sep.mpr ⟨hW w hw, h w hw⟩
  · intro h w hw
    exact (mem_sep.mp (h w hw)).2

end Jech.Chapter07
