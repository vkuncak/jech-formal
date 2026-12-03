import Jech.Chapter07.CompleteSubalgebras
import Jech.Chapter05.Zorn

/-!
# Antichains, partitions, and dense refinements

## Incompatible positive elements

An **antichain** in a Boolean algebra is a set of nonzero
elements any two distinct members of which have zero meet.
The nonzero requirement matters: adding zero would otherwise
change a family without changing any compatibility test.
A **partition of $a$** is an antichain whose supremum is $a$.
A partition, without qualification, is a partition of the unit.
These are the notions of Definition 7.14.

A maximal antichain meets every positive element: for every
$b>0$, some member $w$ has $b\cdot w\ne0$. Otherwise $b$
could be adjoined. Conversely, this meeting property prevents
any new positive member from being adjoined. It is equivalent
to saying that the antichain has supremum one. These statements
hold even when the algebra is not complete: maximality proves
existence of this particular supremum.

<details class="proof" markdown="1">
<summary>Proof of the three maximality characterizations</summary>

If a positive $b$ is disjoint from every antichain member, its
adjunction is still an antichain. Maximality puts $b$ in the old
family, contradicting $b\cdot b=b\ne0$. Conversely, a new
member in a larger antichain would be disjoint from the old
family, violating the meeting property.

Suppose the meeting property holds and $c$ bounds the antichain.
If $c\ne1$, its positive complement meets some member $w$.
But $w\le c$ makes that meet zero, a contradiction. Thus the
unit is the least upper bound. In the other direction, if a
positive $b$ were disjoint from the whole family, its complement
would bound that family. A supremum of one forces $-b=1$ and
then $b=0$, again a contradiction.

</details>

## Choosing a partition inside a dense family

Under the explicitly stated Axiom of Choice, Zorn's lemma
produces a maximal antichain inside any prescribed family of
positive elements. A chain of antichains has its union as an
upper bound, since any two union members occur together in one
stage of the chain.

If the prescribed family is dense, the resulting antichain is
maximal in the whole algebra. Indeed, a positive element
disjoint from it has a positive dense refinement; that refinement
could be adjoined inside the prescribed family. We will use this
construction for the partitions occurring in saturation and
distributivity arguments. The maximality equivalences above
need no Choice; this existence theorem does.

<details class="proof" markdown="1">
<summary>Proof of maximal extension and the dense-family consequence</summary>

Order by inclusion the antichains contained in the prescribed
family and extending the initial antichain. This is a set
bounded by the family's power set. The initial antichain gives
a member, and the union of each nonempty chain remains an
antichain and an extension. Zorn gives a maximal member.

For a dense family, suppose a positive element is disjoint from
that member. Choose one positive dense refinement below it.
Monotonicity of meet keeps this refinement disjoint from every
old member. Its adjunction lies in the prescribed family, so
relative maximality would put it into the antichain itself.
Its meet with itself would then be both zero and nonzero.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, Definition 7.14, p.84.
**Definition:** An antichain is a positive-carrier subset with zero meet between distinct members.
**Rationale:** Its members are mutually incompatible nonzero alternatives.
**Formalization:** Both positivity and pairwise distinctness are explicit. -/
def IsBooleanAntichain (_hB : IsBooleanAlgebraOn B zero one join meet neg) (W : V) : Prop :=
  W ⊆ˢ booleanPositive B zero ∧
    ∀ x, x ∈ˢ W → ∀ y, y ∈ˢ W → x ≠ y → meet x y = zero

/-- **Source:** Jech, Chapter 7, partitions in Definition 7.14, p.84.
**Definition:** A partition of a is an antichain with supremum a.
**Rationale:** Its incompatible pieces exhaust the specified element.
**Formalization:** Uses the established actual-family supremum universal property. -/
def IsBooleanPartition (hB : IsBooleanAlgebraOn B zero one join meet neg) (W a : V) : Prop :=
  IsBooleanAntichain hB W ∧ IsBooleanSupremum hB W a

/-- **Source:** Jech, Chapter 7, maximal antichains, p.84.
**Definition:** An antichain is maximal when every containing antichain equals it.
**Rationale:** No further positive incompatible element can be adjoined.
**Formalization:** Maximality is inclusion maximality among actual internal families. -/
def IsMaximalBooleanAntichain (hB : IsBooleanAlgebraOn B zero one join meet neg) (W : V) : Prop :=
  IsBooleanAntichain hB W ∧
    ∀ Z, IsBooleanAntichain hB Z → W ⊆ˢ Z → Z = W

/-- **Source:** Jech, Chapter 7, antichain carrier bounds, p.84.
**Statement:** Every member of an antichain belongs to the Boolean carrier.
**Proof:** Unpack positivity.
**Formalization:** Exposes the bound used by all finite Boolean laws. -/
theorem IsBooleanAntichain.subset {W : V} (hW : IsBooleanAntichain hB W) : W ⊆ˢ B :=
  fun x hx => (mem_booleanPositive.mp (hW.1 x hx)).1

/-- **Source:** Jech, Chapter 7, antichain positivity, p.84.
**Statement:** Every antichain member is nonzero.
**Proof:** Extract the nonzero part of positive-carrier membership.
**Formalization:** Zero can never be a partition piece. -/
theorem IsBooleanAntichain.ne_zero {W x : V} (hW : IsBooleanAntichain hB W)
    (hx : x ∈ˢ W) : x ≠ zero := (mem_booleanPositive.mp (hW.1 x hx)).2

/-- **Source:** Jech, Chapter 7, subfamilies of antichains, p.84.
**Statement:** Every subfamily of an antichain is an antichain.
**Proof:** Restrict positivity and incompatibility.
**Formalization:** No cardinal or completeness assumptions are needed. -/
theorem IsBooleanAntichain.mono {W Z : V} (hW : IsBooleanAntichain hB W) (hZW : Z ⊆ˢ W) :
    IsBooleanAntichain hB Z :=
  ⟨Subset.trans hZW hW.1, fun x hx y hy hne => hW.2 x (hZW x hx) y (hZW y hy) hne⟩

/-- **Source:** Jech, Chapter 7, the empty antichain, p.84.
**Statement:** The empty family is an antichain.
**Proof:** All its membership requirements are vacuous.
**Formalization:** Supplies the starting family for maximal extension. -/
theorem booleanAntichain_empty (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanAntichain hB empty :=
  ⟨empty_subset _, fun x hx => (not_mem_empty x hx).elim⟩

/-- **Source:** Jech, Chapter 7, adjoining an incompatible positive element, p.84.
**Statement:** A positive element disjoint from an antichain can be adjoined to it.
**Proof:** Check the old-old, old-new and new-old pairs; the new-new pair is excluded by distinctness.
**Formalization:** The enlarged family is the actual union with a singleton. -/
theorem IsBooleanAntichain.adjoin {W b : V} (hW : IsBooleanAntichain hB W)
    (hb : b ∈ˢ booleanPositive B zero) (hdis : ∀ w, w ∈ˢ W → meet b w = zero) :
    IsBooleanAntichain hB (binUnion W (sing b)) := by
  have hbB := (mem_booleanPositive.mp hb).1
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hW.1 x hx
    · exact (mem_sing.mp hx).symm ▸ hb
  · intro x hx y hy hne
    rcases mem_binUnion.mp hx with hx | hx
    · rcases mem_binUnion.mp hy with hy | hy
      · exact hW.2 x hx y hy hne
      · have he := mem_sing.mp hy
        subst y
        rw [hB.meet_comm (hW.subset x hx) hbB]
        exact hdis x hx
    · have he := mem_sing.mp hx
      subst x
      rcases mem_binUnion.mp hy with hy | hy
      · exact hdis y hy
      · exact (hne (mem_sing.mp hy).symm).elim

/-- **Source:** Jech, Chapter 7, maximal-antichain meeting test, p.84.
**Statement:** An antichain is maximal exactly when every positive element has nonzero meet with a member.
**Proof:** An element missing all members can be adjoined; a member newly adjoined in a strict extension misses all old members.
**Formalization:** This equivalence does not require completeness or Choice. -/
theorem maximalBooleanAntichain_iff_meets {W : V} (hW : IsBooleanAntichain hB W) :
    IsMaximalBooleanAntichain hB W ↔
      ∀ b, b ∈ˢ booleanPositive B zero → ∃ w, w ∈ˢ W ∧ meet b w ≠ zero := by
  classical
  constructor
  · intro hm b hb
    apply Classical.byContradiction
    intro hn
    have hd : ∀ w, w ∈ˢ W → meet b w = zero := by
      intro w hw
      exact Classical.byContradiction (fun h => hn ⟨w, hw, h⟩)
    have he := hm.2 _ (hW.adjoin hb hd) (fun x hx => mem_binUnion.mpr (Or.inl hx))
    have hbW : b ∈ˢ W := he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    have hz := hd b hbW
    rw [hB.meet_self (mem_booleanPositive.mp hb).1] at hz
    exact (mem_booleanPositive.mp hb).2 hz
  · intro hm
    refine ⟨hW, ?_⟩
    intro Z hZ hWZ
    apply Subset.antisymm _ hWZ
    intro b hb
    apply Classical.byContradiction
    intro hn
    obtain ⟨w, hw, hbw⟩ := hm b (hZ.1 b hb)
    exact hbw (hZ.2 b hb w (hWZ w hw) (fun he => hn (he.symm ▸ hw)))

/-- **Source:** Jech, Chapter 7, partitions are maximal antichains, Definition 7.14, p.84.
**Statement:** An antichain is maximal exactly when it is a partition of one.
**Proof:** The meeting test forces every upper bound to be one; conversely a disjoint positive element would give a smaller complementary upper bound.
**Formalization:** Proves existence of the required supremum even in an incomplete algebra. -/
theorem maximalBooleanAntichain_iff_partition {W : V} :
    IsMaximalBooleanAntichain hB W ↔ IsBooleanPartition hB W one := by
  classical
  constructor
  · intro hm
    have hW := hm.1
    have hmeet := (maximalBooleanAntichain_iff_meets hW).mp hm
    refine ⟨hW, hW.subset, hB.one_mem, fun w hw => hB.le_one (hW.subset w hw), ?_⟩
    intro b hb hub
    by_cases he : b = one
    · exact he.symm ▸ hB.le_refl hB.one_mem
    have hnb : neg b ≠ zero := by
      intro hz
      have hh := congrArg neg hz
      rw [hB.neg_neg hb, hB.neg_zero] at hh
      exact he hh
    obtain ⟨w, hw, hnw⟩ := hmeet (neg b) (mem_booleanPositive.mpr ⟨hB.neg_closed hb, hnb⟩)
    have hle := hB.meet_mono (hB.neg_closed hb) (hW.subset w hw)
      (hB.neg_closed hb) hb (hB.le_refl (hB.neg_closed hb)) (hub w hw)
    rw [hB.meet_comm (hB.neg_closed hb) hb, hB.meet_neg hb] at hle
    exact (hnw ((hB.le_zero_iff (hB.meet_closed (hB.neg_closed hb) (hW.subset w hw))).mp hle)).elim
  · intro hp
    apply (maximalBooleanAntichain_iff_meets hp.1).mpr
    intro b hb
    apply Classical.byContradiction
    intro hn
    have hbB := (mem_booleanPositive.mp hb).1
    have hneg : BooleanLE zero meet neg one (neg b) := by
      apply hp.2.2.2.2 _ (hB.neg_closed hbB)
      intro w hw
      apply (hB.disjoint_iff_le_neg (hp.1.subset w hw) hbB).mp
      rw [hB.meet_comm (hp.1.subset w hw) hbB]
      exact Classical.byContradiction (fun h => hn ⟨w, hw, h⟩)
    have he := (hB.one_le_iff (hB.neg_closed hbB)).mp hneg
    have hz := congrArg neg he
    rw [hB.neg_neg hbB, hB.neg_one] at hz
    exact (mem_booleanPositive.mp hb).2 hz

/-- **Source:** Jech, Chapter 7, unions of chains of antichains, pp.84–85.
**Statement:** The union of an inclusion-chain of antichains is an antichain.
**Proof:** Two union members occur together in one of their two comparable witnessing stages.
**Formalization:** The empty chain is allowed and gives the empty antichain. -/
theorem booleanAntichain_chain_union {C : V}
    (hC : ∀ W, W ∈ˢ C → IsBooleanAntichain hB W)
    (hchain : ∀ W, W ∈ˢ C → ∀ Z, Z ∈ˢ C → W ⊆ˢ Z ∨ Z ⊆ˢ W) :
    IsBooleanAntichain hB (sUnion C) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hx
    exact (hC W hW).1 x hxW
  · intro x hx y hy hne
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hx
    obtain ⟨Z, hZ, hyZ⟩ := mem_sUnion.mp hy
    rcases hchain W hW Z hZ with hWZ | hZW
    · exact (hC Z hZ).2 x (hWZ x hxW) y hyZ hne
    · exact (hC W hW).2 x hxW y (hZW y hyZ) hne

/-- **Source:** Jech, Chapter 7, maximal antichains within a prescribed family, pp.84–85.
**Statement:** Under AC an antichain extends to an antichain maximal among those in a specified containing family.
**Proof:** Apply Zorn to the actual bounded set of antichain extensions and use chain unions.
**Formalization:** Retains the prescribed internal family and initial antichain.
**Axiom note:** AC is used through the established internal Zorn theorem. -/
theorem booleanAntichain_maximal_extension (hAC : AxiomOfChoice V) {S G : V}
    (hG : IsBooleanAntichain hB G) (hGS : G ⊆ˢ S) :
    ∃ W, IsBooleanAntichain hB W ∧ G ⊆ˢ W ∧ W ⊆ˢ S ∧
      ∀ Z, IsBooleanAntichain hB Z → Z ⊆ˢ S → W ⊆ˢ Z → Z = W := by
  classical
  let P := sep (power S) (fun W => IsBooleanAntichain hB W ∧ G ⊆ˢ W)
  let r := fun W Z : V => W ⊆ˢ Z ∧ W ≠ Z
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro W Z Y _ _ _ hWZ hZY
    refine ⟨Subset.trans hWZ.1 hZY.1, ?_⟩
    intro he
    exact hWZ.2 (Subset.antisymm hWZ.1 (he.symm ▸ hZY.1))
  have hGP : G ∈ˢ P := mem_sep.mpr ⟨mem_power.mpr hGS, hG, Subset.refl _⟩
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hanti : ∀ W, W ∈ˢ C → IsBooleanAntichain hB W :=
      fun W hW => (mem_sep.mp (hC.1 W hW)).2.1
    have hchain : ∀ W, W ∈ˢ C → ∀ Z, Z ∈ˢ C → W ⊆ˢ Z ∨ Z ⊆ˢ W := by
      intro W hW Z hZ
      rcases hC.2.2.trichotomy hW hZ with h | he | h
      · exact Or.inl h.1
      · exact Or.inl (he ▸ Subset.refl W)
      · exact Or.inr h.1
    have hu := booleanAntichain_chain_union hanti hchain
    have hUS : sUnion C ⊆ˢ S := by
      intro x hx
      obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hx
      exact (mem_power.mp (mem_sep.mp (hC.1 W hW)).1) x hxW
    have hGU : G ⊆ˢ sUnion C := by
      obtain ⟨W, hW⟩ := hC.2.1
      exact fun x hx => mem_sUnion.mpr ⟨W, hW, (mem_sep.mp (hC.1 W hW)).2.2 x hx⟩
    refine ⟨sUnion C, mem_sep.mpr ⟨mem_power.mpr hUS, hu, hGU⟩, ?_⟩
    intro W hW
    by_cases he : W = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨fun x hx => mem_sUnion.mpr ⟨W, hW, hx⟩, he⟩
  obtain ⟨W, hWP, hmax⟩ := zorn hAC hr ⟨G, hGP⟩ hchains
  refine ⟨W, (mem_sep.mp hWP).2.1, (mem_sep.mp hWP).2.2,
    mem_power.mp (mem_sep.mp hWP).1, ?_⟩
  intro Z hZ hZS hWZ
  apply Classical.byContradiction
  intro hne
  exact hmax Z (mem_sep.mpr ⟨mem_power.mpr hZS, hZ,
    Subset.trans (mem_sep.mp hWP).2.2 hWZ⟩) ⟨hWZ, Ne.symm hne⟩

/-- **Source:** Jech, Chapter 7, partitions inside dense families, pp.84–85.
**Statement:** Under AC every dense subset contains a partition of the unit.
**Proof:** Take a relatively maximal antichain; a missed positive element has a positive dense refinement that could be adjoined.
**Formalization:** Constructs an actual internal partition inside the supplied family.
**Axiom note:** Only the maximal-antichain existence step invokes AC. -/
theorem denseBooleanSubset_contains_partition (hAC : AxiomOfChoice V) {S : V}
    (hS : IsDenseBooleanSubset hB S) :
    ∃ W, IsBooleanPartition hB W one ∧ W ⊆ˢ S := by
  classical
  obtain ⟨W, hW, _, hWS, hmax⟩ :=
    booleanAntichain_maximal_extension hAC (booleanAntichain_empty hB) (empty_subset S)
  refine ⟨W, maximalBooleanAntichain_iff_partition.mp
    ((maximalBooleanAntichain_iff_meets hW).mpr ?_), hWS⟩
  intro b hb
  apply Classical.byContradiction
  intro hn
  have hbB := (mem_booleanPositive.mp hb).1
  obtain ⟨d, hdS, hdne, hdb⟩ := hS.2 b hbB (mem_booleanPositive.mp hb).2
  have hdB := hS.1 d hdS
  have hdis : ∀ w, w ∈ˢ W → meet d w = zero := by
    intro w hw
    have hbw : meet b w = zero := Classical.byContradiction (fun h => hn ⟨w, hw, h⟩)
    have hh := hB.meet_mono hdB (hW.subset w hw) hbB (hW.subset w hw)
      hdb (hB.le_refl (hW.subset w hw))
    rw [hbw] at hh
    exact (hB.le_zero_iff (hB.meet_closed hdB (hW.subset w hw))).mp hh
  have hadj := hW.adjoin (mem_booleanPositive.mpr ⟨hdB, hdne⟩) hdis
  have he := hmax _ hadj
    (fun x hx => (mem_binUnion.mp hx).elim (hWS x) (fun hh => (mem_sing.mp hh).symm ▸ hdS))
    (fun x hx => mem_binUnion.mpr (Or.inl hx))
  have hdW : d ∈ˢ W := he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  have hz := hdis d hdW
  rw [hB.meet_self hdB] at hz
  exact hdne hz

end Jech.Chapter07
