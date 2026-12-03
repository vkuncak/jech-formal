import Jech.Chapter09.FiniteSubsets
import Jech.Chapter03.Countability
import Jech.Chapter05.CardinalArithmeticSubsets

/-!
# Almost disjoint sets

## Definition 9.20

Two infinite subsets of $\omega$ are **almost disjoint** when their
intersection is finite. An almost disjoint family consists of infinite
subsets of $\omega$ whose distinct members are pairwise almost disjoint.
The word *almost* permits a small common part; it does not permit a
member of the family itself to be small.

For a regular cardinal $\kappa$, the corresponding notion uses
$\kappa$-sized subsets of $\kappa$, with intersections of size strictly
below $\kappa$. It is useful during a construction to allow a different
ambient carrier $S$: each family member still has size $\kappa$, but
lies in $S$. An internal injection $S\to\kappa$ then transports the
whole family to subsets of $\kappa$ without changing any relevant size.

The generalized predicate below records those set-theoretic size
conditions for any parameter $\kappa$. The source's regular-cardinal
setting is retained in results that require regularity; a stronger
construction may legitimately work for every infinite cardinal.
All comparisons use internal injections and bijections, so these
definitions do not assume that arbitrary sets have cardinal
representatives.

<details class="proof" markdown="1">
<summary>Why the two notions agree at omega</summary>

A set has cardinality strictly below $\omega$ exactly when it is
finite. An injection into $\omega$ makes it at most countable; the
strict inequality rules out a bijection with $\omega$. Conversely,
a finite set injects into $\omega$ and cannot be in bijection with
the infinite set $\omega$.

Every infinite subset of $\omega$ is countably infinite, using its
inherited well-order. Thus the generalized size-$\omega$ definition
on the carrier $\omega$ agrees exactly with the infinite-member,
finite-intersection definition.

</details>

<details class="proof" markdown="1">
<summary>Transport through one actual injection</summary>

Let $e:S\to T$ be injective. For subsets $X,Y\subseteq S$,
injectivity gives

$$e[X]\cap e[Y]=e[X\cap Y].$$

Restriction of the same graph gives bijections $X\cong e[X]$ and
$X\cap Y\cong e[X\cap Y]$. Therefore member sizes and strict
intersection bounds are preserved. Also, equality of the two image
subsets forces $X=Y$. The image assignment on the family is itself
an internal bijection onto the transported family, so the number of
family members is preserved as well.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Definition 9.20, p.118, natural-number case.
**Definition:** An almost disjoint family consists of infinite subsets of omega with finite intersections between distinct members.
**Rationale:** Each member is large while every pairwise overlap is small.
**Formalization:** The family is bounded by the actual power set of omega, and all finiteness assertions concern internal sets. -/
def IsAlmostDisjointFamily (F : V) : Prop :=
  F ⊆ˢ power omega ∧ (∀ X, X ∈ˢ F → InfiniteSet X) ∧
    ∀ X, X ∈ˢ F → ∀ Y, Y ∈ˢ F → X ≠ Y → FiniteSet (inter X Y)

/-- **Source:** Jech, Chapter 9, Definition 9.20 and its carrier transport in Lemma 9.21, p.118.
**Definition:** A family on S has members of size k and pairwise intersections of size strictly below k.
**Rationale:** This carrier-relative form allows construction on a sequence set before transport to the stated cardinal carrier.
**Formalization:** Cardinal sizes are expressed by actual internal bijections and strict injection comparison; regularity is a separate theorem hypothesis. -/
def IsAlmostDisjointFamilyOn (k S F : V) : Prop :=
  F ⊆ˢ power S ∧ (∀ X, X ∈ˢ F → EquinumerousSets X k) ∧
    ∀ X, X ∈ˢ F → ∀ Y, Y ∈ˢ F → X ≠ Y → CardinalLT (inter X Y) k

/-- **Source:** Jech, Chapter 9, agreement of the two clauses of Definition 9.20, p.118.
**Statement:** A set has cardinality strictly below omega exactly when it is finite.
**Proof:** Strictly smaller implies at most countable but not countably infinite; conversely a finite set injects into omega and cannot be equinumerous with it.
**Formalization:** Applies to arbitrary internal sets without invoking AC. -/
theorem cardinalLT_omega_iff_finiteSet {X : V} : CardinalLT X (omega : V) ↔ FiniteSet X := by
  constructor
  · intro h
    rcases atMostCountable_iff_cardinalLE_omega.mpr h.1 with hfin | hc
    · exact hfin
    · exact (h.2 hc).elim
  · intro hfin
    refine ⟨(show AtMostCountable X from Or.inl hfin).cardinalLE, ?_⟩
    intro he
    exact (show CountableSet X from he).infinite hfin

/-- **Source:** Jech, Chapter 9, Definition 9.20, p.118, exact omega specialization.
**Statement:** The carrier-relative size-omega definition on omega is equivalent to the ordinary almost-disjoint-family definition.
**Proof:** Infinite subsets of omega are countably infinite, and cardinality below omega is exactly finiteness.
**Formalization:** The equivalence preserves the same actual family and ambient carrier. -/
theorem almostDisjointFamily_iff_omega {F : V} :
    IsAlmostDisjointFamily F ↔ IsAlmostDisjointFamilyOn omega omega F := by
  constructor
  · intro hF
    refine ⟨hF.1, ?_, fun X hX Y hY hne => cardinalLT_omega_iff_finiteSet.mpr (hF.2.2 X hX Y hY hne)⟩
    intro X hX
    exact countable_iff_atMostCountable_and_infinite.mpr
      ⟨atMostCountable_subset (Or.inr omega_countable) (mem_power.mp (hF.1 X hX)), hF.2.1 X hX⟩
  · intro hF
    exact ⟨hF.1, fun X hX => (show CountableSet X from hF.2.1 X hX).infinite,
      fun X hX Y hY hne => cardinalLT_omega_iff_finiteSet.mp (hF.2.2 X hX Y hY hne)⟩

/-- **Source:** Jech, Chapter 9, Definition 9.20, p.118, small-subset comparison.
**Statement:** A set injecting into an ordinal below a cardinal has size strictly below that cardinal.
**Proof:** Compose with the ordinal inclusion; a reverse injection would contradict the cardinal's initiality.
**Formalization:** This supplies a strict comparison without choosing a cardinal representative for the small set. -/
theorem cardinalLT_of_ordinal_bound {k a X : V} (hk : IsCardinal k) (ha : a ∈ˢ k)
    (hX : CardinalLE X a) : CardinalLT X k := by
  apply cardinalLT_iff.mpr
  refine ⟨hX.trans (cardinalLE_of_subset (hk.ordinal.subset_of_mem ha)), ?_⟩
  intro hrev
  exact hk.not_cardinalLE_smaller ha (hrev.trans hX)

/-- **Source:** Jech, Chapter 9, transport in Lemma 9.21, p.118.
**Statement:** An injection carries the intersection of two source subsets onto the intersection of their images.
**Proof:** Two preimages with the same image are equal; the reverse inclusion follows by mapping a common member.
**Formalization:** Both sides are actual internal Replacement images and intersections. -/
theorem image_inter_of_injection {f S T X Y : V} (hf : IsInjectionFrom f S T)
    (hX : X ⊆ˢ S) (hY : Y ⊆ˢ S) :
    inter (image (value f) X) (image (value f) Y) = image (value f) (inter X Y) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, hzx⟩ := mem_image.mp (mem_inter.mp hz).1
    obtain ⟨y, hy, hzy⟩ := mem_image.mp (mem_inter.mp hz).2
    have he := hf.value_injective (hX x hx) (hY y hy) (hzx.symm.trans hzy)
    exact mem_image.mpr ⟨x, mem_inter.mpr ⟨hx, he.symm ▸ hy⟩, hzx⟩
  · intro hz
    obtain ⟨x, hx, hzx⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, hzx⟩,
      mem_image.mpr ⟨x, (mem_inter.mp hx).2, hzx⟩⟩

/-- **Source:** Jech, Chapter 9, preservation of the number of sets in Lemma 9.21, p.118.
**Statement:** Direct image under an injection induces a bijection between a family of source subsets and its transported image family.
**Proof:** Image is injective on source subsets, and the family image is its exact range.
**Formalization:** The witness is the actual graph of the image assignment on the given internal family. -/
theorem subsetFamily_image_equinumerous {f S T F : V} (hf : IsInjectionFrom f S T)
    (hF : F ⊆ˢ power S) :
    EquinumerousSets F (image (fun X => image (value f) X) F) := by
  refine ⟨graph F (fun X => image (value f) X), graph_isBijectionFrom
    (fun X hX => mem_image.mpr ⟨X, hX, rfl⟩) ?_ ?_⟩
  · intro X Y hX hY he
    exact image_injective_on_subsets hf (mem_power.mp (hF X hX)) (mem_power.mp (hF Y hY)) he
  · intro Z hZ
    obtain ⟨X, hX, he⟩ := mem_image.mp hZ
    exact ⟨X, hX, he.symm⟩

/-- **Source:** Jech, Chapter 9, the final transport step in Lemma 9.21, p.118.
**Statement:** An injection of ambient carriers transports an almost disjoint family while retaining every member size and every strict intersection bound.
**Proof:** Restricted injections preserve member sizes, and the intersection-image equality transfers the original small-overlap comparison.
**Formalization:** Uses one supplied internal injection and no new Choice. -/
theorem almostDisjointFamily_image {k S T F f : V} (hf : IsInjectionFrom f S T)
    (hF : IsAlmostDisjointFamilyOn k S F) :
    IsAlmostDisjointFamilyOn k T (image (fun X => image (value f) X) F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ
    apply mem_power.mpr
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact function_value_mem hf.1 (mem_power.mp (hF.1 X hX) x hx)
  · intro Z hZ
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ
    exact (image_equinumerous_of_injection hf (mem_power.mp (hF.1 X hX))).symm.trans (hF.2.1 X hX)
  · intro Z hZ W hW hne
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hZ
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hW
    have hXS := mem_power.mp (hF.1 X hX)
    have hYS := mem_power.mp (hF.1 Y hY)
    have hsmall := hF.2.2 X hX Y hY (fun he => hne (congrArg (fun Z => image (value f) Z) he))
    rw [image_inter_of_injection hf hXS hYS]
    have he := image_equinumerous_of_injection hf (Subset.trans (inter_subset_left X Y) hXS)
    exact ⟨he.symm.cardinalLE.trans hsmall.1, fun hb => hsmall.2 (he.trans hb)⟩

end Jech.Chapter09
