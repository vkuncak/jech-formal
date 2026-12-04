import Jech.Chapter03.FiniteCardinals
import Jech.Chapter03.CanonicalPairing
import Jech.Chapter03.Projections

/-!
# Countable sets and finite descriptions

## What “countable” means here

The book uses **countable** for a set of exactly the same size as
$\omega$. A finite set is therefore not countable in this terminology.
A set is **at most countable** when it is finite or countable; it is
**uncountable** when it is infinite and not countable.

There are two useful descriptions of the same upper bound. A set is at
most countable precisely when its elements can be assigned distinct
natural-number labels, that is, when it injects into $\omega$. A
countable set can additionally be enumerated without repetitions by all
of $\omega$. Repetitions in an enumeration do not prevent an upper bound:
choose the least index at which each output appears. Least indices are
uniquely determined, so this construction uses no selection from an
arbitrary family of nonempty sets.

<details class="proof" markdown="1">
<summary>Why an injection into omega gives the finite-or-countable alternative</summary>

Pull back the well-order of $\omega$ along the injection. The resulting
well-order gives the source a cardinal representative $\kappa$. Since
$\kappa$ injects into $\omega$ and both are cardinals, $\kappa\le\omega$.
Either $\kappa$ is a natural number, making the source finite, or
$\kappa=\omega$, making it countable. The reverse implication follows
from a finite counting map or a countable bijection.

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Definition:** A countable set is equinumerous with omega.
**Rationale:** The source reserves this word for infinite countability.
**Formalization:** The witnessing bijection is an internal set graph. -/
def CountableSet (A : V) : Prop := EquinumerousSets A omega

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Definition:** A set is at most countable if it is finite or countable.
**Rationale:** This includes the empty set and all finite sets.
**Formalization:** Reuses the original graph-based finite predicate. -/
def AtMostCountable (A : V) : Prop := FiniteSet A ∨ CountableSet A

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Definition:** A set is uncountable if it is infinite and not countable.
**Rationale:** Both conditions matter under the book's convention.
**Formalization:** No cardinal representative is assumed to exist. -/
def UncountableSet (A : V) : Prop := InfiniteSet A ∧ ¬ CountableSet A

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Statement:** Omega is countable.
**Proof:** Use its identity bijection.
**Formalization:** This fixes the reference size for all later constructions. -/
theorem omega_countable : CountableSet (omega : V) := EquinumerousSets.refl _

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Statement:** A countable set is infinite.
**Proof:** A finite counting would identify omega with one of its members,
contradicting that omega is a cardinal.
**Formalization:** Uses actual composition of the witnessing bijections. -/
theorem CountableSet.infinite {A : V} (hA : CountableSet A) : InfiniteSet A := by
  rintro ⟨n, hn, hs⟩
  exact omega_isCardinal.2 n hn
    (hA.symm.trans (show EquinumerousSets n A from hs).symm)

/-- **Source:** Jech, Chapter 3, countability terminology and Exercise 3.2,
pp. 30, 34. **Statement:** A set is at most countable exactly when it
injects into omega. **Proof:** Compare its least ordinal representative
with the cardinal omega; the reverse direction uses its counting map.
**Formalization:** Well-orderability is proved from the injection. -/
theorem atMostCountable_iff_cardinalLE_omega {A : V} :
    AtMostCountable A ↔ CardinalLE A (omega : V) := by
  constructor
  · rintro (hfin | hc)
    · obtain ⟨n, hn, hs⟩ := hfin
      exact (show EquinumerousSets n A from hs).symm.cardinalLE.trans
        (cardinalLE_of_subset (ordinal_omega.subset_of_mem hn))
    · exact hc.cardinalLE
  · intro h
    obtain ⟨f, hf⟩ := h
    have hA := (HasOrdinalCardinality.of_ordinal (ordinal_omega (V := V))).of_injection hf
    have hk : CardinalLE (cardinalOf A hA) (omega : V) :=
      (cardinalOf_equinumerous hA).symm.cardinalLE.trans ⟨f, hf⟩
    have hsub := (cardinalLE_iff_subset_of_cardinals
      (cardinalOf_cardinal hA) omega_isCardinal).mp hk
    rcases ((cardinalOf_ordinal hA).subset_iff ordinal_omega).mp hsub with he | hmem
    · right
      change EquinumerousSets A omega
      rw [← he]
      exact cardinalOf_equinumerous hA
    · exact Or.inl ((finiteSet_iff_cardinalOf_mem_omega hA).mpr hmem)

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Statement:** An at most countable set has an internal injection into omega.
**Proof:** Use the characterization just proved.
**Formalization:** Exposes a reusable witness-bearing comparison. -/
theorem AtMostCountable.cardinalLE {A : V} (hA : AtMostCountable A) :
    CardinalLE A (omega : V) := atMostCountable_iff_cardinalLE_omega.mp hA

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Statement:** A set is countable exactly when it is both at most countable
and infinite. **Proof:** Infinitude excludes the finite alternative.
**Formalization:** Keeps exact and upper-bound countability distinct. -/
theorem countable_iff_atMostCountable_and_infinite {A : V} :
    CountableSet A ↔ AtMostCountable A ∧ InfiniteSet A := by
  constructor
  · intro h
    exact ⟨Or.inr h, h.infinite⟩
  · rintro ⟨hfin | hc, hinf⟩
    · exact (hinf hfin).elim
    · exact hc

/-- **Source:** Jech, Chapter 3, countability terminology, p. 30.
**Statement:** A set is uncountable exactly when it is not at most countable.
**Proof:** Negate the finite-or-countable alternative.
**Formalization:** Does not presuppose that arbitrary sets are well-orderable. -/
theorem uncountable_iff_not_atMostCountable {A : V} :
    UncountableSet A ↔ ¬ AtMostCountable A := by
  constructor
  · rintro ⟨hinf, hnc⟩ (hf | hc)
    · exact hinf hf
    · exact hnc hc
  · intro h
    exact ⟨fun hf => h (Or.inl hf), fun hc => h (Or.inr hc)⟩

/-!
## Exercise 3.2: subsets, finite unions, and images

**Statement.**

1. A subset of a countable set is at most countable.
2. The union of a nonempty finite family of countable sets is countable.
3. The image of a countable set under a function is at most countable.

The nonempty qualification in part 2 is necessary: the union of the
empty family is empty. More generally, a finite family of at most
countable sets always has an at most countable union. We prove this
stronger upper-bound statement before deriving the exact-countability
conclusion for a nonempty family.

<details class="proof" markdown="1">
<summary>Solution of parts 1 and 3</summary>

For a subset, restrict the natural-number labels already assigned to
the larger set. For an image, begin with an enumeration of the source
and apply the function to every term. Some outputs may repeat. Assign
each output its first occurrence; these least indices are distinct.
A finite source has a finite image, so the same argument proves the
more general at-most-countable version.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.2(i), p. 34.
**Statement:** A subset of an at most countable set is at most countable.
**Proof:** Compose inclusion with an injection into omega.
**Formalization:** Includes finite and empty source sets. -/
theorem atMostCountable_subset {A B : V} (hA : AtMostCountable A) (hBA : B ⊆ˢ A) :
    AtMostCountable B :=
  atMostCountable_iff_cardinalLE_omega.mpr
    ((cardinalLE_of_subset hBA).trans hA.cardinalLE)

/-- **Source:** Jech, Chapter 3, Exercise 3.2(i), p. 34.
**Statement:** Every subset of a countable set is at most countable.
**Proof:** Apply the more general subset theorem.
**Formalization:** This is the exact source conclusion. -/
theorem countable_subset_atMostCountable {A B : V} (hA : CountableSet A)
    (hBA : B ⊆ˢ A) : AtMostCountable B := atMostCountable_subset (Or.inr hA) hBA

/-- **Source:** Jech, Chapter 3, Exercise 3.2(iii), p. 34.
**Statement:** An assignment from an at most countable set onto a stated
codomain makes that codomain at most countable.
**Proof:** In the finite case use finite-image closure; in the countable
case enumerate the source and choose each output's least natural preimage.
**Formalization:** The latter selection is unique, not an application of
set-theoretic Choice to arbitrary fibres. -/
theorem atMostCountable_of_cover {A B : V} (hA : AtMostCountable A) (F : V → V)
    (hm : ∀ x, x ∈ˢ A → F x ∈ˢ B)
    (hs : ∀ y, y ∈ˢ B → ∃ x, x ∈ˢ A ∧ F x = y) : AtMostCountable B := by
  rcases hA with hf | hc
  · exact Or.inl (finiteSet_of_cover hf F hs)
  · apply atMostCountable_iff_cardinalLE_omega.mpr
    have hp : ProjectsOnto A B := ⟨graph A F, graph_isFunctionOnto hm hs⟩
    exact (hc.symm.projectsOnto.trans hp).cardinalLE_of_ordinal ordinal_omega

/-- **Source:** Jech, Chapter 3, Exercise 3.2(iii), p. 34.
**Statement:** The Replacement image of an at most countable set is at most
countable. **Proof:** The defining assignment covers its own image.
**Formalization:** The image is an actual internal set. -/
theorem atMostCountable_image {A : V} (hA : AtMostCountable A) (F : V → V) :
    AtMostCountable (image F A) := by
  apply atMostCountable_of_cover hA F
  · intro x hx
    exact mem_image.mpr ⟨x, hx, rfl⟩
  · intro y hy
    obtain ⟨x, hx, he⟩ := mem_image.mp hy
    exact ⟨x, hx, he.symm⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.2(iii), p. 34.
**Statement:** The direct image of an at most countable set under an
internal function is at most countable.
**Proof:** Every output lies in the image of the function's evaluation
assignment; apply image closure and then subset closure.
**Formalization:** The given set may include points outside the function's
domain, since only actual graph pairs contribute to its direct image. -/
theorem atMostCountable_directImage {f A : V} (hf : IsFunction f)
    (hA : AtMostCountable A) : AtMostCountable (directImage f A) := by
  apply atMostCountable_subset (atMostCountable_image hA (value f))
  intro y hy
  obtain ⟨x, hx, hp⟩ := mem_directImage.mp hy
  exact mem_image.mpr ⟨x, hx, (value_eq_of_pair hf hp).symm⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.2(iii), p. 34.
**Statement:** The image of a countable set under an internal function is
at most countable. **Proof:** Specialize the general image theorem.
**Formalization:** Gives the exact source statement with the graph visible. -/
theorem countable_directImage_atMostCountable {f A : V} (hf : IsFunction f)
    (hA : CountableSet A) : AtMostCountable (directImage f A) :=
  atMostCountable_directImage hf (Or.inr hA)

/-!
<details class="proof" markdown="1">
<summary>Solution of part 2: finite unions</summary>

First consider two at most countable sets. Give their elements natural
labels and attach tag zero or tag one according to the summand. This
embeds their disjoint sum in $\omega\times\omega$, which the canonical
pairing theorem identifies with $\omega$. Forgetting the tag maps onto
the ordinary union, so the image theorem gives the same upper bound
for the union even when the two sets overlap.

Now induct through a finite family, adjoining one member set at a time.
Only the two maps required for the current step are used. No enumeration
is chosen simultaneously for an arbitrary infinite family. If the finite
family is nonempty and each member is countable, one member injects
$\omega$ back into the union. Cantor–Bernstein upgrades the upper bound
to an exact countable bijection.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.2(ii), p. 34.
**Statement:** A binary union of at most countable sets is at most countable.
**Proof:** The tagged sum injects into the natural square, and deleting
tags maps it onto the ordinary union.
**Formalization:** Uses only two individual injection witnesses. -/
theorem atMostCountable_binUnion {A B : V} (hA : AtMostCountable A)
    (hB : AtMostCountable B) : AtMostCountable (binUnion A B) := by
  have hsum : AtMostCountable (cardinalSumCarrier A B) :=
    atMostCountable_iff_cardinalLE_omega.mpr
      (cardinalSum_le_infinite_cardinal omega_isCardinal (Subset.refl _)
        hA.cardinalLE hB.cardinalLE)
  apply atMostCountable_of_cover hsum pairSecond
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact mem_binUnion.mpr (Or.inl (by simpa only [sumLeft, pairSecond_kpair] using hx))
    · exact mem_binUnion.mpr (Or.inr (by simpa only [sumRight, pairSecond_kpair] using hx))
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact ⟨sumLeft x, mem_cardinalSumCarrier.mpr (Or.inl ⟨x, hx, rfl⟩),
        pairSecond_kpair _ _⟩
    · exact ⟨sumRight x, mem_cardinalSumCarrier.mpr (Or.inr ⟨x, hx, rfl⟩),
        pairSecond_kpair _ _⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.2(ii), p. 34, strengthened form.
**Statement:** The union of a finite family of at most countable sets is
at most countable. **Proof:** Finite-set induction reduces the assertion
to the empty union and binary union closure.
**Formalization:** Each member's hypothesis is used only when it is adjoined. -/
theorem atMostCountable_finite_sUnion {X : V} (hX : FiniteSet X)
    (hm : ∀ A, A ∈ˢ X → AtMostCountable A) : AtMostCountable (sUnion X) := by
  apply finiteSet_induction
    (fun X => (∀ A, A ∈ˢ X → AtMostCountable A) → AtMostCountable (sUnion X))
    ?_ ?_ hX hm
  · intro _
    exact Or.inl (finiteSet_sUnion empty_finiteSet
      (fun A hA => (not_mem_empty A hA).elim))
  · intro Y A _ ih hmembers
    have hY : AtMostCountable (sUnion Y) :=
      ih (fun B hB => hmembers B (mem_binUnion.mpr (Or.inl hB)))
    have hA : AtMostCountable A :=
      hmembers A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    have he : sUnion (binUnion Y (sing A)) = binUnion (sUnion Y) A := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
        rcases mem_binUnion.mp hB with hB | hB
        · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨B, hB, hxB⟩))
        · exact mem_binUnion.mpr (Or.inr ((mem_sing.mp hB) ▸ hxB))
      · intro hx
        rcases mem_binUnion.mp hx with hx | hx
        · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
          exact mem_sUnion.mpr ⟨B, mem_binUnion.mpr (Or.inl hB), hxB⟩
        · exact mem_sUnion.mpr ⟨A, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hx⟩
    rw [he]
    exact atMostCountable_binUnion hY hA

/-- **Source:** Jech, Chapter 3, Exercise 3.2(ii), p. 34, corrected exact form.
**Statement:** The union of a nonempty finite family of countable sets is
countable. **Proof:** Finite union closure gives an injection into omega;
one countable member gives an injection back. Apply Cantor–Bernstein.
**Formalization:** The explicit nonempty hypothesis excludes the empty
union, which is finite under the source's definition of countable. -/
theorem countable_nonempty_finite_sUnion {X : V} (hX : FiniteSet X)
    (hne : ∃ A, A ∈ˢ X) (hm : ∀ A, A ∈ˢ X → CountableSet A) :
    CountableSet (sUnion X) := by
  have hupper := atMostCountable_finite_sUnion hX (fun A hA => Or.inr (hm A hA))
  obtain ⟨A, hA⟩ := hne
  have hsub : A ⊆ˢ sUnion X := fun x hx => mem_sUnion.mpr ⟨A, hA, hx⟩
  exact cantor_bernstein hupper.cardinalLE
    ((hm A hA).symm.cardinalLE.trans (cardinalLE_of_subset hsub))

/-- **Source:** Jech, Chapter 3, Exercise 3.2(ii), p. 34, empty-family boundary.
**Statement:** The empty union is at most countable and is not countable.
**Proof:** The empty family is a finite family of finite sets, so its
union is finite; exact countability would imply infinitude.
**Formalization:** Records explicitly why the nonempty correction is needed. -/
theorem empty_union_countability :
    AtMostCountable (sUnion (empty : V)) ∧ ¬ CountableSet (sUnion (empty : V)) := by
  have hf := finiteSet_sUnion (empty_finiteSet (V := V))
    (fun A hA => (not_mem_empty A hA).elim)
  exact ⟨Or.inl hf, fun hc => hc.infinite hf⟩

/-!
## Exercise 3.3: pairs of natural numbers

**Statement.** Prove that $\omega\times\omega$ is countable.

<details class="proof" markdown="1">
<summary>Solution</summary>

Restrict the chapter's canonical ordering of ordinal pairs to natural
pairs. Every predecessor set is finite: all its coordinates are bounded
by the larger coordinate of the pair under consideration. The resulting
order therefore has type $\omega$, and its order-type map is the
required bijection. This is the already proved natural-square case of
the canonical pairing theorem.

The source suggests the alternative arithmetic enumeration
$\langle m,n\rangle\mapsto 2^m(2n+1)-1$. It encodes the first coordinate
as the exponent of two in the successor of the output and the second
as its odd part. The checked proof here uses the canonical pairing
constructed in the main chapter, so no additional arithmetic coding
theorem is needed.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.3, p. 34.
**Statement:** The natural-number square is countable.
**Proof:** Use the canonical natural-square bijection from Theorem 3.5.
**Formalization:** The witness is the internal canonical order-type graph. -/
theorem omega_square_countable : CountableSet (prod (omega : V) omega) :=
  omega_square_equinumerous

/-- **Source:** Jech, Chapter 3, Exercises 3.2–3.4, p. 34.
**Statement:** The product of two at most countable sets is at most countable.
**Proof:** Embed both coordinates in omega and use the countable square.
**Formalization:** Includes empty products without an extra nonemptiness premise. -/
theorem atMostCountable_prod {A B : V} (hA : AtMostCountable A)
    (hB : AtMostCountable B) : AtMostCountable (prod A B) :=
  atMostCountable_iff_cardinalLE_omega.mpr
    (cardinalProduct_le_infinite_cardinal omega_isCardinal (Subset.refl _)
      hA.cardinalLE hB.cardinalLE)

/-!
## Exercise 3.4: finite sequences and finite subsets

**Statement.**

1. The set of all finite sequences of natural numbers is countable.
2. The set of all finite subsets of a countable set is countable.

A **finite sequence in $X$** is a function from some natural ordinal
$n$ into $X$. The length is part of its domain, so sequences of different
lengths remain different even if their displayed values happen to
repeat. The sequence of length zero is included.

All these graphs form a set. For each $n\in\omega$, the function space
$X^n$ is a set; Replacement collects these function spaces and Union
collects their members. The construction works for every internal set
$X$, independently of its size.
-/

/-- **Source:** Jech, Chapter 3, Exercises 3.4 and 3.6, p. 34.
**Definition:** The set of finite sequences in a carrier is the union of
the function spaces from its natural-number lengths.
**Rationale:** Each member is an actual function with its exact finite domain.
**Formalization:** Replacement over omega followed by Union constructs this
set; it is not an external collection of Lean lists. -/
noncomputable def finiteSequences (X : V) : V :=
  sUnion (image (fun n => functionSet n X) omega)

/-- **Source:** Jech, Chapter 3, Exercises 3.4 and 3.6, p. 34.
**Statement:** A member of the finite-sequence carrier is exactly a
function from some natural ordinal into the stated carrier.
**Proof:** Unpack the union, image, and function-space membership rules.
**Formalization:** Supplies both construction and elimination for the exact graph carrier. -/
theorem mem_finiteSequences {X f : V} :
    f ∈ˢ finiteSequences X ↔ ∃ n, n ∈ˢ (omega : V) ∧ IsFunctionFrom f n X := by
  constructor
  · intro hf
    obtain ⟨Y, hY, hfY⟩ := mem_sUnion.mp hf
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hY
    exact ⟨n, hn, mem_functionSet.mp hfY⟩
  · rintro ⟨n, hn, hf⟩
    exact mem_sUnion.mpr ⟨functionSet n X, mem_image.mpr ⟨n, hn, rfl⟩,
      mem_functionSet.mpr hf⟩

/-- **Source:** Jech, Chapter 3, Exercises 3.4 and 3.8, p. 34.
**Statement:** Enlarging the allowed value set enlarges the finite-sequence
carrier. **Proof:** Keep each graph and its finite domain, enlarging only
its range bound. **Formalization:** No change of representation is involved. -/
theorem finiteSequences_mono {X Y : V} (hXY : X ⊆ˢ Y) :
    finiteSequences X ⊆ˢ finiteSequences Y := by
  intro f hf
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hf
  exact mem_finiteSequences.mpr ⟨n, hn, hfn.1, hfn.2.1,
    fun y hy => hXY y (hfn.2.2 y hy)⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.4, p. 34, transport of alphabets.
**Statement:** Equinumerous carriers have equinumerous finite-sequence sets.
**Proof:** Postcompose each sequence by the supplied bijection; postcomposition
with its inverse reverses the operation, preserving every finite domain.
**Formalization:** The maps between sequences and their inverses are internal
graphs, constructed from one fixed alphabet bijection. -/
theorem finiteSequences_congr {A B : V} (hAB : EquinumerousSets A B) :
    EquinumerousSets (finiteSequences A) (finiteSequences B) := by
  obtain ⟨f, hf⟩ := hAB
  let g := Jech.Chapter01.inverse f
  have hg : IsBijectionFrom g B A := inverse_isBijectionFrom hf
  apply equinumerous_of_inverse (fun s => compose f s) (fun t => compose g t)
  · intro s hs
    obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
    exact mem_finiteSequences.mpr ⟨n, hn, compose_isFunctionFrom hf.1 hsn⟩
  · intro t ht
    obtain ⟨n, hn, htn⟩ := mem_finiteSequences.mp ht
    exact mem_finiteSequences.mpr ⟨n, hn, compose_isFunctionFrom hg.1 htn⟩
  · intro s hs
    obtain ⟨n, _, hsn⟩ := mem_finiteSequences.mp hs
    have hfs := compose_isFunctionFrom hf.1 hsn
    have hgfs := compose_isFunctionFrom hg.1 hfs
    apply function_ext hgfs.1 hsn.1 (hgfs.2.1.trans hsn.2.1.symm)
    intro x hx
    have hxn : x ∈ˢ n := hgfs.2.1 ▸ hx
    rw [value_compose_from hg.1 hfs hxn, value_compose_from hf.1 hsn hxn]
    exact bijection_inverse_value hf (function_value_mem hsn hxn)
  · intro t ht
    obtain ⟨n, _, htn⟩ := mem_finiteSequences.mp ht
    have hgt := compose_isFunctionFrom hg.1 htn
    have hfgt := compose_isFunctionFrom hf.1 hgt
    apply function_ext hfgt.1 htn.1 (hfgt.2.1.trans htn.2.1.symm)
    intro x hx
    have hxn : x ∈ˢ n := hfgt.2.1 ▸ hx
    rw [value_compose_from hf.1 hgt hxn, value_compose_from hg.1 htn hxn]
    exact bijection_value_inverse hf (function_value_mem htn hxn)

/-- **Source:** Jech, Chapter 3, Exercise 3.4(ii), p. 34.
**Statement:** A singleton is finite.
**Proof:** Adjoin its unique element to the empty finite set.
**Formalization:** The resulting finite cardinal witness is an internal
counting graph. -/
theorem finiteSet_singleton (a : V) : FiniteSet (sing a) := by
  have he : binUnion (empty : V) (sing a) = sing a := by
    apply ext
    intro x
    rw [mem_binUnion]
    exact ⟨fun h => h.elim (fun hn => (not_mem_empty x hn).elim) id, Or.inr⟩
  exact he ▸ finiteSet_adjoin empty_finiteSet a

/-- **Source:** Jech, Chapter 3, Exercises 3.4(ii) and 3.8, p. 34.
**Statement:** The range of a finite sequence in a carrier is a finite
subset of that carrier. **Proof:** Its range bound gives inclusion, and
evaluation covers the range from its finite natural domain.
**Formalization:** Uses the existing graph-based finite-subset family. -/
theorem finiteSequence_range_mem {X f : V} (hf : f ∈ˢ finiteSequences X) :
    ran f ∈ˢ finiteSubsets X := by
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hf
  refine mem_finiteSubsets.mpr ⟨hfn.2.2, ?_⟩
  apply finiteSet_of_cover (natural_finiteSet hn) (value f)
  intro y hy
  obtain ⟨x, hp⟩ := mem_ran.mp hy
  exact ⟨x, hfn.2.1 ▸ mem_dom.mpr ⟨y, hp⟩, value_eq_of_pair hfn.1 hp⟩

/-- **Source:** Jech, Chapter 3, Exercises 3.4(ii) and 3.8, p. 34.
**Statement:** Each finite subset is the exact range of some finite sequence
in the original carrier. **Proof:** A finite counting bijection enumerates
the subset and remains a function into the larger carrier.
**Formalization:** An enumeration is produced for the single supplied subset;
no simultaneous family of enumerations is chosen. -/
theorem finiteSequence_range_surjective {X Y : V} (hY : Y ∈ˢ finiteSubsets X) :
    ∃ f, f ∈ˢ finiteSequences X ∧ ran f = Y := by
  obtain ⟨hYX, n, hn, f, hf⟩ := mem_finiteSubsets.mp hY
  refine ⟨f, mem_finiteSequences.mpr ⟨n, hn, hf.1.1, hf.1.2.1, ?_⟩, hf.2.2⟩
  intro y hy
  exact hYX y (hf.2.2 ▸ hy)

/-- **Source:** Jech, Chapter 3, Exercises 3.4(ii) and 3.8, p. 34.
**Statement:** Finite subsets are a projection of finite sequences.
**Proof:** The assignment taking a graph to its range lands in, and covers,
the finite-subset carrier. **Formalization:** Its Replacement graph is an
actual internal surjection. -/
theorem finiteSequences_projectsOnto_finiteSubsets (X : V) :
    ProjectsOnto (finiteSequences X) (finiteSubsets X) :=
  ⟨graph (finiteSequences X) ran,
    graph_isFunctionOnto (fun _ hf => finiteSequence_range_mem hf)
      (fun _ hY => finiteSequence_range_surjective hY)⟩

/-- **Source:** Jech, Chapter 3, Exercises 3.4(ii) and 3.8, p. 34.
**Statement:** A carrier injects into its family of finite subsets.
**Proof:** Send each element to its singleton.
**Formalization:** Uses singleton injectivity and a set-coded graph. -/
theorem cardinalLE_finiteSubsets (X : V) : CardinalLE X (finiteSubsets X) := by
  refine ⟨graph X sing, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    refine mem_finiteSubsets.mpr ⟨?_, finiteSet_singleton x⟩
    intro y hy
    exact (mem_sing.mp hy).symm ▸ hx
  · intro x y _ _ he
    exact sing_inj he

/-- **Source:** Jech, Chapter 3, Exercises 3.4(ii) and 3.8, p. 34,
projection-to-cardinality step.
**Statement:** If a carrier and its finite-sequence set are both
equinumerous with the same ordinal, so is its finite-subset family.
**Proof:** The range projection gives the upper bound by least ordinal
preimages, and singleton inclusion gives the reverse bound.
**Formalization:** The ordinal hypothesis makes the reverse-of-surjection
argument independent of arbitrary Choice. -/
theorem finiteSubsets_equinumerous_of_sequences {X k : V} (hk : IsOrdinal k)
    (hX : EquinumerousSets X k) (hs : EquinumerousSets (finiteSequences X) k) :
    EquinumerousSets (finiteSubsets X) k := by
  have hp : ProjectsOnto k (finiteSubsets X) :=
    hs.symm.projectsOnto.trans (finiteSequences_projectsOnto_finiteSubsets X)
  exact cantor_bernstein (hp.cardinalLE_of_ordinal hk)
    (hX.symm.cardinalLE.trans (cardinalLE_finiteSubsets X))

/-!
<details class="proof" markdown="1">
<summary>Solution of Exercise 3.4</summary>

For part 1, recursively code a finite natural sequence. Give the empty
sequence code zero. If the first entry is $x$ and the remaining sequence
has code $c$, give the whole sequence code $\Gamma(x,c)+1$, using the
natural pairing function from Exercise 3.3. The successor keeps nonempty
codes apart from zero; injectivity of $\Gamma$ recovers both the first
entry and the code of the tail. Induction therefore recovers every
entry and the exact length from the code. Every code is natural.

The formal proof temporarily reads each internal graph as a finite list
of its values, in its domain order. This reading preserves the domain
length, and equality of the lists is proved to imply equality of the
original graphs. The recursive list code consequently gives an internal
injection of finite sequence graphs into $\omega$. The one-entry
sequences inject $\omega$ back, so Cantor–Bernstein proves countability.

For part 2, first transport the finite-sequence construction along one
fixed bijection between the given countable set and $\omega$. This
makes its finite-sequence set countable as well. Taking the range of a
sequence maps onto its finite subsets: a finite subset has a finite
counting bijection, hence is the range of a finite sequence. Least
natural preimages give an injection of the finite-subset family into
$\omega$. Singletons provide the injection back. This proof never
chooses an enumeration for every finite subset at once.

</details>
-/

private noncomputable def naturalLengthIndex (x : V) : Nat := by
  classical
  exact if h : ∃ n : Nat, x = vnat n then Classical.choose h else 0

private theorem naturalLengthIndex_vnat (n : Nat) :
    naturalLengthIndex (vnat n : V) = n := by
  classical
  have he : ∃ m : Nat, (vnat n : V) = vnat m := ⟨n, rfl⟩
  rw [naturalLengthIndex, dite_eq_left he]
  exact (finiteOrdinal_eq_iff.mp (Classical.choose_spec he)).symm

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34, finite-graph bridge.
**Definition:** Read the values of an internal finite sequence in domain
order into a finite list. **Rationale:** This finite description supports
recursive coding while the mathematical sequence remains its original graph.
**Formalization:** The external length is uniquely determined by its natural
domain; a default outside natural domains has no mathematical role. -/
noncomputable def finiteSequenceList (f : V) : List V :=
  List.ofFn (fun i : Fin (naturalLengthIndex (dom f)) => value f (vnat i.val))

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34, finite-graph bridge.
**Statement:** For a known finite domain, the graph's list is its values
at exactly the bounded numeral positions.
**Proof:** The natural ordinal's external index is unique.
**Formalization:** Identifies the representation without changing the graph. -/
theorem finiteSequenceList_of_domain {f : V} {n : Nat} (hd : dom f = vnat n) :
    finiteSequenceList f = List.ofFn (fun i : Fin n => value f (vnat i.val)) := by
  unfold finiteSequenceList
  rw [hd, naturalLengthIndex_vnat]

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34, finite-graph bridge.
**Statement:** The length of the list names the sequence's exact domain.
**Proof:** Read the unique natural domain as a numeral and use the length
of a bounded function list. **Formalization:** Preserves the empty domain too. -/
theorem finiteSequenceList_length {f : V} (hf : IsFiniteSequence f) :
    (vnat (finiteSequenceList f).length : V) = dom f := by
  obtain ⟨n, hn, hfn⟩ := hf
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  rw [finiteSequenceList_of_domain hfn.2.2, List.length_ofFn, hfn.2.2]

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34, finite-graph bridge.
**Statement:** Every entry in the list of a finite sequence belongs to its
stated value carrier. **Proof:** Each list entry is the value at an actual
domain position. **Formalization:** This verifies the coding's range premise. -/
theorem finiteSequenceList_mem {X f x : V} (hf : f ∈ˢ finiteSequences X)
    (hx : x ∈ finiteSequenceList f) : x ∈ˢ X := by
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hf
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  rw [finiteSequenceList_of_domain hfn.2.1] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact function_value_mem hfn (finiteOrdinal_mem_iff.mpr i.isLt)

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34, finite-graph bridge.
**Statement:** Equal value lists of finite sequences imply equality of
their internal graphs. **Proof:** List lengths identify their domains;
equal entries identify all values, so function extensionality applies.
**Formalization:** Proves faithfulness of the auxiliary list representation. -/
theorem finiteSequenceList_injective {f g : V} (hf : IsFiniteSequence f)
    (hg : IsFiniteSequence g) (he : finiteSequenceList f = finiteSequenceList g) : f = g := by
  obtain ⟨n, hn, hfn⟩ := hf
  obtain ⟨m, hm, hgm⟩ := hg
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  obtain ⟨l, rfl⟩ := mem_omega_iff.mp hm
  rw [finiteSequenceList_of_domain hfn.2.2,
    finiteSequenceList_of_domain hgm.2.2] at he
  have hlen := congrArg List.length he
  simp only [List.length_ofFn] at hlen
  subst l
  apply finiteSequence_ext hfn hgm
  intro i hi
  have hv := congrArg (fun t : List V => t[i]?) he
  simp only [List.getElem?_ofFn, dite_eq_left hi] at hv
  exact Option.some.inj hv

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34, recursive coding.
**Definition:** Code the empty list by zero and a nonempty list by the
successor of the canonical pair code of its head and tail code.
**Rationale:** Zero distinguishes termination; pair injectivity distinguishes
the next value and remaining description.
**Formalization:** This auxiliary recursion is finite; its internal graph
on the finite-sequence carrier is constructed below. -/
noncomputable def naturalListCode : List V → V
  | [] => empty
  | x :: l => vsucc (canonicalGamma (kpair x (naturalListCode l)))

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34.
**Statement:** A finite list of natural ordinals has a natural code.
**Proof:** Natural pairs have natural canonical codes, and successors of
naturals are natural. **Formalization:** Proves the target bound by finite recursion. -/
theorem naturalListCode_mem_omega {l : List V}
    (hl : ∀ x, x ∈ l → x ∈ˢ (omega : V)) : naturalListCode l ∈ˢ (omega : V) := by
  induction l with
  | nil => exact empty_mem_omega
  | cons x l ih =>
    have hx := hl x (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun y hy => hl y (List.mem_cons.mpr (Or.inr hy)))
    apply vsucc_mem_omega
    have hp := canonicalGamma_mem_squareType ordinal_omega (kpair_mem_prod.mpr ⟨hx, ht⟩)
    rwa [canonicalSquareType_omega] at hp

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34.
**Statement:** Natural lists with equal recursive codes are equal.
**Proof:** Nonempty codes are successors; remove the successor, use pairing
injectivity to recover the heads and tail codes, and induct on the tail.
**Formalization:** Every use of canonical pairing is restricted to ordinal pairs. -/
theorem naturalListCode_injective {l k : List V}
    (hl : ∀ x, x ∈ l → x ∈ˢ (omega : V))
    (hk : ∀ x, x ∈ k → x ∈ˢ (omega : V))
    (he : naturalListCode l = naturalListCode k) : l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons y k => exact (vsucc_ne_empty _ he.symm).elim
  | cons x l ih =>
    cases k with
    | nil => exact (vsucc_ne_empty _ he).elim
    | cons y k =>
      have hx := hl x (List.mem_cons.mpr (Or.inl rfl))
      have hy := hk y (List.mem_cons.mpr (Or.inl rfl))
      have hl' : ∀ z, z ∈ l → z ∈ˢ (omega : V) :=
        fun z hz => hl z (List.mem_cons.mpr (Or.inr hz))
      have hk' : ∀ z, z ∈ k → z ∈ˢ (omega : V) :=
        fun z hz => hk z (List.mem_cons.mpr (Or.inr hz))
      have hp := isOrdinalPair_kpair (ordinal_natural hx)
        (ordinal_natural (naturalListCode_mem_omega hl'))
      have hq := isOrdinalPair_kpair (ordinal_natural hy)
        (ordinal_natural (naturalListCode_mem_omega hk'))
      have hu := congrArg sUnion he
      change sUnion (vsucc (canonicalGamma (kpair x (naturalListCode l)))) =
        sUnion (vsucc (canonicalGamma (kpair y (naturalListCode k)))) at hu
      rw [(canonicalGamma_ordinal hp).union_succ,
        (canonicalGamma_ordinal hq).union_succ] at hu
      obtain ⟨hxy, hcodes⟩ := kpair_inj (canonicalGamma_injective hp hq hu)
      have htails := ih hl' hk' hcodes
      rw [hxy, htails]

/-- **Source:** Jech, Chapter 3, Exercises 3.4(i) and 3.6, p. 34.
**Statement:** A carrier injects into its finite-sequence set.
**Proof:** Send an element to the one-entry sequence with that value;
evaluation at zero recovers the element.
**Formalization:** Uses actual length-one function graphs, including when
the original carrier is empty. -/
theorem cardinalLE_finiteSequences (X : V) : CardinalLE X (finiteSequences X) := by
  let F := fun x : V => graph (vnat 1) (fun _ => x)
  refine ⟨graph X F, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    exact mem_finiteSequences.mpr ⟨vnat 1, vnat_mem_omega 1,
      graph_isFunctionFrom (fun _ _ => hx)⟩
  · intro x y _ _ he
    have hv := congrArg (fun f : V => value f empty) he
    have hzero : (empty : V) ∈ˢ vnat 1 := self_mem_vsucc empty
    change value (graph (vnat 1) (fun _ => x)) empty =
      value (graph (vnat 1) (fun _ => y)) empty at hv
    rwa [value_graph_on _ _ hzero, value_graph_on _ _ hzero] at hv

/-- **Source:** Jech, Chapter 3, Exercise 3.4(i), p. 34.
**Statement:** The set of all finite sequences of natural numbers is countable.
**Proof:** Faithful finite lists and recursive pair coding inject the actual
sequence graphs into omega; one-entry sequences inject omega back.
**Formalization:** Cantor–Bernstein supplies an internal bijection, and no
countable union of separately chosen enumerations is used. -/
theorem finiteSequences_omega_countable : CountableSet (finiteSequences (omega : V)) := by
  apply cantor_bernstein
    (show CardinalLE (finiteSequences (omega : V)) omega from ?_)
    (cardinalLE_finiteSequences omega)
  refine ⟨graph (finiteSequences omega) (fun f => naturalListCode (finiteSequenceList f)),
    graph_isInjectionFrom ?_ ?_⟩
  · intro f hf
    exact naturalListCode_mem_omega (fun x hx => finiteSequenceList_mem hf hx)
  · intro f g hf hg he
    have hl := naturalListCode_injective
      (fun x hx => finiteSequenceList_mem hf hx)
      (fun x hx => finiteSequenceList_mem hg hx) he
    obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hf
    obtain ⟨m, hm, hgm⟩ := mem_finiteSequences.mp hg
    exact finiteSequenceList_injective
      ⟨n, hn, ordinal_natural hn, hfn.1, hfn.2.1⟩
      ⟨m, hm, ordinal_natural hm, hgm.1, hgm.2.1⟩ hl

/-- **Source:** Jech, Chapter 3, Exercise 3.4, p. 34.
**Statement:** Finite sequences in any countable set form a countable set.
**Proof:** Transport along one fixed bijection with omega and use the
natural finite-sequence theorem. **Formalization:** All lengths are treated
by the same transported map. -/
theorem finiteSequences_countable {X : V} (hX : CountableSet X) :
    CountableSet (finiteSequences X) :=
  (finiteSequences_congr hX).trans finiteSequences_omega_countable

/-- **Source:** Jech, Chapter 3, Exercise 3.4(ii), p. 34.
**Statement:** The finite subsets of a countable set form a countable set.
**Proof:** Take the range projection from its countable finite-sequence
set, choose least natural preimages for the upper bound, and use singleton
inclusion for the lower bound.
**Formalization:** No enumeration is selected uniformly for all finite subsets. -/
theorem finiteSubsets_countable {X : V} (hX : CountableSet X) :
    CountableSet (finiteSubsets X) :=
  finiteSubsets_equinumerous_of_sequences ordinal_omega hX (finiteSequences_countable hX)

end Jech.Chapter03
