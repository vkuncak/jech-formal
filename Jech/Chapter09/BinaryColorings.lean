import Jech.Chapter09.PartitionRelations
import Jech.Chapter03.OrdinalSelections
import Jech.Chapter05.ContinuumFunction

/-!
# Least-difference colorings of binary functions

## Lemma 9.3: a negative partition relation

Positive partition theorems depend on the number of colors. If we allow
one color for each coordinate of a binary sequence, a simple construction
prevents even three sequences from being homogeneous.

**Statement.** For every ordinal $\kappa$, color each pair of distinct
functions in $\{0,1\}^{\kappa}$ by the least coordinate at which they
differ. No three distinct functions have all three pair colors equal.
Consequently, for cardinal $\kappa$,

$$2^\kappa\not\longrightarrow(\omega)^2_\kappa.$$

The slash in the arrow is essential: this is a failure of the partition
relation. The actual coloring is first constructed on the function carrier,
then transported to its canonical cardinal representative.

<details class="proof" markdown="1">
<summary>Proof</summary>

Distinct functions with the same exact domain differ somewhere; otherwise
function extensionality would identify their graphs. The ordinal order
therefore gives a unique least differing coordinate.

Suppose three pair colors all equal $\xi$. At that coordinate the three
function values would have to be pairwise different. But each is either
zero or one, so at least two agree. This contradiction rules out every
three-point homogeneous set and hence every infinite one.

The coloring must be defined on an *unordered* two-element subset,
without choosing which function is written first. We use the least
coordinate at which some two members of that subset differ. For a pair
$\{f,g\}$ this is exactly the least difference of $f$ and $g$, making
symmetry explicit.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, least differing coordinate in Lemmas 9.3–9.5, p.110.
**Definition:** The first difference is the least domain coordinate at which two evaluations are unequal.
**Rationale:** Ordinal order makes this choice unique whenever the functions differ.
**Formalization:** The ambient ordinalLeast totalization is used only under its proved existence specification. -/
noncomputable def firstDifference (a f g : V) : V :=
  ordinalLeast a (fun i => value f i ≠ value g i)

/-- **Source:** Jech, Chapter 9, existence of the coordinate used in Lemma 9.3, p.110.
**Statement:** Distinct functions with the same exact ordinal domain have a least differing coordinate.
**Proof:** Failure of any difference would imply graph equality by function extensionality; ordinal leastness then applies.
**Formalization:** Codomains may be arbitrary; only exact functionality and domain are used. -/
theorem firstDifference_spec {a B C f g : V} (ha : IsOrdinal a)
    (hf : IsFunctionFrom f a B) (hg : IsFunctionFrom g a C) (hne : f ≠ g) :
    firstDifference a f g ∈ˢ a ∧
      value f (firstDifference a f g) ≠ value g (firstDifference a f g) ∧
      ∀ i, i ∈ˢ a → value f i ≠ value g i → i = firstDifference a f g ∨ firstDifference a f g ∈ˢ i := by
  have hex : ∃ i, i ∈ˢ a ∧ value f i ≠ value g i := by
    classical
    apply Classical.byContradiction
    intro hnone
    apply hne
    apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
    intro i hi
    exact Classical.byContradiction (fun he => hnone ⟨i, hf.2.1 ▸ hi, he⟩)
  exact ordinalLeast_spec ha _ hex

/-- **Source:** Jech, Chapter 9, initial agreement before the first difference, p.110.
**Statement:** The two functions agree at every coordinate before their first difference.
**Proof:** An earlier disagreement contradicts the leastness specification in the ordinal order.
**Formalization:** The strict bound is actual ordinal membership. -/
theorem firstDifference_agreement {a B C f g i : V} (ha : IsOrdinal a)
    (hf : IsFunctionFrom f a B) (hg : IsFunctionFrom g a C) (hne : f ≠ g)
    (hi : i ∈ˢ firstDifference a f g) : value f i = value g i := by
  have hs := firstDifference_spec ha hf hg hne
  have hia := ha.transitive (firstDifference a f g) i hs.1 hi
  classical
  apply Classical.byContradiction
  intro he
  rcases hs.2.2 i hia he with hie | hdi
  · exact (ha.mem hs.1).not_mem_self (hie ▸ hi)
  · exact (ha.mem hs.1).mem_asymm hi hdi

/-- **Source:** Jech, Chapter 9, unordered pairs in the least-difference coloring, p.110.
**Statement:** Interchanging the two functions does not change their first difference.
**Proof:** The predicates asserting unequal values are equivalent coordinate by coordinate.
**Formalization:** This equality also holds for the totalized unsuccessful cases. -/
theorem firstDifference_symm (a f g : V) : firstDifference a f g = firstDifference a g f := by
  have hp : (fun i => value f i ≠ value g i) = (fun i => value g i ≠ value f i) :=
    funext (fun _ => propext ne_comm)
  unfold firstDifference
  rw [hp]

/-- **Source:** Jech, Chapter 9, the unordered coloring of Lemma 9.3, p.110.
**Definition:** The first disagreement of a finite family is the least coordinate where two of its members have unequal values.
**Rationale:** This defines the pair color without ordering or selecting the members of the pair.
**Formalization:** The predicate is bounded by the actual family X and the actual ordinal a. -/
noncomputable def pairDifference (a X : V) : V :=
  ordinalLeast a (fun i => ∃ f, f ∈ˢ X ∧ ∃ g, g ∈ˢ X ∧ value f i ≠ value g i)

/-- **Source:** Jech, Chapter 9, pairwise formula in Lemma 9.3, p.110.
**Statement:** The unordered pair color is the first difference of its two displayed members.
**Proof:** Any two members of the unordered pair are among those displayed members, so a disagreement exists exactly when their values differ.
**Formalization:** No distinctness assumption is needed for this identity of totalized definitions. -/
theorem pairDifference_upair (a f g : V) :
    pairDifference a (upair f g) = firstDifference a f g := by
  have hp : (fun i => ∃ p, p ∈ˢ upair f g ∧ ∃ q, q ∈ˢ upair f g ∧ value p i ≠ value q i) =
      (fun i => value f i ≠ value g i) := by
    apply funext
    intro i
    apply propext
    constructor
    · rintro ⟨p, hp, q, hq, hne⟩
      rcases mem_upair.mp hp with he | he <;> rcases mem_upair.mp hq with hq | hq
      · exact (hne (by rw [he, hq])).elim
      · simpa only [he, hq] using hne
      · exact (by simpa only [he, hq] using hne : value g i ≠ value f i).symm
      · exact (hne (by rw [he, hq])).elim
    · intro hne
      exact ⟨f, mem_upair.mpr (Or.inl rfl), g, mem_upair.mpr (Or.inr rfl), hne⟩
  unfold pairDifference firstDifference
  rw [hp]

/-- **Source:** Jech, Chapter 9, Lemma 9.3, p.110.
**Definition:** The binary least-difference coloring assigns its canonical coordinate to every two-element set of binary functions.
**Rationale:** At one coordinate only two values are available, which obstructs a monochromatic triangle.
**Formalization:** The coloring is an actual graph on the actual two-subset family of the internal function space. -/
noncomputable def firstDifferenceColoring (a : V) : V :=
  graph (subsetsOfSize (functionSet a (vsucc (vsucc empty))) (vsucc (vsucc empty))) (pairDifference a)

/-- **Source:** Jech, Chapter 9, typing of the coloring in Lemma 9.3, p.110.
**Statement:** The first-difference graph colors pairs of binary a-functions by members of a.
**Proof:** Represent a two-element subset by two distinct functions and apply the least-difference specification.
**Formalization:** The empty ordinal boundary is included: its one-point function carrier has no pairs. -/
theorem firstDifferenceColoring_isColoring {a : V} (ha : IsOrdinal a) :
    IsColoring (firstDifferenceColoring a) (functionSet a (vsucc (vsucc empty))) (vsucc (vsucc empty)) a := by
  apply graph_isFunctionFrom
  intro X hX
  obtain ⟨f, hf, g, hg, hfg, rfl⟩ := mem_subsetsOfSize_two.mp hX
  rw [pairDifference_upair]
  exact (firstDifference_spec ha (mem_functionSet.mp hf) (mem_functionSet.mp hg) hfg).1

/-- **Source:** Jech, Chapter 9, pair evaluation in Lemma 9.3, p.110.
**Statement:** On the unordered pair of two distinct binary functions, the coloring value is their first differing coordinate.
**Proof:** Evaluate the graph and apply the unordered-pair identity.
**Formalization:** Membership in the binary function carrier is explicit for both inputs. -/
theorem value_firstDifferenceColoring {a f g : V}
    (hf : f ∈ˢ functionSet a (vsucc (vsucc empty))) (hg : g ∈ˢ functionSet a (vsucc (vsucc empty))) (hfg : f ≠ g) :
    value (firstDifferenceColoring a) (upair f g) = firstDifference a f g := by
  unfold firstDifferenceColoring
  rw [value_graph_on _ _ (mem_subsetsOfSize_two.mpr ⟨f, hf, g, hg, hfg, rfl⟩)]
  exact pairDifference_upair a f g

private theorem three_binary_values {x y z : V} (hx : x ∈ˢ (vsucc (vsucc empty) : V))
    (hy : y ∈ˢ (vsucc (vsucc empty) : V)) (hz : z ∈ˢ (vsucc (vsucc empty) : V)) :
    x = y ∨ x = z ∨ y = z := by
  rcases mem_two_iff.mp hx with rfl | rfl <;>
    rcases mem_two_iff.mp hy with rfl | rfl <;>
    rcases mem_two_iff.mp hz with rfl | rfl <;> simp

/-- **Source:** Jech, Chapter 9, the stronger conclusion in the proof of Lemma 9.3, p.110.
**Statement:** Three distinct binary functions cannot have the same color on all three of their pairs.
**Proof:** At a shared pair color their three values would be pairwise unequal, contradicting that only zero and one are available.
**Formalization:** This is the actual internal graph coloring, not an external replacement relation. -/
theorem firstDifferenceColoring_no_triangle {a f g h : V} (ha : IsOrdinal a)
    (hf : f ∈ˢ functionSet a (vsucc (vsucc empty))) (hg : g ∈ˢ functionSet a (vsucc (vsucc empty)))
    (hh : h ∈ˢ functionSet a (vsucc (vsucc empty))) (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    ¬ (value (firstDifferenceColoring a) (upair f g) =
        value (firstDifferenceColoring a) (upair f h) ∧
      value (firstDifferenceColoring a) (upair f g) =
        value (firstDifferenceColoring a) (upair g h)) := by
  intro he
  rw [value_firstDifferenceColoring hf hg hfg,
    value_firstDifferenceColoring hf hh hfh, value_firstDifferenceColoring hg hh hgh] at he
  have hfgs := firstDifference_spec ha (mem_functionSet.mp hf) (mem_functionSet.mp hg) hfg
  have hfhs := firstDifference_spec ha (mem_functionSet.mp hf) (mem_functionSet.mp hh) hfh
  have hghs := firstDifference_spec ha (mem_functionSet.mp hg) (mem_functionSet.mp hh) hgh
  have hfhne : value f (firstDifference a f g) ≠ value h (firstDifference a f g) := he.1.symm ▸ hfhs.2.1
  have hghne : value g (firstDifference a f g) ≠ value h (firstDifference a f g) := he.2.symm ▸ hghs.2.1
  rcases three_binary_values
    (function_value_mem (mem_functionSet.mp hf) hfgs.1)
    (function_value_mem (mem_functionSet.mp hg) hfgs.1)
    (function_value_mem (mem_functionSet.mp hh) hfgs.1) with hEq | hEq | hEq
  · exact hfgs.2.1 hEq
  · exact hfhne hEq
  · exact hghne hEq

private theorem infinite_has_point {A : V} (hA : InfiniteSet A) : ∃ x, x ∈ˢ A := by
  apply nonempty_iff_ne_empty.mpr
  intro he
  exact hA (he.symm ▸ empty_finiteSet)

/-- **Source:** Jech, Chapter 9, absence of infinite homogeneous sets in Lemma 9.3, p.110.
**Statement:** No infinite subset of the binary function carrier is homogeneous for the first-difference coloring.
**Proof:** Choose three distinct members by removing one and then two points, and contradict the triangle obstruction.
**Formalization:** Only finitely many individual witnesses are used; no Choice principle is needed. -/
theorem firstDifferenceColoring_no_infinite {a H : V} (ha : IsOrdinal a)
    (hH : H ⊆ˢ functionSet a (vsucc (vsucc empty))) (hinf : InfiniteSet H) :
    ¬ IsHomogeneousOn (firstDifferenceColoring a) H (vsucc (vsucc empty)) := by
  intro hhom
  obtain ⟨f, hf⟩ := infinite_has_point hinf
  obtain ⟨g, hg⟩ := infinite_has_point (infinite_diff_finite hinf (finiteSet_singleton f))
  have hgH := (mem_diff.mp hg).1
  have hfg : f ≠ g := fun he => (mem_diff.mp hg).2 (mem_sing.mpr he.symm)
  have hpair : FiniteSet (upair f g) := ⟨(vsucc (vsucc empty)), (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)), hasSize_upair hfg⟩
  obtain ⟨h, hh⟩ := infinite_has_point (infinite_diff_finite hinf hpair)
  have hhH := (mem_diff.mp hh).1
  have hfh : f ≠ h := fun he => (mem_diff.mp hh).2 (mem_upair.mpr (Or.inl he.symm))
  have hgh : g ≠ h := fun he => (mem_diff.mp hh).2 (mem_upair.mpr (Or.inr he.symm))
  have hfgH := mem_subsetsOfSize_two.mpr ⟨f, hf, g, hgH, hfg, rfl⟩
  have hfhH := mem_subsetsOfSize_two.mpr ⟨f, hf, h, hhH, hfh, rfl⟩
  have hghH := mem_subsetsOfSize_two.mpr ⟨g, hgH, h, hhH, hgh, rfl⟩
  exact firstDifferenceColoring_no_triangle ha (hH f hf) (hH g hgH) (hH h hhH) hfg hfh hgh
    ⟨hhom _ hfgH _ hfhH, hhom _ hfgH _ hghH⟩

/-- **Source:** Jech, Chapter 9, Lemma 9.3 on the concrete binary function carrier, p.110.
**Statement:** Binary a-functions fail the pair partition relation with a colors and a countably infinite target.
**Proof:** The first-difference coloring has no infinite homogeneous subset.
**Formalization:** This stronger carrier theorem assumes only that a is an ordinal. -/
theorem not_partitionRelation_binary_functions {a : V} (ha : IsOrdinal a) :
    ¬ PartitionRelation (functionSet a (vsucc (vsucc empty))) omega (vsucc (vsucc empty)) a := by
  intro h
  obtain ⟨H, hH, hCountable, hhom⟩ := h (firstDifferenceColoring a) (firstDifferenceColoring_isColoring ha)
  exact firstDifferenceColoring_no_infinite ha hH
    (show CountableSet H from hCountable).infinite hhom

/-- **Source:** Jech, Chapter 9, Lemma 9.3, p.110.
**Statement:** The cardinal binary power at k fails the pair relation with k colors and target omega.
**Proof:** Transfer the supposed relation from the cardinal representative to the actual binary function set, contradicting its explicit coloring.
**Formalization:** AC is explicit only through the canonical cardinality representative; the countercoloring itself is choice-free. -/
theorem negative_binary_partition (hAC : AxiomOfChoice V) {k : V} (hk : IsOrdinal k) :
    ¬ PartitionRelation (continuum hAC k) omega (vsucc (vsucc empty)) k := by
  intro h
  have he : EquinumerousSets (functionSet k (vsucc (vsucc empty))) (continuum hAC k) :=
    cardinality_equinumerous hAC _
  exact not_partitionRelation_binary_functions hk
    ((partitionRelation_congr_source he).mpr h)

/-!
## Lexicographic order

The same least difference gives an order on the binary function carrier.
Compare $f$ and $g$ at their first differing coordinate: the function
with value zero is smaller than the one with value one. All earlier
coordinates agree. This is the familiar dictionary order, extended to
an ordinal-length list of positions.

<details class="proof" markdown="1">
<summary>Why this is a linear order</summary>

Irreflexivity follows because one function cannot be both zero and one
at the first difference. For transitivity, compare the two first-difference
coordinates. If the first comes earlier, it decides the comparison of
the outside functions; if the second comes earlier, it does so instead.
Equality of the coordinates is impossible, since the middle function
would need both binary values there. Finally, two unequal graphs have
a least difference, and its unequal binary values determine one of the
two possible directions.

</details>
-/

/-- **Source:** Jech, Chapter 9, lexicographic ordering before Lemma 9.5, p.110.
**Definition:** The first unequal coordinate has value zero in the smaller function and one in the larger.
**Rationale:** The preceding agreement condition realizes dictionary order on ordinal-indexed binary functions.
**Formalization:** This predicate is restricted to the actual function carrier by the linear-order theorem. -/
def BinaryLexLT (a f g : V) : Prop :=
  ∃ i, i ∈ˢ a ∧ (∀ j, j ∈ˢ i → value f j = value g j) ∧
    value f i = empty ∧ value g i = vsucc empty

/-- **Source:** Jech, Chapter 9, lexicographic carrier order used in Lemma 9.5, p.110.
**Statement:** Lexicographic comparison is a strict linear order on the actual binary functions with ordinal domain a.
**Proof:** The earlier of two comparison coordinates decides transitivity, and the first-difference theorem supplies trichotomy.
**Formalization:** All order laws are carrier-restricted and the carrier remains the internal functionSet. -/
theorem binaryLex_linearOrder {a : V} (ha : IsOrdinal a) :
    IsLinearOrderOn (BinaryLexLT a) (functionSet a (vsucc (vsucc empty))) where
  irrefl _ := by
    rintro ⟨i, _, _, hzero, hone⟩
    exact natural_ne_vsucc empty_mem_omega (hzero.symm.trans hone)
  trans _ _ _ hfg hgh := by
    obtain ⟨i, hi, hfirst, hfi, hgi⟩ := hfg
    obtain ⟨j, hj, hsecond, hgj, hhj⟩ := hgh
    rcases (ha.mem hi).trichotomy (ha.mem hj) with hij | he | hji
    · refine ⟨i, hi, ?_, hfi, ?_⟩
      · intro l hl
        exact (hfirst l hl).trans (hsecond l ((ha.mem hj).transitive i l hij hl))
      · exact (hsecond i hij).symm.trans hgi
    · exact (natural_ne_vsucc empty_mem_omega
        ((hgj.symm.trans (congrArg (value _) he.symm)).trans hgi)).elim
    · refine ⟨j, hj, ?_, ?_, hhj⟩
      · intro l hl
        exact (hfirst l ((ha.mem hi).transitive j l hji hl)).trans (hsecond l hl)
      · exact (hfirst j hji).trans hgj
  trichotomy {f g} hf hg := by
    classical
    by_cases he : f = g
    · exact Or.inr (Or.inl he)
    · have hs := firstDifference_spec ha (mem_functionSet.mp hf) (mem_functionSet.mp hg) he
      have hbefore : ∀ j, j ∈ˢ firstDifference a f g → value f j = value g j :=
        fun _ hj => firstDifference_agreement ha (mem_functionSet.mp hf) (mem_functionSet.mp hg) he hj
      rcases mem_two_iff.mp (function_value_mem (mem_functionSet.mp hf) hs.1) with hf0 | hf1 <;>
        rcases mem_two_iff.mp (function_value_mem (mem_functionSet.mp hg) hs.1) with hg0 | hg1
      · exact (hs.2.1 (hf0.trans hg0.symm)).elim
      · exact Or.inl ⟨_, hs.1, fun j hj => hbefore j hj, hf0, hg1⟩
      · exact Or.inr (Or.inr ⟨_, hs.1, fun j hj => (hbefore j hj).symm, hg0, hf1⟩)
      · exact (hs.2.1 (hf1.trans hg1.symm)).elim

end Jech.Chapter09
