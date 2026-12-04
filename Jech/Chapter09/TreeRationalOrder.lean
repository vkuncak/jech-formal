import Jech.Chapter04.RealOrdinalPolish
import Jech.Chapter04.RationalOrdinalOrderBridge

/-!
# Rational comparisons for the Aronszajn construction

The tree uses the reduced ordinal fractions. Its comparison is total,
including for a proposed sequence that has yet to be shown to have
rational values. The corresponding real labels are principal cuts of
the same rational order.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the rational-sequence construction in Theorem 9.16, pp.116–117.
**Definition:** Compare two sets as ordinal rationals, reading a malformed code as zero.
**Rationale:** Comparison remains defined when stating the gap predicate on an arbitrary graph.
**Formalization:** Totalization uses the internal rational carrier. -/
noncomputable def TreeRationalLT (p q : V) : Prop :=
  RationalOrdinalLT (rationalOrdinalCodeOrZero p) (rationalOrdinalCodeOrZero q)

/-- **Source:** Jech, Chapter 9, the rational order in Theorem 9.16, pp.116–117.
**Statement:** This total comparison agrees with the earlier rational comparison.
**Proof:** Both read the same reduced fraction or use the same zero fallback.
**Formalization:** The comparison holds even outside the rational carrier. -/
theorem treeRationalLT_iff_legacy {p q : V} : TreeRationalLT p q ↔ RationalLT p q :=
  rationalLT_iff_ordinalCodeOrZero.symm

/-- **Source:** Jech, Chapter 9, the rational order in Theorem 9.16, pp.116–117.
**Statement:** Comparison on reduced fractions is exactly the ordinal comparison.
**Proof:** The two carrier tests return the original inputs.
**Formalization:** This is a comparison between native order predicates. -/
theorem treeRationalLT_iff {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) (hq : q ∈ˢ rationalOrdinalSet) :
    TreeRationalLT p q ↔ RationalOrdinalLT p q := by
  classical
  rw [TreeRationalLT, rationalOrdinalCodeOrZero, ite_eq_left hp, rationalOrdinalCodeOrZero, ite_eq_left hq]

/-- **Source:** Jech, Chapter 9, rational bounds in Theorem 9.16, pp.116–117.
**Statement:** Totalized rational comparison is transitive on arbitrary sets.
**Proof:** All three totalized codes are reduced fractions.
**Formalization:** This applies before graph typing is known. -/
theorem treeRationalLT_trans {p q r : V} (hpq : TreeRationalLT p q) (hqr : TreeRationalLT q r) :
    TreeRationalLT p r :=
  rationalOrdinalLT_linearOrder.trans (rationalOrdinalCodeOrZero_mem p)
    (rationalOrdinalCodeOrZero_mem q) (rationalOrdinalCodeOrZero_mem r) hpq hqr

/-- **Source:** Jech, Chapter 9, rational bounds in Theorem 9.16, pp.116–117.
**Statement:** Totalized rational comparison is irreflexive on arbitrary sets.
**Proof:** Each totalized code is a reduced fraction.
**Formalization:** This applies before graph typing is known. -/
theorem treeRationalLT_irrefl (p : V) : ¬ TreeRationalLT p p :=
  rationalOrdinalLT_linearOrder.irrefl (rationalOrdinalCodeOrZero_mem p)

/-- **Source:** Jech, Chapter 9, rational bounds in Theorem 9.16, pp.116–117.
**Statement:** The tree comparison is linear on the reduced rational carrier.
**Proof:** Apply the ordinal trichotomy and carry each alternative across the typed comparison.
**Formalization:** The carrier is the set of reduced ordinal fractions. -/
theorem treeRationalLinearOrder : IsLinearOrderOn TreeRationalLT (rationalOrdinalSet : V) where
  irrefl := fun _ => treeRationalLT_irrefl _
  trans := fun _ _ _ => treeRationalLT_trans
  trichotomy := by
    intro p q hp hq
    rcases rationalOrdinalLT_linearOrder.trichotomy hp hq with h | h | h
    · exact Or.inl ((treeRationalLT_iff hp hq).mpr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((treeRationalLT_iff hq hp).mpr h))

/-- **Source:** Jech, Chapter 9, rational extension bounds in Theorem 9.16, pp.116–117.
**Statement:** Two ordered rational bounds admit an intermediate rational.
**Proof:** Use native density of the reduced ordinal fractions.
**Formalization:** The intermediate point is an internal fraction. -/
theorem treeRational_between {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ rationalOrdinalSet) (hpq : TreeRationalLT p q) :
    ∃ r, r ∈ˢ rationalOrdinalSet ∧ TreeRationalLT p r ∧ TreeRationalLT r q := by
  obtain ⟨r, hr, hpr, hrq⟩ :=
    rationalOrdinalDenseOrder.between hp hq ((treeRationalLT_iff hp hq).mp hpq)
  exact ⟨r, hr, (treeRationalLT_iff hp hr).mpr hpr, (treeRationalLT_iff hr hq).mpr hrq⟩

/-- **Source:** Jech, Chapter 9, rational extension bounds in Theorem 9.16, pp.116–117.
**Statement:** Every reduced rational has a larger reduced rational.
**Proof:** Apply absence of upper endpoints in the ordinal rational order.
**Formalization:** The witness lies in the native rational carrier. -/
theorem treeRational_above {p : V} (hp : p ∈ˢ (rationalOrdinalSet : V)) :
    ∃ q, q ∈ˢ rationalOrdinalSet ∧ TreeRationalLT p q := by
  obtain ⟨q, hq, hlt⟩ := rationalOrdinalNoEndpoints.above p hp
  exact ⟨q, hq, (treeRationalLT_iff hp hq).mpr hlt⟩

/-- **Source:** Jech, Chapter 9, countability of the rational carrier in Theorem 9.16, pp.116–117.
**Statement:** The reduced ordinal rational carrier is countable.
**Proof:** It injects into omega, while the strictly decreasing dyadic weights give an injection back.
**Formalization:** Cantor–Bernstein gives a bijection of the internal carriers. -/
theorem treeRational_countable : CountableSet (rationalOrdinalSet : V) := by
  apply cantor_bernstein (rationalOrdinalSet_atMostCountable (V := V)).cardinalLE
  refine ⟨graph omega dyadicOrdinalWeight, graph_isInjectionFrom (fun _ => dyadicOrdinalWeight_mem) ?_⟩
  intro i j hi hj he
  rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | hij | hji
  · have h := dyadicOrdinalWeight_strict hi hj hij
    rw [he] at h
    exact (rationalOrdinalLT_linearOrder.irrefl (dyadicOrdinalWeight_mem hj) h).elim
  · exact hij
  · have h := dyadicOrdinalWeight_strict hj hi hji
    rw [he] at h
    exact (rationalOrdinalLT_linearOrder.irrefl (dyadicOrdinalWeight_mem hj) h).elim

/-- **Source:** Jech, Chapter 9, real labels in Exercise 9.8, p.122.
**Statement:** Rational comparison agrees with proper inclusion of their principal cuts.
**Proof:** Use the principal-cut order equivalence on the ordinal rational carrier.
**Formalization:** The target cuts live in the corresponding ordinal real field. -/
theorem treeRationalReal_lt_iff {p q : V} (hp : p ∈ˢ (rationalOrdinalSet : V))
    (hq : q ∈ˢ rationalOrdinalSet) :
    CutLT (rationalOrdinalReal p) (rationalOrdinalReal q) ↔ TreeRationalLT p q :=
  (principalCut_order_iff rationalOrdinalLT_linearOrder hp hq).symm.trans (treeRationalLT_iff hp hq).symm

/-- **Source:** Jech, Chapter 9, real supremum bounds in Theorem 9.16, pp.116–117.
**Statement:** The principal ordinal rational cuts form a dense subset of the ordinal real carrier.
**Proof:** The underlying ordinal rational order is dense and has no endpoints.
**Formalization:** The dense set is the internal image of the reduced rational carrier. -/
theorem treeRationalRealImage_dense :
    IsDenseSubset CutLT (realOrdinalSet : V) (image rationalOrdinalReal rationalOrdinalSet) :=
  principalCutImage_dense rationalOrdinalDenseOrder rationalOrdinalNoEndpoints

end Jech.Chapter09
