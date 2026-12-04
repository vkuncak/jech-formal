import Jech.Chapter07.DensityCounts
import Jech.Chapter03.CardinalOperations

/-!
# Ordinal initial segment counts

The occupied part of an initial segment is an internal finite subset.
Its cardinal representative is itself a finite ordinal. Inclusion compares
these counts by transporting the inclusion injection to their cardinal
representatives. For the union bound, tag a point by a side containing it
and use the order isomorphism between the tagged sum and ordinal addition.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem finite_initialSegment (A : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    FiniteSet (inter A n) :=
  finiteSet_subset (natural_finiteSet hn) (fun _ h => (mem_inter.mp h).2)

/-- **Source:** Jech, Chapter 7, density-zero ideal, p. 74.
**Definition:** The initial count is the cardinal of the occupied part of the
given finite ordinal. Outside omega the total value is zero.
**Rationale:** The numerator of the density ratio counts the actual subset.
**Formalization:** The count and the bound on its domain are sets in `V`. -/
noncomputable def ordinalInitialCount (A n : V) : V := by
  classical
  exact if h : n ∈ˢ (omega : V) then
    cardinalOf (inter A n) (finiteSet_hasOrdinalCardinality (finite_initialSegment A h))
  else empty

/-- **Source:** Jech, Chapter 7, density numerator, p. 74.
**Statement:** The ordinal count belongs to omega and counts the initial segment intersection.
**Proof:** The subset is finite and its cardinal representative is equinumerous with it.
**Formalization:** The cardinal equality supplies an actual counting bijection. -/
theorem ordinalInitialCount_spec (A : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalInitialCount A n ∈ˢ omega ∧ HasSize (inter A n) (ordinalInitialCount A n) := by
  classical
  unfold ordinalInitialCount
  rw [dite_eq_left hn]
  exact ⟨(finiteSet_iff_cardinalOf_mem_omega _).mp (finite_initialSegment A hn),
    (cardinalOf_equinumerous _).symm⟩

private theorem ordinalInitialCount_eq_of_size {A n k : V} (hn : n ∈ˢ (omega : V))
    (hk : k ∈ˢ (omega : V)) (h : HasSize (inter A n) k) : ordinalInitialCount A n = k := by
  classical
  unfold ordinalInitialCount
  rw [dite_eq_left hn]
  exact cardinalOf_eq_finite_size _ hk h

/-- **Source:** Jech, Chapter 7, density-zero ideal, p. 74.
**Statement:** The previous numerical count names exactly the ordinal count.
**Proof:** Use the previous count's bijection and uniqueness of a finite cardinal.
**Formalization:** This comparison permits the former numeral API to remain available. -/
theorem ordinalInitialCount_vnat (A : V) (n : Nat) :
    ordinalInitialCount A (vnat n) = vnat (initialCount A n) :=
  ordinalInitialCount_eq_of_size (vnat_mem_omega n) (vnat_mem_omega _) (initialCount_hasSize A n)

/-- **Source:** Jech, Chapter 7, zero density of the empty set, p. 74.
**Statement:** The ordinal initial count of the empty set is zero.
**Proof:** The intersection is empty and the empty ordinal counts itself.
**Formalization:** The equality is of internal ordinals. -/
theorem ordinalInitialCount_empty {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalInitialCount empty n = empty := by
  apply ordinalInitialCount_eq_of_size hn empty_mem_omega
  have h : inter (empty : V) n = empty := by
    exact Subset.antisymm (fun x hx => False.elim (not_mem_empty x (mem_inter.mp hx).1)) (empty_subset _)
  rw [h]
  exact EquinumerousSets.refl _

/-- **Source:** Jech, Chapter 7, properness of the density-zero ideal, p. 74.
**Statement:** Every finite initial segment of omega has count equal to its index.
**Proof:** The initial segment is contained in omega and counts itself.
**Formalization:** Reflexivity gives the exact internal bijection. -/
theorem ordinalInitialCount_omega {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalInitialCount omega n = n := by
  apply ordinalInitialCount_eq_of_size hn hn
  have h : inter (omega : V) n = n := by
    apply Subset.antisymm (fun _ hx => (mem_inter.mp hx).2)
    intro x hx
    exact mem_inter.mpr ⟨(ordinal_omega (V := V)).1 n x hn hx, hx⟩
  rw [h]
  exact EquinumerousSets.refl _

/-- **Source:** Jech, Chapter 7, monotonicity of density counts, p. 74.
**Statement:** A subset has an ordinal count contained in that of its superset.
**Proof:** Compose the two finite counting maps with inclusion and compare finite ordinals.
**Formalization:** The count comparison is the inclusion of natural ordinal sets. -/
theorem ordinalInitialCount_mono {A B n : V} (hAB : A ⊆ˢ B) (hn : n ∈ˢ (omega : V)) :
    ordinalInitialCount A n ⊆ˢ ordinalInitialCount B n := by
  have ha := ordinalInitialCount_spec A hn
  have hb := ordinalInitialCount_spec B hn
  apply (natural_cardinalLE_iff_subset ha.1 hb.1).mp
  apply ((show EquinumerousSets _ _ from ha.2).cardinalLE).trans
  apply CardinalLE.trans _ ((show EquinumerousSets _ _ from hb.2).symm.cardinalLE)
  exact cardinalLE_of_subset (fun _ hx => mem_inter.mpr ⟨hAB _ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)

/-- **Source:** Jech, Chapter 7, the density-zero ideal union bound, p. 74.
**Statement:** The initial count of a union is at most the ordinal sum of the counts.
**Proof:** Inject each occupied point into the tagged sum, and transport the
injection along the counting bijections and geometric addition isomorphism.
**Formalization:** The comparison is inclusion of finite ordinals. -/
theorem ordinalInitialCount_union_le (A B : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    ordinalInitialCount (binUnion A B) n ⊆ˢ ordinalAdd (ordinalInitialCount A n) (ordinalInitialCount B n) := by
  classical
  have ha := ordinalInitialCount_spec A hn
  have hb := ordinalInitialCount_spec B hn
  have hu := ordinalInitialCount_spec (binUnion A B) hn
  let l := inter A n
  let r := inter B n
  let F (x : V) := if x ∈ˢ l then sumLeft x else sumRight x
  have hi : CardinalLE (inter (binUnion A B) n) (cardinalSumCarrier l r) := by
    refine ⟨graph _ F, graph_isInjectionFrom ?_ ?_⟩
    · intro x hx
      obtain ⟨hx, hxn⟩ := mem_inter.mp hx
      by_cases hxl : x ∈ˢ l
      · exact mem_cardinalSumCarrier.mpr (Or.inl ⟨x, hxl, ite_eq_left hxl⟩)
      · have hxA : ¬ x ∈ˢ A := fun h => hxl (mem_inter.mpr ⟨h, hxn⟩)
        have hxr : x ∈ˢ r := mem_inter.mpr ⟨(mem_binUnion.mp hx).resolve_left hxA, hxn⟩
        exact mem_cardinalSumCarrier.mpr (Or.inr ⟨x, hxr, ite_eq_right hxl⟩)
    · intro x y _ _ he
      have eval (u : V) : pairSecond (F u) = u := by
        unfold F
        split <;> simp [sumLeft, sumRight, pairSecond_kpair]
      exact (eval x).symm.trans ((congrArg pairSecond he).trans (eval y))
  have hsum := cardinalSum_congr (show EquinumerousSets _ _ from ha.2).symm
    (show EquinumerousSets _ _ from hb.2).symm
  obtain ⟨g, hg⟩ := ordinalAdd_isomorphic_sum (ordinal_natural ha.1) (ordinal_natural hb.1)
  have hgeom : EquinumerousSets (ordinalAdd (ordinalInitialCount A n) (ordinalInitialCount B n))
      (cardinalSumCarrier (ordinalInitialCount A n) (ordinalInitialCount B n)) := ⟨g, hg.1⟩
  apply (natural_cardinalLE_iff_subset hu.1 (ordinalAdd_mem_omega ha.1 hb.1)).mp
  exact (show EquinumerousSets _ _ from hu.2).cardinalLE.trans (hi.trans (hsum.cardinalLE.trans hgeom.symm.cardinalLE))

end Jech.Chapter07
