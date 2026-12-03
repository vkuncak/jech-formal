import Jech.Chapter07.BooleanAtoms

/-!
# Finite Boolean algebras are power-set algebras

## Exercise 7.21 — Representation by the atoms

**Statement.** Prove that every finite Boolean algebra is atomic.
If its atoms form the set $A=\{a_1,\ldots,a_n\}$, prove that
the algebra is isomorphic to $\mathcal P(A)$ and consequently
has $2^n$ elements.

The representation sends an element to the set of atoms below
it. Atomicity makes this map injective: a positive difference
between two elements would contain an atom detecting the
difference. To obtain every subset of the atom set, take the
sum of those atoms. No extra atom can enter that sum, because
each different atom is disjoint from every summand and finite
meet distributes over the sum.

The argument in fact represents every **complete atomic**
Boolean algebra as the power set of its atom carrier. The finite
case follows because finite algebras are complete and each
nonempty finite collection of positive elements has a minimal
member. We prove that finite minimality directly by induction;
no infinite descending-chain principle or Choice is used.

<details class="proof" markdown="1">
<summary>Solution to Exercise 7.21</summary>

In any finite nonempty family, start with a minimal member of
the old family when adjoining one new element. If the new
element lies below that member, it is minimal in the enlarged
family; otherwise retain the old minimal member. Applied to
the positive elements below a given positive $u$, this yields
an atom below $u$. Every subset of a finite algebra is finite,
so the already proved finite sum and product construction gives
completeness.

For a complete atomic algebra, the atoms-below map preserves
and reflects comparison by density of the atom family. If
$S$ is any set of atoms, its sum has precisely $S$ as the
atoms below it. Certainly it contains every member of $S$.
If a further atom $a$ lay below the sum, every meet of $a$
with a summand would be zero. Distributing that meet through
the sum would give $a=0$, a contradiction. Thus the map is
onto the actual power set. Its actual graph is an order
bijection, and therefore a Boolean isomorphism.

Finally, characteristic functions identify the power set of
the atoms with the binary-valued functions on that set.
An internal bijection between the atoms and the natural number
$n$ transfers this function space to $2^n$. This proves the
cardinality conclusion through actual internal bijections.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, finite minimality in Exercise 7.21, p.87.
**Statement:** Every nonempty finite carrier family has a member minimal in the Boolean order.
**Proof:** Induct by adjoining one element, replacing the old minimum exactly when the new element lies below it.
**Formalization:** Uses internal FiniteSet induction and the verified partial-order laws; no Choice is needed. -/
theorem finite_boolean_family_minimal
    (hB : IsBooleanAlgebraOn B zero one join meet neg) {F : V}
    (hfin : FiniteSet F) (hF : F ⊆ˢ B) (hne : F ≠ empty) :
    ∃ a, a ∈ˢ F ∧ ∀ x, x ∈ˢ F → BooleanLE zero meet neg x a → x = a := by
  classical
  apply finiteSet_induction (fun F => F ⊆ˢ B → F ≠ empty →
    ∃ a, a ∈ˢ F ∧ ∀ x, x ∈ˢ F → BooleanLE zero meet neg x a → x = a)
    ?_ ?_ hfin hF hne
  · intro _ hh
    exact (hh rfl).elim
  · intro S b _ ih hSB _
    have hS : S ⊆ˢ B := fun x hx => hSB x (mem_binUnion.mpr (Or.inl hx))
    have hb := hSB b (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    by_cases he : S = empty
    · refine ⟨b, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), ?_⟩
      intro x hx _
      rcases mem_binUnion.mp hx with hx | hx
      · exact (not_mem_empty x (he ▸ hx)).elim
      · exact mem_sing.mp hx
    obtain ⟨a, ha, hmin⟩ := ih hS he
    have haB := hS a ha
    by_cases hba : BooleanLE zero meet neg b a
    · refine ⟨b, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), ?_⟩
      intro x hx hxb
      rcases mem_binUnion.mp hx with hx | hx
      · have hxa := hmin x hx (hB.le_trans (hS x hx) hb haB hxb hba)
        have hab : BooleanLE zero meet neg a b := hxa ▸ hxb
        exact hxa.trans (hB.le_antisymm haB hb hab hba)
      · exact mem_sing.mp hx
    · refine ⟨a, mem_binUnion.mpr (Or.inl ha), ?_⟩
      intro x hx hxa
      rcases mem_binUnion.mp hx with hx | hx
      · exact hmin x hx hxa
      · exact (hba ((mem_sing.mp hx) ▸ hxa)).elim

/-- **Source:** Jech, Chapter 7, every finite Boolean algebra is atomic, Exercise 7.21, p.87.
**Statement:** Each positive element of a finite Boolean algebra has an atom below it.
**Proof:** Take a minimal member of its finite nonempty family of positive subelements.
**Formalization:** The minimality theorem is applied to an actual separated family in B. -/
theorem finiteBooleanAlgebra_atomic (hfin : FiniteSet B) : IsAtomicBooleanAlgebra hB := by
  intro u hu hune
  let F := sep B (fun x => x ≠ zero ∧ BooleanLE zero meet neg x u)
  have huF : u ∈ˢ F := mem_sep.mpr ⟨hu, hune, hB.le_refl hu⟩
  have hFne : F ≠ empty := fun he => not_mem_empty u (he ▸ huF)
  obtain ⟨a, ha, hmin⟩ := finite_boolean_family_minimal hB
    (finiteSet_subset hfin (show F ⊆ˢ B from sep_subset)) sep_subset hFne
  have hh := mem_sep.mp ha
  refine ⟨a, ⟨hh.1, hh.2.1, ?_⟩, hh.2.2⟩
  intro x hx hxne hxa
  exact hmin x (mem_sep.mpr ⟨hx, hxne, hB.le_trans hx hh.1 hu hxa hh.2.2⟩) hxa

/-- **Source:** Jech, Chapter 7, completeness of a finite algebra in Exercise 7.21, p.87.
**Statement:** Every finite Boolean algebra is complete.
**Proof:** Each subfamily is finite and therefore has the already constructed finite bounds.
**Formalization:** Uses internal subset finiteness rather than an external finite carrier. -/
theorem finiteBooleanAlgebra_complete (hfin : FiniteSet B) : IsCompleteBooleanAlgebra hB :=
  fun _ hF => finite_boolean_bounds hB (finiteSet_subset hfin hF) hF

/-- **Source:** Jech, Chapter 7, a sum of atoms has exactly its prescribed atoms, Exercise 7.21, p.87.
**Statement:** If S is a family of atoms and a is its supremum, the atoms below a are exactly S.
**Proof:** Every summand lies below a; a different atom is disjoint from all summands,
so distribution would make it zero if it lay below the sum.
**Formalization:** Applies to any existing sum and does not assume atomicity of the whole algebra. -/
theorem booleanAtomsBelow_supremum {S a : V} (hS : S ⊆ˢ booleanAtoms hB)
    (hs : IsBooleanSupremum hB S a) : booleanAtomsBelow hB a = S := by
  classical
  apply Subset.antisymm
  · intro b hb
    have hh := mem_sep.mp hb
    have hbAtom := mem_booleanAtoms.mp hh.1
    apply Classical.byContradiction
    intro hn
    have ht := hs.meet_left hbAtom.1
    have hmeet : meet b a = b := (hB.le_iff_meet_eq hbAtom.1 hs.2.1).mp hh.2
    have hle : BooleanLE zero meet neg (meet b a) zero := by
      apply ht.2.2.2 zero hB.zero_mem
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      have hxAtom := mem_booleanAtoms.mp (hS x hx)
      have he := hbAtom.disjoint hxAtom (fun he => hn (he.symm ▸ hx))
      rw [he]
      exact hB.le_refl hB.zero_mem
    rw [hmeet] at hle
    exact hbAtom.2.1 ((hB.le_zero_iff hbAtom.1).mp hle)
  · intro b hb
    exact mem_sep.mpr ⟨hS b hb, hs.2.2.1 b hb⟩

/-- **Source:** Jech, Chapter 7, the atomic representation graph, Exercise 7.21, p.87.
**Definition:** The actual graph sending each element to its set of atoms below it.
**Rationale:** Represents an element by the indivisible pieces it contains.
**Formalization:** Replacement gives the graph on the actual Boolean carrier. -/
noncomputable def booleanAtomMap (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  graph B (booleanAtomsBelow hB)

/-- **Source:** Jech, Chapter 7, values of the atom representation, Exercise 7.21, p.87.
**Statement:** On a carrier member the representation graph evaluates to its atoms-below set.
**Proof:** Evaluate the defining graph.
**Formalization:** Retains actual domain membership. -/
theorem booleanAtomMap_value {x : V} (hx : x ∈ˢ B) :
    value (booleanAtomMap hB) x = booleanAtomsBelow hB x := value_graph_on _ _ hx

/-- **Source:** Jech, Chapter 7, atomic representation underlying Exercise 7.21, p.87.
**Statement:** In a complete atomic algebra, the atom graph is a bijection onto the power set of its atom carrier.
**Proof:** Density detects distinct source elements; summing an arbitrary atom subfamily supplies its exact preimage.
**Formalization:** The inverse existence uses actual sums and actual internal subsets, with no Choice. -/
theorem booleanAtomMap_bijective (ha : IsAtomicBooleanAlgebra hB)
    (hc : IsCompleteBooleanAlgebra hB) :
    IsBijectionFrom (booleanAtomMap hB) B (power (booleanAtoms hB)) := by
  apply graph_isBijectionFrom
  · intro _ _
    exact mem_power.mpr sep_subset
  · intro x y hx hy he
    apply hB.le_antisymm hx hy
    · apply (ha.atomsBelow_subset_iff hx hy).mp
      rw [he]
      exact Subset.refl _
    · apply (ha.atomsBelow_subset_iff hy hx).mp
      rw [he]
      exact Subset.refl _
  · intro S hS
    have hSA := mem_power.mp hS
    have hSB : S ⊆ˢ B := Subset.trans hSA sep_subset
    have hs := booleanSum_spec (hc S hSB).1
    exact ⟨booleanSum hB S, hs.2.1, booleanAtomsBelow_supremum hSA hs⟩

/-- **Source:** Jech, Chapter 7, atomic power-set representation underlying Exercise 7.21, p.87.
**Statement:** Every complete atomic Boolean algebra is isomorphic to the power set of its atom carrier by the specified graph.
**Proof:** The atom graph is bijective and comparison is exactly inclusion of atom sets; use the Boolean order-isomorphism criterion.
**Formalization:** Proves all operation laws of the actual internal isomorphism without AC. -/
theorem atomic_complete_representation (ha : IsAtomicBooleanAlgebra hB)
    (hc : IsCompleteBooleanAlgebra hB) :
    IsBooleanIsomorphism hB
      (setAlgebra_isBoolean (power_isSetAlgebra (booleanAtoms hB)) ha.atoms_ne_empty)
      (booleanAtomMap hB) := by
  apply boolean_order_bijection_isomorphism (booleanAtomMap_bijective ha hc)
  intro x hx y hy
  rw [booleanAtomMap_value hx, booleanAtomMap_value hy,
    booleanLE_set_iff_subset (show booleanAtomsBelow hB x ⊆ˢ booleanAtoms hB from sep_subset)]
  exact (ha.atomsBelow_subset_iff hx hy).symm

/-- **Source:** Jech, Chapter 7, Exercise 7.21, p.87.
**Statement:** A finite Boolean algebra is atomic and its atom map is an isomorphism onto the power set of its atoms.
**Proof:** Combine proved finite atomicity and finite completeness with the actual atomic representation.
**Formalization:** The conclusion specifies the graph, carrier, and all Boolean operation laws. -/
theorem exercise_7_21 (hfin : FiniteSet B) :
    IsAtomicBooleanAlgebra hB ∧
      IsBooleanIsomorphism hB
        (setAlgebra_isBoolean (power_isSetAlgebra (booleanAtoms hB))
          (finiteBooleanAlgebra_atomic (hB := hB) hfin).atoms_ne_empty)
        (booleanAtomMap hB) :=
  ⟨finiteBooleanAlgebra_atomic hfin,
    atomic_complete_representation (finiteBooleanAlgebra_atomic hfin) (finiteBooleanAlgebra_complete hfin)⟩

/-- **Source:** Jech, Chapter 7, exact cardinality in Exercise 7.21, p.87.
**Statement:** If a finite Boolean algebra has n atoms, its carrier is equinumerous with the actual binary function space on n.
**Proof:** Compose the atom representation, the characteristic-function bijection,
and the already proved transport of exponents along the supplied atom bijection.
**Formalization:** The carrier on the right is exactly the internal meaning of two to n. -/
theorem exercise_7_21_cardinality (hfin : FiniteSet B) {n : V}
    (hsize : EquinumerousSets (booleanAtoms hB) n) :
    EquinumerousSets B (cardinalPowerCarrier (vnat 2) n) := by
  have hrep := (exercise_7_21 (hB := hB) hfin).2
  have he : EquinumerousSets B (power (booleanAtoms hB)) := ⟨booleanAtomMap hB, hrep.2⟩
  exact (he.trans (powerSet_equinumerous_binaryFunctions (booleanAtoms hB))).trans
    (cardinalPower_congr (EquinumerousSets.refl (vnat 2)) hsize)

/-- **Source:** Jech, Chapter 7, a finite algebra has two to a natural-number many elements, Exercise 7.21, p.87.
**Statement:** Some internal natural n is the number of atoms and the algebra has exactly two to n elements.
**Proof:** The atom carrier is a finite subset of the algebra; invert its finite enumeration and apply the exact cardinality theorem.
**Formalization:** Both size assertions are witnessed by actual internal bijections. -/
theorem finiteBooleanAlgebra_power_of_two (hfin : FiniteSet B) :
    ∃ n, n ∈ˢ (omega : V) ∧ EquinumerousSets (booleanAtoms hB) n ∧
      EquinumerousSets B (cardinalPowerCarrier (vnat 2) n) := by
  have hA : FiniteSet (booleanAtoms hB) := finiteSet_subset hfin sep_subset
  obtain ⟨n, hn, f, hf⟩ := hA
  have he : EquinumerousSets (booleanAtoms hB) n :=
    ⟨Jech.Chapter01.inverse f, inverse_isBijectionFrom hf⟩
  exact ⟨n, hn, he, exercise_7_21_cardinality hfin he⟩

end Jech.Chapter07
