import Jech.Chapter07.BooleanFirstIsomorphism

/-!
# Atoms and atomless algebras

An **atom** is a minimal positive element of a Boolean algebra.
Equivalently, the only elements below it are zero and itself.
An algebra is **atomic** when every positive element has an
atom below it; it is **atomless** when there are no atoms.
The two properties describe whether positive parts always
contain an indivisible piece or can always be divided further.

Different atoms are disjoint. If their meet were positive,
minimality would identify it with both atoms. Thus all the
atoms form an antichain. In an atomic algebra they also form
a dense subset: below each positive element there is one of
these positive pieces. Consequently two elements are equal
as soon as they have the same atoms below them.

<details class="proof" markdown="1">
<summary>Proof of the atom tests and separation properties</summary>

An element below an atom is either zero or, by minimality,
the atom itself. Apply this to the meet of an atom with any
element. For two different atoms, a nonzero meet would equal
both operands, so it must be zero.

For atomlessness, failure of minimality at a positive element
provides a positive proper subelement. Conversely, the existence
of such a subelement contradicts being an atom. In an atomic
algebra, the atoms satisfy the previously proved dense-subset
comparison test. Therefore inclusion between the sets of atoms
below two elements is equivalent to the comparison of those
elements themselves.

</details>

## The power-set example

For the algebra of all subsets of a nonempty set $S$, the atoms
are exactly the singleton subsets. A nonempty subset contains
a singleton, so this algebra is atomic. A singleton has no
proper nonempty subset. Conversely, if a subset is an atom,
choose one of its members; the singleton of that member lies
below it and must equal it. This is a pointwise existence
argument, with no simultaneous selection of members from a
family of sets.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, atoms, p.79.
**Definition:** An atom is positive and every positive carrier element below it equals it.
**Rationale:** This is minimality in the positive Boolean order.
**Formalization:** Both ambient membership and nonzeroness are explicit. -/
def IsBooleanAtom (_hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) : Prop :=
  a ∈ˢ B ∧ a ≠ zero ∧ ∀ x, x ∈ˢ B → x ≠ zero → BooleanLE zero meet neg x a → x = a

/-- **Source:** Jech, Chapter 7, atomic algebras, p.79.
**Definition:** Every positive element has an atom below it.
**Rationale:** Every nonzero part contains an indivisible positive piece.
**Formalization:** Uses the actual carrier and derived Boolean comparison. -/
def IsAtomicBooleanAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) : Prop :=
  ∀ x, x ∈ˢ B → x ≠ zero → ∃ a, IsBooleanAtom hB a ∧ BooleanLE zero meet neg a x

/-- **Source:** Jech, Chapter 7, atomless algebras, p.79.
**Definition:** No carrier element is an atom.
**Rationale:** Every positive part can be refined properly.
**Formalization:** The equivalent positive-splitting formulation is proved below. -/
def IsAtomlessBooleanAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) : Prop :=
  ∀ a, a ∈ˢ B → ¬ IsBooleanAtom hB a

/-- **Source:** Jech, Chapter 7, the set of atoms, p.79 and Exercise 7.21, p.87.
**Definition:** The actual separated family of all atoms of the algebra.
**Rationale:** It becomes the point carrier of an atomic representation.
**Formalization:** Separation bounds it by the original algebra. -/
noncomputable def booleanAtoms (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  sep B (IsBooleanAtom hB)

/-- **Source:** Jech, Chapter 7, membership in the atom family, p.79.
**Statement:** Membership in the atom carrier is exactly the atom predicate.
**Proof:** The predicate already contains ambient membership.
**Formalization:** Connects the separated set with its mathematical meaning. -/
theorem mem_booleanAtoms {a : V} : a ∈ˢ booleanAtoms hB ↔ IsBooleanAtom hB a := by
  constructor
  · intro h
    exact (mem_sep.mp h).2
  · intro h
    exact mem_sep.mpr ⟨h.1, h⟩

/-- **Source:** Jech, Chapter 7, the two possibilities below an atom, p.79.
**Statement:** A carrier element below an atom is zero or the atom.
**Proof:** Separate the zero case and apply positive minimality otherwise.
**Formalization:** Gives the exact indivisibility test. -/
theorem IsBooleanAtom.below_eq_zero_or_eq {a x : V} (ha : IsBooleanAtom hB a)
    (hx : x ∈ˢ B) (hxa : BooleanLE zero meet neg x a) : x = zero ∨ x = a := by
  classical
  by_cases hz : x = zero
  · exact Or.inl hz
  · exact Or.inr (ha.2.2 x hx hz hxa)

/-- **Source:** Jech, Chapter 7, meets with an atom, p.79.
**Statement:** Meeting an atom with any carrier member gives zero or the atom itself.
**Proof:** The meet lies below the atom and satisfies its two-value test.
**Formalization:** Uses the unchanged finite meet operation. -/
theorem IsBooleanAtom.meet_eq_zero_or_eq {a x : V} (ha : IsBooleanAtom hB a) (hx : x ∈ˢ B) :
    meet a x = zero ∨ meet a x = a :=
  ha.below_eq_zero_or_eq (hB.meet_closed ha.1 hx) (hB.meet_le_left ha.1 hx)

/-- **Source:** Jech, Chapter 7, distinct atoms are incompatible, p.79 and Exercise 7.21, p.87.
**Statement:** The meet of two distinct atoms is zero.
**Proof:** A positive meet would equal both atoms by their minimality.
**Formalization:** Proves pairwise incompatibility without completeness or Choice. -/
theorem IsBooleanAtom.disjoint {a b : V} (ha : IsBooleanAtom hB a) (hb : IsBooleanAtom hB b)
    (hne : a ≠ b) : meet a b = zero := by
  apply Classical.byContradiction
  intro hz
  have hm := hB.meet_closed ha.1 hb.1
  have heA := ha.2.2 _ hm hz (hB.meet_le_left ha.1 hb.1)
  have heB := hb.2.2 _ hm hz (hB.meet_le_right ha.1 hb.1)
  exact hne (heA.symm.trans heB)

/-- **Source:** Jech, Chapter 7, the atom antichain, p.79 and Exercise 7.21, p.87.
**Statement:** The actual family of all atoms is an antichain.
**Proof:** Every atom is positive and distinct atoms have zero meet.
**Formalization:** Does not require the algebra to be atomic. -/
theorem booleanAtoms_antichain (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanAntichain hB (booleanAtoms hB) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    have hh := mem_booleanAtoms.mp ha
    exact mem_booleanPositive.mpr ⟨hh.1, hh.2.1⟩
  · intro a ha b hb hne
    exact (mem_booleanAtoms.mp ha).disjoint (mem_booleanAtoms.mp hb) hne

/-- **Source:** Jech, Chapter 7, atomless means positive proper refinements, p.79.
**Statement:** An algebra is atomless exactly when each positive element has a positive proper subelement.
**Proof:** Negate the minimality clause in the atom definition in one direction,
and apply the given proper refinement to a proposed atom in the other.
**Formalization:** Makes all carrier, nonzero, and strictness conditions explicit. -/
theorem atomlessBooleanAlgebra_iff_splits : IsAtomlessBooleanAlgebra hB ↔
    ∀ a, a ∈ˢ B → a ≠ zero → ∃ x, x ∈ˢ B ∧ x ≠ zero ∧
      BooleanLE zero meet neg x a ∧ x ≠ a := by
  classical
  constructor
  · intro h a ha hne
    apply Classical.byContradiction
    intro hn
    apply h a ha
    refine ⟨ha, hne, ?_⟩
    intro x hx hxne hxa
    exact Classical.byContradiction (fun he => hn ⟨x, hx, hxne, hxa, he⟩)
  · intro h a ha hatom
    obtain ⟨x, hx, hxne, hxa, hne⟩ := h a ha hatom.2.1
    exact hne (hatom.2.2 x hx hxne hxa)

/-- **Source:** Jech, Chapter 7, atoms are dense in an atomic algebra, p.79.
**Statement:** The atom carrier is a dense Boolean subset when the algebra is atomic.
**Proof:** Unpack the atom witness supplied below each positive element.
**Formalization:** Gives the actual density interface used in the representation proof. -/
theorem IsAtomicBooleanAlgebra.atoms_dense (ha : IsAtomicBooleanAlgebra hB) :
    IsDenseBooleanSubset hB (booleanAtoms hB) := by
  refine ⟨sep_subset, ?_⟩
  intro x hx hne
  obtain ⟨a, hatom, hax⟩ := ha x hx hne
  exact ⟨a, mem_booleanAtoms.mpr hatom, hatom.2.1, hax⟩

/-- **Source:** Jech, Chapter 7, a nontrivial atomic algebra has an atom, p.79.
**Statement:** The actual atom carrier of an atomic Boolean algebra is nonempty.
**Proof:** Apply atomicity to the unit, which is nonzero.
**Formalization:** Supplies the nontrivial point-carrier requirement for the power-set algebra. -/
theorem IsAtomicBooleanAlgebra.atoms_ne_empty (ha : IsAtomicBooleanAlgebra hB) :
    booleanAtoms hB ≠ empty := by
  obtain ⟨a, hatom, _⟩ := ha one hB.one_mem (Ne.symm hB.zero_ne_one)
  exact fun he => not_mem_empty a (he ▸ mem_booleanAtoms.mpr hatom)

/-- **Source:** Jech, Chapter 7, atomic representation in Exercise 7.21, p.87.
**Definition:** The actual set of atoms below the specified element.
**Rationale:** Records which indivisible pieces occur in that element.
**Formalization:** Separation bounds the image by the atom carrier. -/
noncomputable def booleanAtomsBelow
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (x : V) : V :=
  sep (booleanAtoms hB) (fun a => BooleanLE zero meet neg a x)

/-- **Source:** Jech, Chapter 7, comparison in an atomic representation, Exercise 7.21, p.87.
**Statement:** In an atomic algebra, comparison is equivalent to inclusion of the sets of atoms below the operands.
**Proof:** One direction is transitivity; the other is dense order detection by atoms.
**Formalization:** Proves that the actual representation reflects as well as preserves order. -/
theorem IsAtomicBooleanAlgebra.atomsBelow_subset_iff (ha : IsAtomicBooleanAlgebra hB)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanAtomsBelow hB x ⊆ˢ booleanAtomsBelow hB y ↔ BooleanLE zero meet neg x y := by
  constructor
  · intro h
    apply ha.atoms_dense.order_detect hx hy
    intro a hatom hax
    exact (mem_sep.mp (h a (mem_sep.mpr ⟨hatom, hax⟩))).2
  · intro hxy a haa
    have hh := mem_sep.mp haa
    exact mem_sep.mpr ⟨hh.1, hB.le_trans (mem_booleanAtoms.mp hh.1).1 hx hy hh.2 hxy⟩

/-- **Source:** Jech, Chapter 7, singleton atoms in a power-set algebra, p.79.
**Statement:** The atoms of the power-set algebra are exactly the singleton subsets of its point carrier.
**Proof:** A singleton has no proper nonempty subset; every nonempty atom contains a singleton which minimality makes equal to it.
**Formalization:** Uses actual internal singletons and subset comparison; no Choice premise is needed. -/
theorem powerBooleanAtom_iff {S a : V} (hS : S ≠ empty) :
    IsBooleanAtom (setAlgebra_isBoolean (power_isSetAlgebra S) hS) a ↔
      ∃ x, x ∈ˢ S ∧ a = sing x := by
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr ha.2.1
    have hsa : sing x ⊆ˢ a := fun y hy => (mem_sing.mp hy).symm ▸ hx
    have hsS := Subset.trans hsa (mem_power.mp ha.1)
    have hsne : sing x ≠ (empty : V) :=
      fun he => not_mem_empty x (he ▸ mem_sing.mpr rfl)
    exact ⟨x, (mem_power.mp ha.1) x hx,
      (ha.2.2 _ (mem_power.mpr hsS) hsne ((booleanLE_set_iff_subset hsS).mpr hsa)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hsS : sing x ⊆ˢ S := fun y hy => (mem_sing.mp hy).symm ▸ hx
    refine ⟨mem_power.mpr hsS, ?_, ?_⟩
    · intro he
      exact not_mem_empty x (he ▸ mem_sing.mpr rfl)
    · intro b hb hbne hbs
      have hsub := (booleanLE_set_iff_subset (mem_power.mp hb)).mp hbs
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hbne
      have hyx := mem_sing.mp (hsub y hy)
      apply Subset.antisymm hsub
      intro z hz
      have hzx := mem_sing.mp hz
      exact hzx.symm ▸ (hyx ▸ hy)

/-- **Source:** Jech, Chapter 7, the power-set atomic example, p.79.
**Statement:** The algebra of all subsets of a nonempty set is atomic.
**Proof:** Each nonempty subset contains the singleton of one of its members.
**Formalization:** The existential witness is pointwise, not an unproved choice function. -/
theorem power_isAtomicBooleanAlgebra {S : V} (hS : S ≠ empty) :
    IsAtomicBooleanAlgebra (setAlgebra_isBoolean (power_isSetAlgebra S) hS) := by
  intro A hA hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hxS := (mem_power.mp hA) x hx
  have hsing : sing x ⊆ˢ S := fun y hy => (mem_sing.mp hy).symm ▸ hxS
  exact ⟨sing x, (powerBooleanAtom_iff hS).mpr ⟨x, hxS, rfl⟩,
    (booleanLE_set_iff_subset hsing).mpr (fun y hy => (mem_sing.mp hy).symm ▸ hx)⟩

end Jech.Chapter07
