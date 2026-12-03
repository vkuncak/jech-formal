import Jech.Chapter02.Ordinals

/-!
# Canonical least ordinal descriptions

The hierarchy and Scott's construction repeatedly need the least ordinal
with a specified property. Ordinal class leastness, proved in Chapter 2,
provides that ordinal whenever a witness exists. Its uniqueness matters:
Replacement collects the outputs of a **determined rule**, rather than
choosing an arbitrary ordinal witness separately for every input.

The operation below is totalized by zero when there is no ordinal
witness. Its useful theorems always supply a witness, so that default
does not enter the hierarchy or rank constructions. This is classical
unique description inside the existing semantic foundation, not an
invocation of the set-family Axiom of Choice.
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, least ordinals in rank and minimum-rank
representatives, pp. 64–65. **Definition:** A least ordinal witness is
an ordinal satisfying the predicate and contained in every other ordinal
witness. **Rationale:** Inclusion is non-strict ordinal comparison.
**Formalization:** The predicate may denote a proper class. -/
def IsLeastOrdinalWith (C : V → Prop) (a : V) : Prop :=
  IsOrdinal a ∧ C a ∧ ∀ b, IsOrdinal b → C b → a ⊆ˢ b

/-- **Source:** Jech, Chapter 6, least-rank constructions, pp. 64–65.
**Statement:** Any inhabited class of ordinal witnesses has a least
ordinal witness. **Proof:** Apply Chapter 2's ordinal class leastness.
**Formalization:** No set of all candidate ordinals is formed. -/
theorem leastOrdinalWith_exists {C : V → Prop}
    (hne : ∃ a, IsOrdinal a ∧ C a) : ∃ a, IsLeastOrdinalWith C a := by
  obtain ⟨a, ⟨ha, haC⟩, hmin⟩ := ordinal_class_least
    (fun b => IsOrdinal b ∧ C b) (fun _ hb => hb.1) hne
  refine ⟨a, ha, haC, ?_⟩
  intro b hb hbC
  rcases hmin b ⟨hb, hbC⟩ with he | hab
  · exact he ▸ Subset.refl a
  · exact hb.subset_of_mem hab

/-- **Source:** Jech, Chapter 6, uniqueness of a least ordinal,
pp. 64–65. **Statement:** Two least ordinal witnesses are equal.
**Proof:** Their two minimality assertions give opposite inclusions.
**Formalization:** This certifies that the ensuing description is unique. -/
theorem IsLeastOrdinalWith.unique {C : V → Prop} {a b : V}
    (ha : IsLeastOrdinalWith C a) (hb : IsLeastOrdinalWith C b) : a = b :=
  Subset.antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)

/-- **Source:** Jech, Chapter 6, canonical ordinal witnesses for rank
and Collection, pp. 64–65. **Definition:** The least ordinal satisfying
C is used when it exists, and zero is used otherwise.
**Rationale:** This gives a total assignment suitable for Replacement.
**Formalization:** The selected witness is proved unique; no arbitrary
family of nonunique ordinal witnesses is selected. -/
noncomputable def leastOrdinalWith (C : V → Prop) : V := by
  classical
  exact if h : ∃ a, IsLeastOrdinalWith C a then Classical.choose h else empty

/-- **Source:** Jech, Chapter 6, least ordinal specifications,
pp. 64–65. **Statement:** With an ordinal witness, the description
satisfies the full leastness specification.
**Proof:** Unfold the positive branch of its unique description.
**Formalization:** The empty default is excluded by the hypothesis. -/
theorem leastOrdinalWith_spec {C : V → Prop} (hne : ∃ a, IsOrdinal a ∧ C a) :
    IsLeastOrdinalWith C (leastOrdinalWith C) := by
  classical
  unfold leastOrdinalWith
  rw [dite_eq_left (leastOrdinalWith_exists hne)]
  exact Classical.choose_spec (leastOrdinalWith_exists hne)

/-- **Source:** Jech, Chapter 6, canonical least ordinal descriptions,
pp. 64–65. **Statement:** The least description is an ordinal whenever
a witness exists. **Proof:** Read the first part of its specification.
**Formalization:** Ordinalhood is proved, not part of a new primitive type. -/
theorem leastOrdinalWith_ordinal {C : V → Prop}
    (hne : ∃ a, IsOrdinal a ∧ C a) : IsOrdinal (leastOrdinalWith C) :=
  (leastOrdinalWith_spec hne).1

/-- **Source:** Jech, Chapter 6, canonical least ordinal descriptions,
pp. 64–65. **Statement:** The least description satisfies its predicate
whenever an ordinal witness exists.
**Proof:** Read the witness part of its specification.
**Formalization:** This is the property collected by functional Replacement. -/
theorem leastOrdinalWith_property {C : V → Prop}
    (hne : ∃ a, IsOrdinal a ∧ C a) : C (leastOrdinalWith C) :=
  (leastOrdinalWith_spec hne).2.1

/-- **Source:** Jech, Chapter 6, leastness in the rank definition,
p. 64. **Statement:** The least ordinal witness is contained in any
other ordinal witness.
**Proof:** Apply the minimality clause of the specification.
**Formalization:** A single supplied witness suffices to establish existence. -/
theorem leastOrdinalWith_minimal {C : V → Prop} {a : V}
    (ha : IsOrdinal a) (hCa : C a) : leastOrdinalWith C ⊆ˢ a :=
  (leastOrdinalWith_spec ⟨a, ha, hCa⟩).2.2 a ha hCa

/-- **Source:** Jech, Chapter 6, identifying a least ordinal,
pp. 64–65. **Statement:** Any object satisfying the leastness
specification equals the canonical description.
**Proof:** Uniqueness compares the two least witnesses.
**Formalization:** This provides proof-independent equations for the selector. -/
theorem leastOrdinalWith_eq {C : V → Prop} {a : V}
    (ha : IsLeastOrdinalWith C a) : leastOrdinalWith C = a :=
  IsLeastOrdinalWith.unique (leastOrdinalWith_spec ⟨a, ha.1, ha.2.1⟩) ha

end Jech.Chapter06
