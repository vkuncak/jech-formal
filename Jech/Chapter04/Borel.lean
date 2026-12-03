import Jech.Chapter04.Topology

/-!
# Algebras of sets and Borel sets

## Closing a family under set operations

**Definition 4.9; equation (4.2).** An **algebra of subsets** of a
fixed carrier $X$ is a collection $\mathcal A\subseteq\mathcal P(X)$
such that:

1. $X\in\mathcal A$;
2. $A,B\in\mathcal A$ implies $A\cup B\in\mathcal A$;
3. $A\in\mathcal A$ implies $X\setminus A\in\mathcal A$.

A **sigma-algebra** additionally contains
$\bigcup_{n<\omega}A_n$ whenever all the terms of an internal
omega-indexed sequence belong to it. An algebra contains the empty set
and is closed under finite intersections as well as finite unions.
A sigma-algebra is also closed under countable intersections.

The word “internal” records concrete mathematical data: the family
$\mathcal A$ is a set, and a countable sequence of its members is a
set-coded function with domain $\omega$. No external sequence type
replaces that function, and no simultaneous choice of enumerations is
hidden in countable closure.

<details class="proof" markdown="1">
<summary>Proof of the additional closure laws</summary>

The empty set is $X\setminus X$. De Morgan's law expresses a binary
intersection as the complement of a union of complements. Induction
on a finite family then proves the finite union and intersection laws;
the empty intersection is $X$.

For a countable intersection, replace each term $A_n$ by its relative
complement. Replacement forms the corresponding internal sequence.
Its union is in the sigma-algebra, and complementing that union gives
the original intersection. This is a specified transformation of a
given sequence, rather than a selection of unrelated witnesses.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Definition 4.9 and equation (4.2), p. 41.
**Definition:** An algebra is an internal family of carrier subsets
containing the carrier and closed under binary union and relative complement.
**Rationale:** These are exactly the three displayed source laws.
**Formalization:** The power-set bound is part of the structure. -/
structure IsSetAlgebra (A X : V) : Prop where
  subsets : A ⊆ˢ power X
  whole_mem : X ∈ˢ A
  union_mem : ∀ {B C}, B ∈ˢ A → C ∈ˢ A → binUnion B C ∈ˢ A
  complement_mem : ∀ {B}, B ∈ˢ A → diff X B ∈ˢ A

/-- **Source:** Jech, Chapter 4, Definition 4.9(iv), p. 41.
**Definition:** A sigma-algebra is an algebra closed under unions of
internal omega-domain sequences of its members.
**Rationale:** The additional operation is countable union.
**Formalization:** The witness is an actual function graph with exact domain
omega and range bounded by the algebra family. -/
structure IsSigmaAlgebra (A X : V) : Prop extends IsSetAlgebra A X where
  countable_union_mem : ∀ F, IsFunctionFrom F omega A → sUnion (ran F) ∈ˢ A

/-- **Source:** Jech, Chapter 4, families of subsets in Definition 4.9,
p. 41. **Statement:** Every algebra member is a carrier subset.
**Proof:** Unpack membership in the bounding power set.
**Formalization:** Supplies the complement and intersection carrier hypotheses. -/
theorem IsSetAlgebra.member_subset {A X B : V} (hA : IsSetAlgebra A X)
    (hB : B ∈ˢ A) : B ⊆ˢ X := mem_power.mp (hA.subsets _ hB)

/-- **Source:** Jech, Chapter 4, consequences of Definition 4.9, p. 41.
**Statement:** Every algebra contains the empty set.
**Proof:** Complement the whole carrier.
**Formalization:** Uses the proved relative-complement identity. -/
theorem IsSetAlgebra.empty_mem {A X : V} (hA : IsSetAlgebra A X) : (empty : V) ∈ˢ A := by
  have h := hA.complement_mem hA.whole_mem
  rwa [relativeComplement_whole] at h

/-- **Source:** Jech, Chapter 4, intersection closure after equation (4.2),
p. 41. **Statement:** An algebra is closed under binary intersections.
**Proof:** Complement the union of the complements and apply De Morgan.
**Formalization:** Double complementation is justified by the carrier bounds. -/
theorem IsSetAlgebra.inter_mem {A X B C : V} (hA : IsSetAlgebra A X)
    (hB : B ∈ˢ A) (hC : C ∈ˢ A) : inter B C ∈ˢ A := by
  have h := hA.complement_mem (hA.union_mem (hA.complement_mem hB) (hA.complement_mem hC))
  rwa [relativeComplement_binUnion, relativeComplement_involution (hA.member_subset hB),
    relativeComplement_involution (hA.member_subset hC)] at h

/-- **Source:** Jech, Chapter 4, finite unions in an algebra, p. 41.
**Statement:** Adjoining one member to a union family adds that member
to the previous union. **Proof:** Expand the union and singleton membership
conditions. **Formalization:** This is the set identity used in finite induction. -/
theorem familyUnion_adjoin (C B : V) : sUnion (binUnion C (sing B)) = binUnion (sUnion C) B := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
    rcases mem_binUnion.mp hD with hD | hD
    · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨D, hD, hxD⟩))
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mp hD ▸ hxD))
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨D, mem_binUnion.mpr (Or.inl hD), hxD⟩
    · exact mem_sUnion.mpr ⟨B, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hx⟩

/-- **Source:** Jech, Chapter 4, finite union closure of an algebra, p. 41.
**Statement:** The union of a finite internal subfamily belongs to the
algebra. **Proof:** Induct on finite families, using empty-set membership
and binary union closure. **Formalization:** Includes the empty family. -/
theorem IsSetAlgebra.finite_union_mem {A X C : V} (hA : IsSetAlgebra A X)
    (hfin : FiniteSet C) (hC : C ⊆ˢ A) : sUnion C ∈ˢ A := by
  apply finiteSet_induction (fun C => C ⊆ˢ A → sUnion C ∈ˢ A) ?_ ?_ hfin hC
  · intro _
    have he : sUnion (empty : V) = empty := eq_empty
      (fun _ hx => by obtain ⟨D, hD, _⟩ := mem_sUnion.mp hx; exact not_mem_empty D hD)
    exact he.symm ▸ hA.empty_mem
  · intro C B _ ih hsub
    rw [familyUnion_adjoin]
    exact hA.union_mem (ih (fun D hD => hsub D (mem_binUnion.mpr (Or.inl hD))))
      (hsub B (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))

/-- **Source:** Jech, Chapter 4, finite intersection closure of an algebra,
p. 41. **Statement:** The relative intersection of a finite internal
subfamily belongs to the algebra. **Proof:** Induct using the whole
carrier for the empty family and binary intersection for adjoining a set.
**Formalization:** The empty intersection convention is explicitly verified. -/
theorem IsSetAlgebra.finite_inter_mem {A X C : V} (hA : IsSetAlgebra A X)
    (hfin : FiniteSet C) (hC : C ⊆ˢ A) : familyInter X C ∈ˢ A := by
  apply finiteSet_induction (fun C => C ⊆ˢ A → familyInter X C ∈ˢ A) ?_ ?_ hfin hC
  · intro _
    rw [familyInter_empty]
    exact hA.whole_mem
  · intro C B _ ih hsub
    rw [familyInter_adjoin]
    exact hA.inter_mem (ih (fun D hD => hsub D (mem_binUnion.mpr (Or.inl hD))))
      (hsub B (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))

/-- **Source:** Jech, Chapter 4, transforming countable families in
Definition 4.9 and Exercise 4.15, pp. 41, 45.
**Definition:** Transform each value of an internal family by a specified
assignment while retaining its domain.
**Rationale:** Complements and preimages of a sequence must themselves
be represented by an internal sequence.
**Formalization:** The existing Replacement graph bridge forms the new graph. -/
noncomputable def mapFamily (F : V) (H : V → V) : V :=
  graph (dom F) (fun i => H (value F i))

/-- **Source:** Jech, Chapter 4, transformed sequence graphs, pp. 41, 45.
**Statement:** Mapping a family by an assignment with a stated codomain
gives a function on the original domain into that codomain.
**Proof:** Each original value satisfies the assignment's range bound.
**Formalization:** Exact-domain equality is preserved. -/
theorem mapFamily_isFunctionFrom {F I A B : V} (hF : IsFunctionFrom F I A)
    (H : V → V) (hH : ∀ x, x ∈ˢ A → H x ∈ˢ B) :
    IsFunctionFrom (mapFamily F H) I B := by
  unfold mapFamily
  rw [hF.2.1]
  exact graph_isFunctionFrom (fun i hi => hH _ (function_value_mem hF hi))

/-- **Source:** Jech, Chapter 4, transformed sequence ranges, pp. 41, 45.
**Statement:** The range of a mapped family is the image of its original
range. **Proof:** Function evaluation identifies each original graph
output, and every range member has such an input witness.
**Formalization:** This is the bridge from sequence closure to set-family laws. -/
theorem mapFamily_range {F : V} (hF : IsFunction F) (H : V → V) :
    ran (mapFamily F H) = image H (ran F) := by
  rw [mapFamily, ran_graph_eq_image]
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨value F i, value_mem_ran hF hi, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    exact mem_image.mpr ⟨i, mem_dom.mpr ⟨x, hi⟩,
      congrArg H (value_eq_of_pair hF hi).symm⟩

/-- **Source:** Jech, Chapter 4, countable intersection closure following
Definition 4.9(iv), p. 41.
**Statement:** A sigma-algebra contains the intersection of any internal
omega-sequence of its members.
**Proof:** Form the sequence of complements, take its permitted union,
and complement again using the carrier-relative De Morgan identities.
**Formalization:** The complement sequence is explicitly constructed. -/
theorem IsSigmaAlgebra.countable_inter_mem {A X F : V} (hA : IsSigmaAlgebra A X)
    (hF : IsFunctionFrom F omega A) : familyInter X (ran F) ∈ˢ A := by
  have hmap := mapFamily_isFunctionFrom hF (diff X) (fun _ hx => hA.complement_mem hx)
  have hu := hA.countable_union_mem _ hmap
  rw [mapFamily_range hF.1] at hu
  have hc : diff X (familyInter X (ran F)) ∈ˢ A := by
    rw [relativeComplement_familyInter]
    exact hu
  have h := hA.complement_mem hc
  rwa [relativeComplement_involution (familyInter_subset X (ran F))] at h

/-!
## The least algebra containing a family

Given $\mathcal G\subseteq\mathcal P(X)$, consider every algebra
of subsets of $X$ that contains $\mathcal G$. This collection is
nonempty: the whole power set is one such algebra. It is also bounded,
because each candidate is a member of $\mathcal P(\mathcal P(X))$.
Their intersection is the **generated algebra**.

The same construction with sigma-algebras gives the **generated
sigma-algebra**. The intersection inherits every closure law: an
operation on common members is permitted in every candidate, so its
result remains a common member. The generated family contains the
original generators and is included in every candidate containing them.

<details class="proof" markdown="1">
<summary>Proof of existence and the leastness property</summary>

Use Separation to form the candidate collection inside the double power
set. Its intersection is taken within $\mathcal P(X)$. The whole
carrier lies in every candidate. For union and complement, apply the
candidate's closure laws to common members. For a countable sequence,
the same graph maps into every candidate, so each candidate contains
its union. This proves the generated family is an algebra or sigma-algebra.

Every generator lies in each candidate by definition. Conversely, a
member of the intersection lies in any particular candidate. These two
facts are respectively generator inclusion and minimality. No recursive
enumeration of all construction stages is required for this existence
argument.

</details>
-/

/-- **Source:** Jech, Chapter 4, generated algebra existence, p. 41.
**Statement:** The full power set of a carrier is an algebra of subsets.
**Proof:** Whole-carrier membership and the subset bounds for union and
complement verify the three laws.
**Formalization:** Supplies an actual bounded candidate family. -/
theorem power_isSetAlgebra (X : V) : IsSetAlgebra (power X) X := by
  refine ⟨Subset.refl _, mem_power.mpr (Subset.refl X), ?_, ?_⟩
  · intro A B hA hB
    exact mem_power.mpr (fun x hx => (mem_binUnion.mp hx).elim (mem_power.mp hA x) (mem_power.mp hB x))
  · intro A _
    exact mem_power.mpr (relativeComplement_subset X A)

/-- **Source:** Jech, Chapter 4, generated sigma-algebra existence, p. 41.
**Statement:** The full power set is a sigma-algebra.
**Proof:** Every union of its subsets is again contained in the carrier.
**Formalization:** Includes every internal omega-indexed sequence. -/
theorem power_isSigmaAlgebra (X : V) : IsSigmaAlgebra (power X) X := by
  refine { toIsSetAlgebra := power_isSetAlgebra X, countable_union_mem := ?_ }
  intro F hF
  exact mem_power.mpr (union_subset_iff.mpr (fun A hA => mem_power.mp (hF.2.2 A hA)))

/-- **Source:** Jech, Chapter 4, intersection construction of generated
algebras, p. 41. **Statement:** The relative intersection of any internal
family of algebras on one carrier is an algebra.
**Proof:** Each closure operation holds in every member algebra.
**Formalization:** The intersection is bounded by the carrier's power set;
the empty candidate family yields the full power set. -/
theorem intersection_isSetAlgebra {X C : V}
    (hC : ∀ A, A ∈ˢ C → IsSetAlgebra A X) : IsSetAlgebra (familyInter (power X) C) X := by
  refine ⟨familyInter_subset _ _, ?_, ?_, ?_⟩
  · exact mem_familyInter.mpr ⟨mem_power.mpr (Subset.refl X), fun A hA => (hC A hA).whole_mem⟩
  · intro B D hB hD
    obtain ⟨hBX, hB⟩ := mem_familyInter.mp hB
    obtain ⟨hDX, hD⟩ := mem_familyInter.mp hD
    exact mem_familyInter.mpr ⟨(power_isSetAlgebra X).union_mem hBX hDX,
      fun A hA => (hC A hA).union_mem (hB A hA) (hD A hA)⟩
  · intro B hB
    obtain ⟨hBX, hB⟩ := mem_familyInter.mp hB
    exact mem_familyInter.mpr ⟨(power_isSetAlgebra X).complement_mem hBX,
      fun A hA => (hC A hA).complement_mem (hB A hA)⟩

/-- **Source:** Jech, Chapter 4, generated sigma-algebras by intersection,
p. 41. **Statement:** The bounded intersection of sigma-algebras on one
carrier is a sigma-algebra.
**Proof:** The algebra laws hold by intersection; a sequence in the
intersection is the same internal sequence in every member sigma-algebra.
**Formalization:** No choice of sequence representatives is necessary. -/
theorem intersection_isSigmaAlgebra {X C : V}
    (hC : ∀ A, A ∈ˢ C → IsSigmaAlgebra A X) : IsSigmaAlgebra (familyInter (power X) C) X := by
  refine ⟨intersection_isSetAlgebra (fun A hA => (hC A hA).toIsSetAlgebra), ?_⟩
  intro F hF
  have hpow : IsFunctionFrom F omega (power X) :=
    ⟨hF.1, hF.2.1, fun B hB => (mem_familyInter.mp (hF.2.2 B hB)).1⟩
  refine mem_familyInter.mpr ⟨(power_isSigmaAlgebra X).countable_union_mem F hpow, ?_⟩
  intro A hA
  exact (hC A hA).countable_union_mem F
    ⟨hF.1, hF.2.1, fun B hB => (mem_familyInter.mp (hF.2.2 B hB)).2 A hA⟩

/-- **Source:** Jech, Chapter 4, generated algebra, p. 41.
**Definition:** The generated algebra is the intersection within the
carrier power set of all algebras containing the generators.
**Rationale:** It retains exactly the memberships forced in every candidate.
**Formalization:** Candidates are separated inside the double power set. -/
noncomputable def generatedAlgebra (X G : V) : V :=
  familyInter (power X) (sep (power (power X)) (fun A => IsSetAlgebra A X ∧ G ⊆ˢ A))

/-- **Source:** Jech, Chapter 4, generated sigma-algebra, p. 41.
**Definition:** The generated sigma-algebra is the bounded intersection
of all sigma-algebras containing the generators.
**Rationale:** This constructs the least family with the required operations.
**Formalization:** The candidate collection and its intersection are internal sets. -/
noncomputable def generatedSigmaAlgebra (X G : V) : V :=
  familyInter (power X) (sep (power (power X)) (fun A => IsSigmaAlgebra A X ∧ G ⊆ˢ A))

/-- **Source:** Jech, Chapter 4, generated algebra membership, p. 41.
**Statement:** A generated-algebra member is a carrier subset belonging
to every algebra that contains the generators.
**Proof:** Expand the bounded intersection, using each algebra's power-set
bound to locate it among the candidates.
**Formalization:** This is the complete universal membership criterion. -/
theorem mem_generatedAlgebra {X G B : V} :
    B ∈ˢ generatedAlgebra X G ↔ B ⊆ˢ X ∧
      ∀ A, IsSetAlgebra A X → G ⊆ˢ A → B ∈ˢ A := by
  constructor
  · intro h
    obtain ⟨hBX, h⟩ := mem_familyInter.mp h
    exact ⟨mem_power.mp hBX, fun A hA hGA => h A
      (mem_sep.mpr ⟨mem_power.mpr hA.subsets, hA, hGA⟩)⟩
  · rintro ⟨hBX, h⟩
    refine mem_familyInter.mpr ⟨mem_power.mpr hBX, ?_⟩
    intro A hA
    obtain ⟨_, hAX, hGA⟩ := mem_sep.mp hA
    exact h A hAX hGA

/-- **Source:** Jech, Chapter 4, generated sigma-algebra membership, p. 41.
**Statement:** A generated member is a carrier subset belonging to every
sigma-algebra containing the generators.
**Proof:** Expand the bounded candidate intersection.
**Formalization:** The criterion does not replace the internal construction. -/
theorem mem_generatedSigmaAlgebra {X G B : V} :
    B ∈ˢ generatedSigmaAlgebra X G ↔ B ⊆ˢ X ∧
      ∀ A, IsSigmaAlgebra A X → G ⊆ˢ A → B ∈ˢ A := by
  constructor
  · intro h
    obtain ⟨hBX, h⟩ := mem_familyInter.mp h
    exact ⟨mem_power.mp hBX, fun A hA hGA => h A
      (mem_sep.mpr ⟨mem_power.mpr hA.subsets, hA, hGA⟩)⟩
  · rintro ⟨hBX, h⟩
    refine mem_familyInter.mpr ⟨mem_power.mpr hBX, ?_⟩
    intro A hA
    obtain ⟨_, hAX, hGA⟩ := mem_sep.mp hA
    exact h A hAX hGA

/-- **Source:** Jech, Chapter 4, existence of the generated algebra, p. 41.
**Statement:** The constructed generated family is an algebra.
**Proof:** It is a bounded intersection of algebras.
**Formalization:** No algebra structure is postulated for the result. -/
theorem generatedAlgebra_isAlgebra (X G : V) : IsSetAlgebra (generatedAlgebra X G) X :=
  intersection_isSetAlgebra (fun _ hA => (mem_sep.mp hA).2.1)

/-- **Source:** Jech, Chapter 4, existence of the generated sigma-algebra,
p. 41. **Statement:** The constructed generated family is a sigma-algebra.
**Proof:** Apply the bounded-intersection closure theorem.
**Formalization:** Countable union closure is proved for actual sequence graphs. -/
theorem generatedSigmaAlgebra_isSigmaAlgebra (X G : V) :
    IsSigmaAlgebra (generatedSigmaAlgebra X G) X :=
  intersection_isSigmaAlgebra (fun _ hA => (mem_sep.mp hA).2.1)

/-- **Source:** Jech, Chapter 4, inclusion of algebra generators, p. 41.
**Statement:** A family of carrier subsets lies in the algebra it generates.
**Proof:** Every candidate contains every generator.
**Formalization:** The carrier-subset hypothesis is explicit. -/
theorem subset_generatedAlgebra {X G : V} (hG : G ⊆ˢ power X) : G ⊆ˢ generatedAlgebra X G :=
  fun B hB => mem_generatedAlgebra.mpr ⟨mem_power.mp (hG B hB), fun _ _ hGA => hGA B hB⟩

/-- **Source:** Jech, Chapter 4, inclusion of sigma-algebra generators,
p. 41. **Statement:** Every generator belongs to the generated sigma-algebra.
**Proof:** Every candidate is required to contain it.
**Formalization:** Assumes the generators are subsets of the stated carrier. -/
theorem subset_generatedSigmaAlgebra {X G : V} (hG : G ⊆ˢ power X) :
    G ⊆ˢ generatedSigmaAlgebra X G :=
  fun B hB => mem_generatedSigmaAlgebra.mpr ⟨mem_power.mp (hG B hB), fun _ _ hGA => hGA B hB⟩

/-- **Source:** Jech, Chapter 4, leastness of the generated algebra, p. 41.
**Statement:** The generated algebra is included in every algebra containing
its generators. **Proof:** Select that candidate in the membership criterion.
**Formalization:** This is the source's smallest-algebra universal property. -/
theorem generatedAlgebra_minimal {X G A : V} (hA : IsSetAlgebra A X) (hGA : G ⊆ˢ A) :
    generatedAlgebra X G ⊆ˢ A := fun _ h => (mem_generatedAlgebra.mp h).2 A hA hGA

/-- **Source:** Jech, Chapter 4, leastness of the generated sigma-algebra,
p. 41. **Statement:** The generated sigma-algebra is contained in every
sigma-algebra containing its generators.
**Proof:** Apply the universal membership condition to that candidate.
**Formalization:** Supplies the main elimination rule for Borel arguments. -/
theorem generatedSigmaAlgebra_minimal {X G A : V} (hA : IsSigmaAlgebra A X)
    (hGA : G ⊆ˢ A) : generatedSigmaAlgebra X G ⊆ˢ A :=
  fun _ h => (mem_generatedSigmaAlgebra.mp h).2 A hA hGA

/-!
## Countable collections without a chosen enumeration

The definition uses a supplied omega-sequence. It also implies closure
for an **at most countable internal collection** of members. An injection
of that collection into $\omega$ supplies a canonical enumeration at
the used labels: invert the injection there and put the empty set at
unused labels. The resulting sequence has the same union as the
collection. This includes finite and empty collections and uses only
the one injection witnessing their countability.

<details class="proof" markdown="1">
<summary>Proof of countable-family union and intersection closure</summary>

For each natural label in the injection's range, its inverse selects
the uniquely determined collection member. Elsewhere the term is empty,
which belongs to the algebra. Every original member occurs at its own
label, and every additional term contributes no elements. Thus the
sequence union is exactly the collection union. For intersections,
the collection of relative complements is still at most countable;
apply union closure to it and complement the result.

</details>
-/

/-- **Source:** Jech, Chapter 4, countable closure in Definition 4.9, p. 41.
**Statement:** The union of any at most countable internal subfamily of
a sigma-algebra belongs to that sigma-algebra.
**Proof:** Invert a countability injection on its range, pad unused natural
labels by the empty set, and verify equality of the two unions.
**Formalization:** No arbitrary enumeration is chosen from a family of
nonempty sets; the inverse values are unique. -/
theorem IsSigmaAlgebra.atMostCountable_union_mem {A X C : V}
    (hA : IsSigmaAlgebra A X) (hcount : AtMostCountable C) (hC : C ⊆ˢ A) :
    sUnion C ∈ˢ A := by
  classical
  obtain ⟨q, hq⟩ := hcount.cardinalLE
  have hi := inverse_isBijectionFrom hq.toRange
  let H := fun n => if n ∈ˢ ran q then value (Jech.Chapter01.inverse q) n else empty
  have hm : IsFunctionFrom (graph omega H) omega A := by
    apply graph_isFunctionFrom
    intro n _
    by_cases hn : n ∈ˢ ran q
    · dsimp only [H]
      rw [ite_eq_left hn]
      exact hC _ (function_value_mem hi.1 hn)
    · dsimp only [H]
      rw [ite_eq_right hn]
      exact hA.toIsSetAlgebra.empty_mem
  have he : sUnion (ran (graph omega H)) = sUnion C := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
      obtain ⟨n, hn⟩ := mem_ran.mp hD
      obtain ⟨_, rfl⟩ := kpair_mem_graph.mp hn
      by_cases hnq : n ∈ˢ ran q
      · dsimp only [H] at hxD
        rw [ite_eq_left hnq] at hxD
        exact mem_sUnion.mpr ⟨_, function_value_mem hi.1 hnq, hxD⟩
      · dsimp only [H] at hxD
        rw [ite_eq_right hnq] at hxD
        exact (not_mem_empty x hxD).elim
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion.mp hx
      have hn : value q D ∈ˢ (omega : V) := function_value_mem hq.1 hD
      have hnq : value q D ∈ˢ ran q := value_mem_ran hq.1.1 (hq.1.2.1.symm ▸ hD)
      have hv : H (value q D) = D := by
        dsimp only [H]
        rw [ite_eq_left hnq]
        exact bijection_inverse_value hq.toRange hD
      exact mem_sUnion.mpr ⟨H (value q D),
        mem_ran.mpr ⟨value q D, kpair_mem_graph.mpr ⟨hn, rfl⟩⟩, hv.symm ▸ hxD⟩
  exact he ▸ hA.countable_union_mem _ hm

/-- **Source:** Jech, Chapter 4, countable intersection closure, p. 41.
**Statement:** The relative intersection of any at most countable internal
subfamily belongs to a sigma-algebra.
**Proof:** The family of complements is at most countable; take its union
and complement again. **Formalization:** Includes empty and finite families. -/
theorem IsSigmaAlgebra.atMostCountable_inter_mem {A X C : V}
    (hA : IsSigmaAlgebra A X) (hcount : AtMostCountable C) (hC : C ⊆ˢ A) :
    familyInter X C ∈ˢ A := by
  have hc := atMostCountable_image hcount (diff X)
  have hsub : image (diff X) C ⊆ˢ A := by
    intro B hB
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hB
    exact hA.complement_mem (hC D hD)
  have hu := hA.atMostCountable_union_mem hc hsub
  rw [← relativeComplement_familyInter] at hu
  have h := hA.complement_mem hu
  rwa [relativeComplement_involution (familyInter_subset X C)] at h

/-!
## The Borel sigma-algebra

**Definition 4.10.** A **Borel set** belongs to the least sigma-algebra
containing all open sets. For a space $(X,\mathcal T)$, we denote
this family by $\mathcal B(X,\mathcal T)$. The real-line Borel
sets are its instance for the real topology.

Open sets are Borel by construction. Closed sets are Borel by taking
complements. Repeated finite and countable unions, intersections, and
complements remain Borel. The universal property is often the most
effective proof principle: every sigma-algebra containing the opens
contains every Borel set.

This observation is the abstract step behind the source's assertion
that Borel sets are Lebesgue measurable. Applying it to a particular
measure still requires a constructed measurable sigma-algebra and a
proof that it contains the open sets. No measure construction is being
assumed or completed by the generic result here.
-/

/-- **Source:** Jech, Chapter 4, Definition 4.10, p. 41.
**Definition:** The Borel family is the sigma-algebra generated by the
open-set family. **Rationale:** This is the smallest closure of the topology
under the algebra and countable operations.
**Formalization:** Reuses the bounded internal intersection construction. -/
noncomputable def borelSets (T X : V) : V := generatedSigmaAlgebra X T

/-- **Source:** Jech, Chapter 4, Definition 4.10, p. 41.
**Definition:** A set is Borel when it belongs to the Borel family of its
specified space. **Rationale:** Borelness depends on carrier and topology.
**Formalization:** Membership is in an actual internal set of subsets. -/
def IsBorel (T X B : V) : Prop := B ∈ˢ borelSets T X

/-- **Source:** Jech, Chapter 4, Borel sigma-algebra, pp. 41–42.
**Statement:** The constructed Borel family is a sigma-algebra.
**Proof:** It is a generated sigma-algebra by construction.
**Formalization:** Every closure law applies to internal sequence graphs. -/
theorem borel_isSigmaAlgebra (T X : V) : IsSigmaAlgebra (borelSets T X) X :=
  generatedSigmaAlgebra_isSigmaAlgebra X T

/-- **Source:** Jech, Chapter 4, Borel carrier bound, p. 41.
**Statement:** Every Borel set is a subset of the space's carrier.
**Proof:** The Borel family is bounded by the carrier power set.
**Formalization:** Gives the explicit ambient-set condition. -/
theorem IsBorel.subset {T X B : V} (hB : IsBorel T X B) : B ⊆ˢ X :=
  (borel_isSigmaAlgebra T X).toIsSetAlgebra.member_subset hB

/-- **Source:** Jech, Chapter 4, Definition 4.10, p. 41.
**Statement:** Every open set is Borel.
**Proof:** Open sets are precisely the generators.
**Formalization:** The topology provides the generator carrier bound. -/
theorem open_isBorel {T X B : V} (hT : IsTopologyOn T X) (hB : B ∈ˢ T) :
    IsBorel T X B := subset_generatedSigmaAlgebra hT.subsets B hB

/-- **Source:** Jech, Chapter 4, Borel complement closure, pp. 41–42.
**Statement:** The relative complement of a Borel set is Borel.
**Proof:** Apply the Borel sigma-algebra's complement law.
**Formalization:** The ambient carrier is explicit. -/
theorem IsBorel.complement {T X B : V} (hB : IsBorel T X B) : IsBorel T X (diff X B) :=
  (borel_isSigmaAlgebra T X).complement_mem hB

/-- **Source:** Jech, Chapter 4, closed Borel sets, pp. 41–42.
**Statement:** Every closed set is Borel.
**Proof:** Its open complement is Borel; complementing again recovers it.
**Formalization:** Uses the closed set's carrier inclusion for double complement. -/
theorem closed_isBorel {T X B : V} (hT : IsTopologyOn T X) (hB : IsClosed T X B) :
    IsBorel T X B := by
  have h := (open_isBorel hT hB.2).complement
  rwa [relativeComplement_involution hB.1] at h

/-- **Source:** Jech, Chapter 4, universal property of Borel sets and the
measurability implication, pp. 41–42.
**Statement:** Every sigma-algebra containing the open sets contains all
Borel sets. **Proof:** Apply minimality of the generated sigma-algebra.
**Formalization:** This is an abstract containment result; no particular
measure or measurable-set family is presumed to exist. -/
theorem borel_minimal {T X A : V} (hA : IsSigmaAlgebra A X) (hT : T ⊆ˢ A) :
    borelSets T X ⊆ˢ A := generatedSigmaAlgebra_minimal hA hT

/-- **Source:** Jech, Chapter 4, countable Borel unions, pp. 41–42.
**Statement:** A union of an internal omega-sequence of Borel sets is Borel.
**Proof:** Apply the defining countable union law of the Borel sigma-algebra.
**Formalization:** The full sequence is an internal set-coded function. -/
theorem borel_countable_union {T X F : V}
    (hF : IsFunctionFrom F omega (borelSets T X)) : IsBorel T X (sUnion (ran F)) :=
  (borel_isSigmaAlgebra T X).countable_union_mem F hF

/-- **Source:** Jech, Chapter 4, countable Borel intersections, pp. 41–42.
**Statement:** An intersection of an internal omega-sequence of Borel sets
is Borel. **Proof:** Use the derived sigma-algebra intersection closure.
**Formalization:** The intersection is taken within the space's carrier. -/
theorem borel_countable_inter {T X F : V}
    (hF : IsFunctionFrom F omega (borelSets T X)) : IsBorel T X (familyInter X (ran F)) :=
  (borel_isSigmaAlgebra T X).countable_inter_mem hF

/-!
## The first countable operations: G delta and F sigma

A **$G_\delta$ set** is a countable intersection of open sets.
An **$F_\sigma$ set** is a countable union of closed sets. Both
are Borel. Complementation exchanges these two forms: the complement
of a $G_\delta$ set is $F_\sigma$, and conversely.
Every open set is $G_\delta$ by using a constant sequence, and every
closed set is $F_\sigma$ in the same way.

<details class="proof" markdown="1">
<summary>Proof of Borelness and complement duality</summary>

Each term of an open or closed sequence is Borel, so sigma-algebra
closure gives the required intersection or union. To complement an
intersection of open sets, form the sequence of their closed relative
complements and apply De Morgan. Complementing a union of closed sets
similarly gives an intersection of open complements. Double
complementation proves the converse characterizations. A constant
omega-sequence has a singleton range, giving the two elementary cases.

</details>

The source postpones the hierarchy of Borel sets indexed by
$\omega_1$ to Chapter 11 and warns that its treatment needs a weak
Choice principle. The constructions here establish the generated
sigma-algebra and these first explicit classes; they do not assume
that hierarchy or a bound on arbitrary construction ranks.
-/

/-- **Source:** Jech, Chapter 4, closed sets and F sigma sets, pp. 40, 42.
**Definition:** The closed-set family consists of the closed carrier
subsets. **Rationale:** Countable sequences of closed sets need an internal
codomain family. **Formalization:** Separation bounds it inside the power set. -/
noncomputable def closedSets (T X : V) : V := sep (power X) (IsClosed T X)

/-- **Source:** Jech, Chapter 4, closed-set collection, pp. 40, 42.
**Statement:** Membership in the closed-set family is exactly closedness.
**Proof:** Closedness already includes the redundant carrier subset bound.
**Formalization:** Identifies the predicate and its internal family. -/
theorem mem_closedSets {T X C : V} : C ∈ˢ closedSets T X ↔ IsClosed T X C :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1, h⟩⟩

/-- **Source:** Jech, Chapter 4, G delta definition, p. 42.
**Definition:** A G delta set is the relative intersection of an internal
omega-sequence of open sets.
**Rationale:** This is the first countable-intersection class beyond openness.
**Formalization:** The sequence's exact domain and open-set codomain are included. -/
def IsGDelta (T X A : V) : Prop :=
  ∃ F, IsFunctionFrom F omega T ∧ A = familyInter X (ran F)

/-- **Source:** Jech, Chapter 4, F sigma definition, p. 42.
**Definition:** An F sigma set is the union of an internal omega-sequence
of closed sets. **Rationale:** This is the complement-dual of G delta.
**Formalization:** Closed sets form an actual bounded codomain family. -/
def IsFSigma (T X A : V) : Prop :=
  ∃ F, IsFunctionFrom F omega (closedSets T X) ∧ A = sUnion (ran F)

/-- **Source:** Jech, Chapter 4, G delta carrier bound, p. 42.
**Statement:** A G delta set is a carrier subset.
**Proof:** It is a relative intersection.
**Formalization:** No nonempty-intersection assumption is used. -/
theorem IsGDelta.subset {T X A : V} (hA : IsGDelta T X A) : A ⊆ˢ X := by
  obtain ⟨F, _, rfl⟩ := hA
  exact familyInter_subset _ _

/-- **Source:** Jech, Chapter 4, F sigma carrier bound, p. 42.
**Statement:** An F sigma set is a carrier subset.
**Proof:** Every closed family member lies in the carrier, so their union does.
**Formalization:** The bound follows from the supplied sequence graph. -/
theorem IsFSigma.subset {T X A : V} (hA : IsFSigma T X A) : A ⊆ˢ X := by
  obtain ⟨F, hF, rfl⟩ := hA
  exact union_subset_iff.mpr (fun B hB => (mem_closedSets.mp (hF.2.2 B hB)).1)

/-- **Source:** Jech, Chapter 4, Borelness of G delta sets, p. 42.
**Statement:** Every G delta set is Borel.
**Proof:** Its open terms are Borel and the Borel sigma-algebra is closed
under countable intersections.
**Formalization:** Reuses the same internal sequence with an enlarged codomain. -/
theorem IsGDelta.borel {T X A : V} (hT : IsTopologyOn T X) (hA : IsGDelta T X A) :
    IsBorel T X A := by
  obtain ⟨F, hF, rfl⟩ := hA
  exact borel_countable_inter ⟨hF.1, hF.2.1, fun B hB => open_isBorel hT (hF.2.2 B hB)⟩

/-- **Source:** Jech, Chapter 4, Borelness of F sigma sets, p. 42.
**Statement:** Every F sigma set is Borel.
**Proof:** Its closed terms are Borel and the Borel sigma-algebra is closed
under countable unions.
**Formalization:** The result uses the actual closed-set sequence witness. -/
theorem IsFSigma.borel {T X A : V} (hT : IsTopologyOn T X) (hA : IsFSigma T X A) :
    IsBorel T X A := by
  obtain ⟨F, hF, rfl⟩ := hA
  exact borel_countable_union ⟨hF.1, hF.2.1,
    fun B hB => closed_isBorel hT (mem_closedSets.mp (hF.2.2 B hB))⟩

/-- **Source:** Jech, Chapter 4, G delta/F sigma complement duality,
p. 42. **Statement:** The relative complement of a G delta set is F sigma.
**Proof:** Map its open sequence to the sequence of closed complements and
apply the relative-intersection De Morgan identity.
**Formalization:** Constructs the complement sequence internally. -/
theorem IsGDelta.complement {T X A : V} (hT : IsTopologyOn T X) (hA : IsGDelta T X A) :
    IsFSigma T X (diff X A) := by
  obtain ⟨F, hF, rfl⟩ := hA
  have hm := mapFamily_isFunctionFrom hF (diff X)
    (fun _ hU => mem_closedSets.mpr (hT.closed_complement hU))
  refine ⟨mapFamily F (diff X), hm, ?_⟩
  rw [relativeComplement_familyInter, mapFamily_range hF.1]

/-- **Source:** Jech, Chapter 4, G delta/F sigma complement duality,
p. 42. **Statement:** The relative complement of an F sigma set is G delta.
**Proof:** Replace its closed sequence by the sequence of open complements
and apply the union De Morgan identity.
**Formalization:** The transformed sequence has the same exact omega domain. -/
theorem IsFSigma.complement {T X A : V} (hA : IsFSigma T X A) :
    IsGDelta T X (diff X A) := by
  obtain ⟨F, hF, rfl⟩ := hA
  have hm := mapFamily_isFunctionFrom hF (diff X)
    (fun _ hU => (mem_closedSets.mp hU).2)
  refine ⟨mapFamily F (diff X), hm, ?_⟩
  rw [relativeComplement_sUnion, mapFamily_range hF.1]

/-- **Source:** Jech, Chapter 4, G delta/F sigma complement correspondence,
p. 42. **Statement:** A carrier subset is G delta exactly when its
complement is F sigma. **Proof:** Apply the two complement constructions
and double complementation.
**Formalization:** The carrier inclusion is explicit for the converse. -/
theorem gDelta_iff_complement_fSigma {T X A : V} (hT : IsTopologyOn T X)
    (hA : A ⊆ˢ X) : IsGDelta T X A ↔ IsFSigma T X (diff X A) := by
  constructor
  · exact IsGDelta.complement hT
  · intro h
    have hc := h.complement
    rwa [relativeComplement_involution hA] at hc

/-- **Source:** Jech, Chapter 4, F sigma/G delta complement correspondence,
p. 42. **Statement:** A carrier subset is F sigma exactly when its
complement is G delta. **Proof:** Complement in each direction and use
the carrier-relative involution law.
**Formalization:** Gives both directions of the duality. -/
theorem fSigma_iff_complement_gDelta {T X A : V} (hT : IsTopologyOn T X)
    (hA : A ⊆ˢ X) : IsFSigma T X A ↔ IsGDelta T X (diff X A) := by
  constructor
  · exact IsFSigma.complement
  · intro h
    have hc := h.complement hT
    rwa [relativeComplement_involution hA] at hc

/-- **Source:** Jech, Chapter 4, elementary G delta/F sigma cases, p. 42.
**Statement:** A constant omega-sequence has singleton range.
**Proof:** Every graph output is the constant, which occurs at position zero.
**Formalization:** Uses the actual nonempty internal omega domain. -/
theorem constant_omega_range (A : V) : ran (graph (omega : V) (fun _ => A)) = sing A := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := mem_ran.mp hy
    exact mem_sing.mpr (kpair_mem_graph.mp hn).2
  · intro hy
    rw [mem_sing.mp hy]
    exact mem_ran.mpr ⟨empty, kpair_mem_graph.mpr ⟨empty_mem_omega, rfl⟩⟩

/-- **Source:** Jech, Chapter 4, elementary countable-intersection cases,
p. 42. **Statement:** The relative intersection of a singleton family
of carrier subsets is its unique member.
**Proof:** Test the unique family member in the universal condition.
**Formalization:** The subset premise removes the otherwise necessary
intersection with the carrier. -/
theorem familyInter_singleton {X A : V} (hA : A ⊆ˢ X) : familyInter X (sing A) = A := by
  apply ext
  intro x
  constructor
  · intro hx
    exact (mem_familyInter.mp hx).2 A (mem_sing.mpr rfl)
  · intro hx
    exact mem_familyInter.mpr ⟨hA x hx, fun B hB => (mem_sing.mp hB).symm ▸ hx⟩

/-- **Source:** Jech, Chapter 4, first Borel classes, p. 42.
**Statement:** Every open set is G delta.
**Proof:** Use its constant omega-sequence and the singleton intersection law.
**Formalization:** The countable sequence is explicitly supplied. -/
theorem open_isGDelta {T X A : V} (hT : IsTopologyOn T X) (hA : A ∈ˢ T) :
    IsGDelta T X A := by
  refine ⟨graph omega (fun _ => A), graph_isFunctionFrom (fun _ _ => hA), ?_⟩
  rw [constant_omega_range, familyInter_singleton (hT.open_subset hA)]

/-- **Source:** Jech, Chapter 4, first Borel classes, p. 42.
**Statement:** Every closed set is F sigma.
**Proof:** Use the constant closed-set sequence, whose union is that set.
**Formalization:** Includes the empty closed set. -/
theorem closed_isFSigma {T X A : V} (hA : IsClosed T X A) : IsFSigma T X A := by
  refine ⟨graph omega (fun _ => A),
    graph_isFunctionFrom (fun _ _ => mem_closedSets.mpr hA), ?_⟩
  rw [constant_omega_range, sUnion_sing]

/-!
## Exercise 4.15: continuous inverse images of Borel sets

**Statement.** If $f:X\to Y$ is continuous and $B$ is Borel in
$Y$, prove that $f^{-1}(B)$ is Borel in $X$. The book's
real-to-real assertion is this statement for the two real topologies.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $\mathcal C$ be the family of subsets $B\subseteq Y$ whose
preimages belong to the Borel sigma-algebra of $X$. This is an
internal family, separated inside $\mathcal P(Y)$.

The whole target belongs to $\mathcal C$, since its preimage is
the whole source. The preimage laws prove closure under complements
and binary unions. For an omega-sequence of members, form the actual
omega-sequence of their preimages. Its union is Borel and equals the
preimage of the original union. Thus $\mathcal C$ is a sigma-algebra.

Continuity puts every target-open set into $\mathcal C$. Minimality
of the target Borel sigma-algebra therefore puts every target Borel set
into $\mathcal C$, which is the desired conclusion.

</details>
-/

/-- **Source:** Jech, Chapter 4, proof of Exercise 4.15, p. 45.
**Definition:** The preimage family consists of target subsets whose
preimages belong to a specified source family.
**Rationale:** It packages the sets for which the desired inverse-image
property holds. **Formalization:** Separation inside the target power set
makes this an actual internal family. -/
noncomputable def preimageFamily (f Y A : V) : V :=
  sep (power Y) (fun B => inverseImage f B ∈ˢ A)

/-- **Source:** Jech, Chapter 4, inverse-image family in Exercise 4.15,
p. 45. **Statement:** Membership means being a target subset with preimage
in the specified source family.
**Proof:** Unpack Separation and power-set membership.
**Formalization:** Keeps the target carrier bound explicit. -/
theorem mem_preimageFamily {f Y A B : V} :
    B ∈ˢ preimageFamily f Y A ↔ B ⊆ˢ Y ∧ inverseImage f B ∈ˢ A := by
  rw [preimageFamily, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 4, sigma-algebra argument in Exercise 4.15,
p. 45. **Statement:** The family of sets with preimages in a source
sigma-algebra is a target sigma-algebra for any function between the carriers.
**Proof:** Preimages preserve whole carriers, relative complements, unions,
and intersections; map countable sequence graphs to their preimage sequences.
**Formalization:** This step does not assume continuity. -/
theorem preimageFamily_isSigmaAlgebra {f X Y A : V} (hf : IsFunctionFrom f X Y)
    (hA : IsSigmaAlgebra A X) : IsSigmaAlgebra (preimageFamily f Y A) Y := by
  refine ⟨⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · refine mem_preimageFamily.mpr ⟨Subset.refl Y, ?_⟩
    rw [preimage_whole hf]
    exact hA.whole_mem
  · intro B C hB hC
    obtain ⟨hBY, hB⟩ := mem_preimageFamily.mp hB
    obtain ⟨hCY, hC⟩ := mem_preimageFamily.mp hC
    refine mem_preimageFamily.mpr
      ⟨fun x hx => (mem_binUnion.mp hx).elim (hBY x) (hCY x), ?_⟩
    rw [preimage_binUnion hf]
    exact hA.union_mem hB hC
  · intro B hB
    refine mem_preimageFamily.mpr ⟨relativeComplement_subset Y B, ?_⟩
    rw [preimage_relativeComplement hf]
    exact hA.complement_mem (mem_preimageFamily.mp hB).2
  · intro F hF
    refine mem_preimageFamily.mpr
      ⟨union_subset_iff.mpr (fun B hB => (mem_preimageFamily.mp (hF.2.2 B hB)).1), ?_⟩
    rw [preimage_sUnion hf, ← mapFamily_range hF.1 (inverseImage f)]
    exact hA.countable_union_mem _ (mapFamily_isFunctionFrom hF (inverseImage f)
      (fun _ hB => (mem_preimageFamily.mp hB).2))

/-- **Source:** Jech, Chapter 4, Exercise 4.15, p. 45.
**Statement:** The inverse image of a Borel set under a continuous function
is Borel. **Proof:** Target sets with Borel preimages form a sigma-algebra
containing the target opens, so contain the target Borel sigma-algebra.
**Formalization:** Source and target are explicit internal carriers with
proved topologies; the real-to-real instance is obtained by specialization. -/
theorem exercise_4_15 {f X TX Y TY B : V} (hTX : IsTopologyOn TX X)
    (hTY : IsTopologyOn TY Y) (hf : IsContinuousFrom f X TX Y TY)
    (hB : IsBorel TY Y B) : IsBorel TX X (inverseImage f B) := by
  have hP := preimageFamily_isSigmaAlgebra hf.1 (borel_isSigmaAlgebra TX X)
  have hopens : TY ⊆ˢ preimageFamily f Y (borelSets TX X) := by
    intro U hU
    exact mem_preimageFamily.mpr ⟨hTY.open_subset hU, open_isBorel hTX (hf.2 U hU)⟩
  exact (mem_preimageFamily.mp (borel_minimal hP hopens B hB)).2

end Jech.Chapter04
