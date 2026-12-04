import Jech.Chapter05.Zorn
import Jech.Chapter03.FiniteCardinals

/-!
# Maximal families determined by finite tests

## The part of the basis argument supplied by Zorn

One of the named applications on page 50 is the existence of a
basis in every vector space. Its maximality argument depends on
a useful general pattern. Independence is tested on finite
collections: a failure is witnessed by finitely many vectors.
This makes unions of increasing families of independent sets
independent, and permits an application of Zorn's lemma.

Before supplying the vector-space operations and checking that
independence has this property, we prove the set-theoretic part.
A family $\mathcal F\subseteq\mathcal P(X)$ has **finite character**
when a subset $A$ of $X$ belongs to $\mathcal F$ exactly when every
finite subset of $A$ does. This definition refers to actual
internal sets, including the family $\mathcal F$ itself.

Finite character has two consequences. First, taking a subset
preserves membership in the family. Second, the union of a
nonempty inclusion-chain of members is again a member. The
second fact rests on a small but essential observation: a finite
subset of a chain union is already contained in one chain
member. There is no need to select a chain member simultaneously
for every finite subset.

<details class="proof" markdown="1">
<summary>Proof of the finite-chain observation</summary>

Induct over the finite subset. The empty subset is contained in
any member of the nonempty chain. If an old finite set is contained
in one member and a new point belongs to another, comparison in
the chain supplies one of those two members containing both.
This proves the assertion using only finite induction.

For the union of a chain in a finite-character family, apply this
observation to any finite subset of the union. It lies in one
chain member and hence belongs to the family by downward closure.
The defining finite-character test now puts the union itself in
the family.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, finite-witness mechanism for the basis application of Zorn, p.50.
**Definition:** An internal family has finite character on X when its members
are subsets of X and membership is equivalent to membership of all finite subfamilies.
**Rationale:** Captures precisely the locality needed for chain-union closure.
**Formalization:** The bounded family and every tested subset are actual sets in V. -/
def HasFiniteCharacter (F X : V) : Prop :=
  F ⊆ˢ power X ∧ ∀ A, A ⊆ˢ X →
    (A ∈ˢ F ↔ ∀ H, H ⊆ˢ A → FiniteSet H → H ∈ˢ F)

/-- **Source:** Jech, Chapter 5, finite-chain step in the basis application, p.50.
**Statement:** A finite subset of a nonempty inclusion-chain's union
is contained in one member of that chain.
**Proof:** Finite induction; at a successor step compare the previous
containing member with a member containing the new point.
**Formalization:** Requires no Choice, and retains the nonempty-chain boundary. -/
theorem finite_subset_of_chain_union {C H : V}
    (hne : ∃ A, A ∈ˢ C)
    (hchain : ∀ A, A ∈ˢ C → ∀ B, B ∈ˢ C → A ⊆ˢ B ∨ B ⊆ˢ A)
    (hfin : FiniteSet H) (hHU : H ⊆ˢ sUnion C) :
    ∃ A, A ∈ˢ C ∧ H ⊆ˢ A := by
  apply finiteSet_induction
    (fun H => H ⊆ˢ sUnion C → ∃ A, A ∈ˢ C ∧ H ⊆ˢ A) ?_ ?_ hfin hHU
  · intro _
    obtain ⟨A, hA⟩ := hne
    exact ⟨A, hA, empty_subset A⟩
  · intro K x _ ih hKU
    obtain ⟨A, hA, hKA⟩ := ih (fun y hy => hKU y (mem_binUnion.mpr (Or.inl hy)))
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp
      (hKU x (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))
    rcases hchain A hA B hB with hAB | hBA
    · refine ⟨B, hB, ?_⟩
      intro y hy
      rcases mem_binUnion.mp hy with hy | hy
      · exact hAB y (hKA y hy)
      · exact (mem_sing.mp hy).symm ▸ hxB
    · refine ⟨A, hA, ?_⟩
      intro y hy
      rcases mem_binUnion.mp hy with hy | hy
      · exact hKA y hy
      · exact (mem_sing.mp hy).symm ▸ hBA x hxB

/-- **Source:** Jech, Chapter 5, hereditary independence in the basis application, p.50.
**Statement:** A subset of a member of a finite-character family is again a member.
**Proof:** Every finite test in the smaller set is also a finite test in the larger one.
**Formalization:** Uses the defining equivalence in both directions. -/
theorem HasFiniteCharacter.downwards {F X A H : V}
    (hF : HasFiniteCharacter F X) (hA : A ∈ˢ F) (hHA : H ⊆ˢ A) : H ∈ˢ F := by
  have hAX := mem_power.mp (hF.1 A hA)
  apply (hF.2 H (Subset.trans hHA hAX)).mpr
  intro K hKH hfin
  exact (hF.2 A hAX).mp hA K (Subset.trans hKH hHA) hfin

/-- **Source:** Jech, Chapter 5, chain closure in the basis application, p.50.
**Statement:** The union of a nonempty inclusion-chain of members
of a finite-character family is itself a member.
**Proof:** Each finite subset lies in one chain member, so it passes
the finite-character test by downward closure.
**Formalization:** This supplies the actual union used as Zorn's upper bound. -/
theorem HasFiniteCharacter.chain_union {F X C : V}
    (hF : HasFiniteCharacter F X) (hCF : C ⊆ˢ F) (hne : ∃ A, A ∈ˢ C)
    (hchain : ∀ A, A ∈ˢ C → ∀ B, B ∈ˢ C → A ⊆ˢ B ∨ B ⊆ˢ A) :
    sUnion C ∈ˢ F := by
  have hUX : sUnion C ⊆ˢ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_power.mp (hF.1 A (hCF A hA)) x hxA
  apply (hF.2 (sUnion C) hUX).mpr
  intro H hHU hfin
  obtain ⟨A, hA, hHA⟩ := finite_subset_of_chain_union hne hchain hfin hHU
  exact hF.downwards (hCF A hA) hHA

/-!
## Extending a specified member to a maximal one

We need more than the existence of some maximal member: an
independent set already chosen should extend to a basis. Restrict
the poset to members of the finite-character family that contain
that initial set. The initial set makes the poset nonempty. A
chain union is still a member of the family and still contains
the initial set, so it is an upper bound in this restricted poset.

<details class="proof" markdown="1">
<summary>Proof of maximal extension</summary>

Order the separated family of extensions by proper inclusion.
This is a strict partial order on an actual set. For each nonempty
chain use its union. Chain closure was proved above; one member
of the chain witnesses that the union contains the prescribed
initial set. The internal version of Zorn's lemma supplies a
maximal extension. Any larger member of the original family
would still contain the initial set, contradicting this
maximality. Choice occurs exactly in the appeal to Zorn.

</details>
-/

/-- **Source:** Jech, Chapter 5, maximal-extension mechanism for named Zorn applications, p.50.
**Statement:** Under AC every member of a finite-character family extends
to an inclusion-maximal member of that family.
**Proof:** Apply internal Zorn to the separated family of extensions,
using the proved chain-union upper bound.
**Formalization:** The maximal set is an actual member of the given internal family.
**Axiom note:** AC is exposed solely through the previously proved Zorn theorem. -/
theorem HasFiniteCharacter.maximal_extension {F X A : V}
    (hAC : AxiomOfChoice V) (hF : HasFiniteCharacter F X) (hA : A ∈ˢ F) :
    ∃ B, B ∈ˢ F ∧ A ⊆ˢ B ∧ ∀ C, C ∈ˢ F → B ⊆ˢ C → C = B := by
  classical
  let P := sep F (fun B => A ⊆ˢ B)
  let r := fun B C : V => B ⊆ˢ C ∧ B ≠ C
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro B C D _ _ _ hBC hCD
    refine ⟨Subset.trans hBC.1 hCD.1, ?_⟩
    intro he
    exact hBC.2 (Subset.antisymm hBC.1 (he.symm ▸ hCD.1))
  have hAP : A ∈ˢ P := mem_sep.mpr ⟨hA, Subset.refl _⟩
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hchain : ∀ B, B ∈ˢ C → ∀ D, D ∈ˢ C → B ⊆ˢ D ∨ D ⊆ˢ B := by
      intro B hB D hD
      rcases hC.2.2.trichotomy hB hD with hBD | he | hDB
      · exact Or.inl hBD.1
      · exact Or.inl (he ▸ Subset.refl B)
      · exact Or.inr hDB.1
    have hUF := hF.chain_union (fun B hB => (mem_sep.mp (hC.1 B hB)).1)
      hC.2.1 hchain
    have hAU : A ⊆ˢ sUnion C := by
      obtain ⟨B, hB⟩ := hC.2.1
      exact fun x hx => mem_sUnion.mpr ⟨B, hB, (mem_sep.mp (hC.1 B hB)).2 x hx⟩
    refine ⟨sUnion C, mem_sep.mpr ⟨hUF, hAU⟩, ?_⟩
    intro B hB
    by_cases he : B = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨fun x hx => mem_sUnion.mpr ⟨B, hB, hx⟩, he⟩
  obtain ⟨B, hBP, hm⟩ := zorn hAC hr ⟨A, hAP⟩ hchains
  refine ⟨B, (mem_sep.mp hBP).1, (mem_sep.mp hBP).2, ?_⟩
  intro C hCF hBC
  apply Classical.byContradiction
  intro hne
  exact hm C (mem_sep.mpr ⟨hCF, Subset.trans (mem_sep.mp hBP).2 hBC⟩)
    ⟨hBC, Ne.symm hne⟩

end Jech.Chapter05
