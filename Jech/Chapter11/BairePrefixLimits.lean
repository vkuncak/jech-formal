import Jech.Chapter11.CylinderImageChildren

/-!
# Joining compatible finite prefixes

The separation proof will construct a pair of finite prefixes at
every natural stage. At stage $n$ each prefix has domain exactly $n$,
and the next stage extends it by one coordinate. Their unions are
therefore actual Baire points, with the original prefixes recovered
exactly by restriction.

This is a useful distinction from an unspecified dependent sequence
of choices. Once a deterministic successor rule has been given,
ordinary recursion constructs all stages, Replacement collects them,
and Union joins their compatible graph pairs. The lemmas below
verify that construction directly.

<details class="proof" markdown="1">
<summary>Proof that the union is a Baire point</summary>

Successive inclusion implies inclusion between any two naturally
ordered stages. Two pairs in the union occur together in the later
of their stages, where functionality gives a unique output. Every
input in the union belongs to a finite natural domain. Conversely,
the input $n$ already belongs to the stage of length $n+1$. Thus the
union has domain exactly omega and all its values are natural.
Each stage is a subgraph of the union with its exact finite domain,
so restriction of the union recovers that stage.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, nested finite approximations in Lemma 11.11, p.146.
**Statement:** Successive inclusions of a natural-indexed family imply inclusion between all earlier and later natural stages.
**Proof:** Induct on the later external numeral, using its proved internal natural interpretation.
**Formalization:** The actual values remain sets indexed by the canonical natural ordinals. -/
theorem naturalPrefixStage_mono (F : V → V)
    (hstep : ∀ n, n ∈ˢ (omega : V) → F n ⊆ˢ F (vsucc n)) {m n : Nat} (hmn : m ≤ n) :
    F (vnat m) ⊆ˢ F (vnat n) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Subset.refl _
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with h | h
    · exact Subset.trans (ih h) (hstep _ (vnat_mem_omega n))
    · subst m
      exact Subset.refl _

/-- **Source:** Jech, infinite branches assembled in Lemma 11.11, p.146.
**Definition:** The limit of a natural family of finite prefixes is the union of all its actual stage graphs.
**Rationale:** Joins compatible finite information into one infinite graph.
**Formalization:** Replacement over omega and Union form a set in the original universe. -/
noncomputable def finitePrefixLimit (F : V → V) : V := sUnion (image F omega)

/-- **Source:** Jech, membership in the branch union in Lemma 11.11, p.146.
**Statement:** A pair lies in the limit graph exactly when it lies in one natural stage.
**Proof:** Expand the image and union memberships.
**Formalization:** Retains the actual internal natural witness. -/
theorem mem_finitePrefixLimit {F : V → V} {p : V} : p ∈ˢ finitePrefixLimit F ↔
    ∃ n, n ∈ˢ (omega : V) ∧ p ∈ˢ F n := by
  constructor
  · intro hp
    obtain ⟨A, hA, hpA⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact ⟨n, hn, hpA⟩
  · rintro ⟨n, hn, hp⟩
    exact mem_sUnion.mpr ⟨F n, mem_image.mpr ⟨n, hn, rfl⟩, hp⟩

/-- **Source:** Jech, the actual branches in Lemma 11.11, p.146.
**Statement:** An extending family whose nth graph is a function from n to omega has a Baire-point union.
**Proof:** Compare the stages containing any two pairs for functionality;
the exact finite domains exhaust omega, and each range is already bounded by omega.
**Formalization:** Verifies the complete internal function specification, without an infinite-choice premise. -/
theorem finitePrefixLimit_baire (F : V → V)
    (hF : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (F n) n omega)
    (hstep : ∀ n, n ∈ˢ (omega : V) → F n ⊆ˢ F (vsucc n)) :
    finitePrefixLimit F ∈ˢ (baireSpace : V) := by
  apply mem_baireSpace.mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, hp⟩ := mem_finitePrefixLimit.mp hp
    exact (hF n hn).1.1 p hp
  · intro i y z hy hz
    obtain ⟨n, hn, hy⟩ := mem_finitePrefixLimit.mp hy
    obtain ⟨m, hm, hz⟩ := mem_finitePrefixLimit.mp hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hm
    rcases Nat.le_total n m with h | h
    · exact (hF _ (vnat_mem_omega m)).1.2 i y z
        (naturalPrefixStage_mono F hstep h _ hy) hz
    · exact (hF _ (vnat_mem_omega n)).1.2 i y z hy
        (naturalPrefixStage_mono F hstep h _ hz)
  · apply ext
    intro i
    constructor
    · intro hi
      obtain ⟨y, hy⟩ := mem_dom.mp hi
      obtain ⟨n, hn, hy⟩ := mem_finitePrefixLimit.mp hy
      exact ordinal_omega.transitive _ _ hn ((hF n hn).2.1 ▸ mem_dom.mpr ⟨y, hy⟩)
    · intro hi
      have hnext := hF (vsucc i) (vsucc_mem_omega hi)
      exact mem_dom.mpr ⟨value (F (vsucc i)) i, mem_finitePrefixLimit.mpr
        ⟨vsucc i, vsucc_mem_omega hi,
          pair_value_mem hnext.1 (hnext.2.1.symm ▸ self_mem_vsucc i)⟩⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    obtain ⟨n, hn, hi⟩ := mem_finitePrefixLimit.mp hi
    exact (hF n hn).2.2 y (mem_ran.mpr ⟨i, hi⟩)

/-- **Source:** Jech, exact finite approximations of the branches in Lemma 11.11, p.146.
**Statement:** Restricting the constructed limit to length n recovers the original nth stage.
**Proof:** That stage is a finite subgraph of the Baire union and has exactly the specified domain.
**Formalization:** Gives equality of actual graphs, not only agreement of informal coordinate lists. -/
theorem finitePrefixLimit_prefix (F : V → V)
    (hF : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (F n) n omega)
    (hstep : ∀ n, n ∈ˢ (omega : V) → F n ⊆ˢ F (vsucc n))
    {n : V} (hn : n ∈ˢ (omega : V)) :
    bairePrefix (finitePrefixLimit F) n = F n :=
  bairePrefix_eq_of_subset (hF n hn) (finitePrefixLimit_baire F hF hstep) hn
    (fun _ hp => mem_finitePrefixLimit.mpr ⟨n, hn, hp⟩)

/-- **Source:** Jech, simultaneous refinement of input neighborhoods in Lemma 11.11, p.146.
**Statement:** A longer restriction contains every earlier restriction.
**Proof:** Restricting twice to nested domains equals the smaller restriction.
**Formalization:** Valid for arbitrary graph inputs and explicit inclusion of the length domains. -/
theorem bairePrefix_length_mono (f : V) {m n : V} (hmn : m ⊆ˢ n) :
    bairePrefix f m ⊆ˢ bairePrefix f n := by
  change restrict f m ⊆ˢ restrict f n
  rw [← restrict_restrict_subset f hmn]
  exact restrict_subset _ _

end Jech.Chapter11
