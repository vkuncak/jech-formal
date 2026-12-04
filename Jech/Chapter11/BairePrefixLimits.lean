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
ordinary recursion constructs the graph of all stages, and Union joins
the compatible graph pairs in its range. The lemmas below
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
**Proof:** Induct on the later natural ordinal and use its successor membership law.
**Formalization:** Both stages and their ordering are expressed in the canonical internal omega. -/
theorem naturalPrefixStage_mono (F : V → V)
    (hstep : ∀ n, n ∈ˢ (omega : V) → F n ⊆ˢ F (vsucc n)) {m n : V}
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    F m ⊆ˢ F n := by
  refine natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n → F m ⊆ˢ F n) ?_ ?_ hn m hm hmn
  · intro m hm hm0
    rcases ((ordinal_natural hm).subset_iff (ordinal_natural (empty_mem_omega (V := V)))).mp hm0 with rfl | h
    · exact Subset.refl _
    · exact (not_mem_empty _ h).elim
  · intro n hn ih m hm hmn
    rcases ((ordinal_natural hm).subset_iff (ordinal_natural hn).succ).mp hmn with rfl | h
    · exact Subset.refl _
    · rcases mem_vsucc.mp h with hmₙ | rfl
      · exact Subset.trans (ih m hm ((ordinal_natural hn).subset_of_mem hmₙ)) (hstep n hn)
      · exact hstep _ hn

/-- **Source:** Jech, infinite branches assembled in Lemma 11.11, p.146.
**Definition:** The limit of an internal sequence of finite prefixes is the union of its range.
**Rationale:** Joins compatible finite information into one infinite graph.
**Formalization:** The prefixes are values of a set-coded graph with domain omega. -/
noncomputable def finitePrefixLimit (F : V) : V := sUnion (ran F)

/-- **Source:** Jech, membership in the branch union in Lemma 11.11, p.146.
**Statement:** A pair lies in the limit graph exactly when it lies in one natural stage.
**Proof:** Expand Union membership and read the index of a range member using the sequence graph.
**Formalization:** Retains the actual internal natural witness. -/
theorem mem_finitePrefixLimit {F p : V} (hF : IsSequence F (omega : V)) :
    p ∈ˢ finitePrefixLimit F ↔ ∃ n, n ∈ˢ (omega : V) ∧ p ∈ˢ value F n := by
  constructor
  · intro hp
    obtain ⟨A, hA, hpA⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hF).mp hA
    exact ⟨n, hn, hpA⟩
  · rintro ⟨n, hn, hp⟩
    exact mem_sUnion.mpr ⟨value F n, (sequence_enumerates_range hF).mpr ⟨n, hn, rfl⟩, hp⟩

/-- **Source:** Jech, the actual branches in Lemma 11.11, p.146.
**Statement:** An extending sequence whose nth graph is a function from n to omega has a Baire-point union.
**Proof:** Compare the stages containing any two pairs for functionality.
The exact finite domains exhaust omega, and each range is already bounded by omega.
**Formalization:** Verifies the complete internal function specification. -/
theorem finitePrefixLimit_baire {F : V} (hF : IsSequence F (omega : V))
    (hstage : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (value F n) n omega)
    (hstep : ∀ n, n ∈ˢ (omega : V) → value F n ⊆ˢ value F (vsucc n)) :
    finitePrefixLimit F ∈ˢ (baireSpace : V) := by
  apply mem_baireSpace.mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, hp⟩ := (mem_finitePrefixLimit hF).mp hp
    exact (hstage n hn).1.1 p hp
  · intro i y z hy hz
    obtain ⟨n, hn, hy⟩ := (mem_finitePrefixLimit hF).mp hy
    obtain ⟨m, hm, hz⟩ := (mem_finitePrefixLimit hF).mp hz
    rcases (ordinal_natural hn).trichotomy (ordinal_natural hm) with h | rfl | h
    · exact (hstage m hm).1.2 i y z
        (naturalPrefixStage_mono (value F) hstep hn hm ((ordinal_natural hm).subset_of_mem h) _ hy) hz
    · exact (hstage n hn).1.2 i y z hy hz
    · exact (hstage n hn).1.2 i y z hy
        (naturalPrefixStage_mono (value F) hstep hm hn ((ordinal_natural hn).subset_of_mem h) _ hz)
  · apply ext
    intro i
    constructor
    · intro hi
      obtain ⟨y, hy⟩ := mem_dom.mp hi
      obtain ⟨n, hn, hy⟩ := (mem_finitePrefixLimit hF).mp hy
      exact ordinal_omega.transitive _ _ hn ((hstage n hn).2.1 ▸ mem_dom.mpr ⟨y, hy⟩)
    · intro hi
      have hnext := hstage (vsucc i) (vsucc_mem_omega hi)
      exact mem_dom.mpr ⟨value (value F (vsucc i)) i, (mem_finitePrefixLimit hF).mpr
        ⟨vsucc i, vsucc_mem_omega hi,
          pair_value_mem hnext.1 (hnext.2.1.symm ▸ self_mem_vsucc i)⟩⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    obtain ⟨n, hn, hi⟩ := (mem_finitePrefixLimit hF).mp hi
    exact (hstage n hn).2.2 y (mem_ran.mpr ⟨i, hi⟩)

/-- **Source:** Jech, exact finite approximations of the branches in Lemma 11.11, p.146.
**Statement:** Restricting the constructed limit to length n recovers the original nth stage.
**Proof:** That stage is a finite subgraph of the Baire union and has exactly the specified domain.
**Formalization:** Gives equality of the restricted graph and the stage graph. -/
theorem finitePrefixLimit_prefix {F : V} (hF : IsSequence F (omega : V))
    (hstage : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (value F n) n omega)
    (hstep : ∀ n, n ∈ˢ (omega : V) → value F n ⊆ˢ value F (vsucc n))
    {n : V} (hn : n ∈ˢ (omega : V)) :
    bairePrefix (finitePrefixLimit F) n = value F n :=
  bairePrefix_eq_of_subset (hstage n hn) (finitePrefixLimit_baire hF hstage hstep) hn
    (fun _ hp => (mem_finitePrefixLimit hF).mpr ⟨n, hn, hp⟩)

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
