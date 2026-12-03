import Jech.Chapter09.FiniteSubsets
import Jech.Chapter04.CompactCovers
import Jech.Chapter03.OrdinalSelections

/-!
# Finite changes of infinite sequences

## The equivalence relation behind the infinite-arity obstruction

For two sequences with domain $\omega$, write $s\equiv t$ when
they disagree at only finitely many positions. Equivalently, their
values agree at every position beyond some natural bound. This is
an equivalence relation: a bound for two successive comparisons is
the larger of their two bounds.

Exercise 9.4 uses one representative from each equivalence class.
The classes below are actual subsets of a supplied sequence carrier,
and their family is an actual Replacement image. Selecting one member
of each class is the precise point at which Choice enters. Once
selected, equivalent sequences have the same representative.

We also construct the exact number of differing coordinates. Count
the differences before the least bound beyond which agreement is
permanent. An internal finite-size bijection proves that this natural
number counts the whole disagreement set, not just a convenient
initial part of it.

<details class="proof" markdown="1">
<summary>Counting finite changes</summary>

At the next natural coordinate, the disagreement set either stays
unchanged or acquires that one new coordinate. The corresponding
count therefore stays unchanged or increases by one. Induction,
using the previously proved bijection for adjoining a new point,
identifies the count with the finite cardinality of the separated
set of positions. Beyond an eventual-agreement bound there are no
additional differences.

If one changes a position where the old sequence agrees with its
representative, and leaves every other position alone, exactly one
new point is adjoined to that disagreement set. The new count is
the successor of the old count, so its parity changes. The agreement
condition at the changed coordinate is essential: two arbitrary
different values could both differ from the representative.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, Exercise 9.4, p.122.
**Definition:** Two omega-sequences eventually agree when all their values beyond one natural position coincide.
**Rationale:** This is the bounded form of the source's finite-disagreement relation.
**Formalization:** Values are evaluated at the actual natural codes; graph typing is supplied by applications. -/
def EventuallyEqualOmega (f g : V) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → value f (vnat n) = value g (vnat n)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equivalence relation.
**Statement:** Every sequence eventually agrees with itself.
**Proof:** Zero is an agreement bound.
**Formalization:** Requires no graph hypotheses or Choice. -/
theorem EventuallyEqualOmega.refl (f : V) : EventuallyEqualOmega f f :=
  ⟨0, fun _ _ => rfl⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equivalence relation.
**Statement:** Eventual agreement is symmetric.
**Proof:** Reverse each equality after the same bound.
**Formalization:** The original bound is retained. -/
theorem EventuallyEqualOmega.symm {f g : V} (h : EventuallyEqualOmega f g) :
    EventuallyEqualOmega g f := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => (hN n hn).symm⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equivalence relation.
**Statement:** Eventual agreement is transitive.
**Proof:** Beyond the maximum of two bounds, compose the corresponding equalities.
**Formalization:** A single natural maximum supplies an explicit bound. -/
theorem EventuallyEqualOmega.trans {f g h : V}
    (hfg : EventuallyEqualOmega f g) (hgh : EventuallyEqualOmega g h) :
    EventuallyEqualOmega f h := by
  obtain ⟨N, hN⟩ := hfg
  obtain ⟨M, hM⟩ := hgh
  exact ⟨max N M, fun n hn => (hN n (by omega)).trans (hM n (by omega))⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.4, finite disagreement positions.
**Definition:** The disagreement set consists of the actual natural coordinates at which two graphs have unequal values.
**Rationale:** This is the internal set whose finite cardinality determines the color.
**Formalization:** Separation is bounded by omega. -/
noncomputable def omegaDisagreement (f g : V) : V :=
  sep omega (fun n => value f n ≠ value g n)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, comparison of the two relation forms.
**Statement:** Eventual agreement is equivalent to finiteness of the actual disagreement set.
**Proof:** A tail bound contains all differences in a finite ordinal; conversely every finite subset of omega has a natural upper bound.
**Formalization:** This proves the exact bridge to the printed equivalence relation without Choice. -/
theorem eventuallyEqualOmega_iff_finite {f g : V} :
    EventuallyEqualOmega f g ↔ FiniteSet (omegaDisagreement f g) := by
  constructor
  · rintro ⟨N, hN⟩
    apply finiteSet_subset (natural_finiteSet (vnat_mem_omega N))
    intro x hx
    obtain ⟨hxω, hne⟩ := mem_sep.mp hx
    have hn : naturalValue x < N := by
      apply Classical.byContradiction
      intro hbad
      have he := hN (naturalValue x) (by omega)
      rw [vnat_naturalValue hxω] at he
      exact hne he
    exact (vnat_naturalValue hxω) ▸ vnat_mem_vnat_of_lt hn
  · intro hfin
    obtain ⟨N, hN, hbound⟩ := finite_naturals_bounded hfin sep_subset
    refine ⟨naturalValue N, ?_⟩
    intro n hn
    apply Classical.byContradiction
    intro hne
    have hm := hbound (vnat n) (mem_sep.mpr ⟨vnat_mem_omega n, hne⟩)
    rw [← vnat_naturalValue hN] at hm
    have hlt := finiteOrdinal_mem_iff.mp hm
    omega

/-- **Source:** Jech, Chapter 9, Exercise 9.4, canonical counting bound.
**Definition:** The least natural agreement bound is the least N after which all coordinate values agree.
**Rationale:** Leastness avoids an arbitrary selection among bounds.
**Formalization:** The value is totalized if there is no bound; specifications assume eventual agreement. -/
noncomputable def omegaAgreementBound (f g : V) : V :=
  ordinalLeast omega (fun N => ∀ n : Nat, naturalValue N ≤ n →
    value f (vnat n) = value g (vnat n))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the finite-count bound.
**Statement:** Eventual agreement gives a natural least bound and agreement at every later coded coordinate.
**Proof:** Apply ordinal leastness to the nonempty separated set of natural bounds.
**Formalization:** This is a unique least selection, with no set-theoretic Choice. -/
theorem omegaAgreementBound_spec {f g : V} (h : EventuallyEqualOmega f g) :
    omegaAgreementBound f g ∈ˢ omega ∧
      ∀ n : Nat, naturalValue (omegaAgreementBound f g) ≤ n →
        value f (vnat n) = value g (vnat n) := by
  obtain ⟨N, hN⟩ := h
  have hs := ordinalLeast_spec ordinal_omega
    (fun b : V => ∀ n : Nat, naturalValue b ≤ n → value f (vnat n) = value g (vnat n))
    ⟨vnat N, vnat_mem_omega N, by simpa only [naturalValue_vnat] using hN⟩
  exact ⟨hs.1, hs.2.1⟩

private noncomputable def differencePrefixCount (f g : V) (N : Nat) : Nat :=
  Nat.rec 0 (fun n c => c + if value f (vnat n) = value g (vnat n) then 0 else 1) N

private theorem differencePrefixCount_succ (f g : V) (N : Nat) :
    differencePrefixCount f g (N + 1) = differencePrefixCount f g N +
      (if value f (vnat N) = value g (vnat N) then 0 else 1) := rfl

private theorem differencePrefixCount_size (f g : V) (N : Nat) :
    HasSize (sep (vnat N) (fun n => value f n ≠ value g n))
      (vnat (differencePrefixCount f g N)) := by
  induction N with
  | zero =>
    have he : sep (vnat 0 : V) (fun n => value f n ≠ value g n) = empty := by
      apply ext
      intro x
      constructor
      · intro hx
        exact (not_mem_empty x (mem_sep.mp hx).1).elim
      · intro hx
        exact (not_mem_empty x hx).elim
    rw [he]
    exact empty_hasSize_zero
  | succ N ih =>
    rw [differencePrefixCount_succ]
    by_cases hv : value f (vnat N) = value g (vnat N)
    · rw [ite_eq_left hv, Nat.add_zero]
      have he : sep (vnat (N + 1) : V) (fun n => value f n ≠ value g n) =
          sep (vnat N) (fun n => value f n ≠ value g n) := by
        apply ext
        intro x
        change (x ∈ˢ sep (vsucc (vnat N)) _) ↔ _
        simp only [mem_sep, mem_vsucc]
        constructor
        · rintro ⟨hx | he, hne⟩
          · exact ⟨hx, hne⟩
          · exact (hne (he ▸ hv)).elim
        · rintro ⟨hx, hne⟩
          exact ⟨Or.inl hx, hne⟩
      exact he.symm ▸ ih
    · rw [ite_eq_right hv]
      have he : sep (vnat (N + 1) : V) (fun n => value f n ≠ value g n) =
          binUnion (sep (vnat N) (fun n => value f n ≠ value g n)) (sing (vnat N)) := by
        apply ext
        intro x
        change (x ∈ˢ sep (vsucc (vnat N)) _) ↔ _
        simp only [mem_sep, mem_vsucc, mem_binUnion, mem_sing]
        constructor
        · rintro ⟨hx | he, hne⟩
          · exact Or.inl ⟨hx, hne⟩
          · exact Or.inr he
        · rintro (⟨hx, hne⟩ | he)
          · exact ⟨Or.inl hx, hne⟩
          · exact ⟨Or.inr he, he ▸ hv⟩
      rw [he]
      exact hasSize_adjoin ih (vnat_mem_omega _) (fun h =>
        natural_not_mem_self (vnat_mem_omega N) (mem_sep.mp h).1)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, parity of finite disagreement.
**Definition:** Count unequal coordinate values before the least permanent-agreement bound.
**Rationale:** Every difference is included and no later coordinate contributes.
**Formalization:** The next theorem identifies this arithmetic count with an actual internal finite-size witness. -/
noncomputable def omegaDifferenceCount (f g : V) : Nat :=
  differencePrefixCount f g (naturalValue (omegaAgreementBound f g))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, exact finite disagreement count.
**Statement:** For eventually equal graphs, the whole disagreement set has the stated coded natural size.
**Proof:** The permanent-agreement bound identifies it with its finite prefix, whose size was proved by adjoining one new coordinate at a time.
**Formalization:** This gives an actual internal bijection witnessing the count. -/
theorem omegaDifferenceCount_size {f g : V} (h : EventuallyEqualOmega f g) :
    HasSize (omegaDisagreement f g) (vnat (omegaDifferenceCount f g)) := by
  let N := naturalValue (omegaAgreementBound f g)
  have he : omegaDisagreement f g = sep (vnat N) (fun n => value f n ≠ value g n) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxω, hne⟩ := mem_sep.mp hx
      have hn : naturalValue x < N := by
        apply Classical.byContradiction
        intro hbad
        have heq := (omegaAgreementBound_spec h).2 (naturalValue x) (by omega)
        rw [vnat_naturalValue hxω] at heq
        exact hne heq
      exact mem_sep.mpr ⟨(vnat_naturalValue hxω) ▸ vnat_mem_vnat_of_lt hn, hne⟩
    · intro hx
      obtain ⟨hxN, hne⟩ := mem_sep.mp hx
      exact mem_sep.mpr ⟨ordinal_omega.transitive _ _ (vnat_mem_omega N) hxN, hne⟩
  rw [he]
  exact differencePrefixCount_size f g N

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the parity-changing step.
**Statement:** Changing one position which formerly agreed with a reference adds exactly one to the finite disagreement count.
**Proof:** The new disagreement set is the old one with that previously absent natural coordinate adjoined; uniqueness of finite size identifies the new count.
**Formalization:** The comparison and the single changed coordinate are explicit, so the source's parity step has its necessary agreement hypothesis. -/
theorem omegaDifferenceCount_single_change {f g r : V} {j : Nat}
    (hfr : EventuallyEqualOmega f r) (hgr : EventuallyEqualOmega g r)
    (hagree : value f (vnat j) = value r (vnat j))
    (hchange : value g (vnat j) ≠ value r (vnat j))
    (hother : ∀ n : Nat, n ≠ j → value g (vnat n) = value f (vnat n)) :
    omegaDifferenceCount g r = omegaDifferenceCount f r + 1 := by
  have he : omegaDisagreement g r = binUnion (omegaDisagreement f r) (sing (vnat j)) := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxω, hxne⟩ := mem_sep.mp hx
      by_cases hj : naturalValue x = j
      · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr
          ((vnat_naturalValue hxω).symm.trans (congrArg vnat hj))))
      · apply mem_binUnion.mpr
        apply Or.inl
        apply mem_sep.mpr
        refine ⟨hxω, ?_⟩
        have hh := hother (naturalValue x) hj
        rw [vnat_naturalValue hxω] at hh
        exact fun hbad => hxne (hh.trans hbad)
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · obtain ⟨hxω, hxne⟩ := mem_sep.mp hx
        have hj : naturalValue x ≠ j := by
          intro heq
          have hxx : x = vnat j := (vnat_naturalValue hxω).symm.trans (congrArg vnat heq)
          exact hxne (hxx ▸ hagree)
        have hh := hother (naturalValue x) hj
        rw [vnat_naturalValue hxω] at hh
        exact mem_sep.mpr ⟨hxω, fun hbad => hxne (hh.symm.trans hbad)⟩
      · have heq := mem_sing.mp hx
        exact heq ▸ mem_sep.mpr ⟨vnat_mem_omega j, hchange⟩
  have hold := omegaDifferenceCount_size hfr
  have hnew := hasSize_adjoin hold (vnat_mem_omega _)
    (fun h => (mem_sep.mp h).2 hagree)
  rw [← he] at hnew
  have hcodes := hasSize_unique (vnat_mem_omega (omegaDifferenceCount g r))
    (vnat_mem_omega (omegaDifferenceCount f r + 1)) (omegaDifferenceCount_size hgr) hnew
  have hh := congrArg naturalValue hcodes
  simpa only [naturalValue_vnat] using hh

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equivalence classes.
**Definition:** A finite-change class contains exactly the members of the supplied carrier eventually equal to its specified sequence.
**Rationale:** Bounding by the sequence carrier makes each class an actual set.
**Formalization:** Separation uses the already proved finite-change equivalence relation. -/
noncomputable def omegaChangeClass (S f : V) : V :=
  sep S (EventuallyEqualOmega f)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equality of classes.
**Statement:** Eventually equal sequences determine exactly the same class in any fixed carrier.
**Proof:** Symmetry and transitivity convert membership in either separated class to membership in the other.
**Formalization:** The conclusion is equality of actual sets. -/
theorem omegaChangeClass_eq {S f g : V} (h : EventuallyEqualOmega f g) :
    omegaChangeClass S f = omegaChangeClass S g := by
  apply ext
  intro x
  simp only [omegaChangeClass, mem_sep]
  exact ⟨fun hx => ⟨hx.1, h.symm.trans hx.2⟩,
    fun hx => ⟨hx.1, h.trans hx.2⟩⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.4, representative selection.
**Definition:** A representative graph sends each carrier sequence to an equivalent carrier sequence and is constant on each finite-change class.
**Rationale:** Class constancy is what makes a later single-coordinate modification comparable with the same reference sequence.
**Formalization:** Function type, eventual agreement, and constancy are all explicit graph properties. -/
def IsOmegaChangeRepresentative (R S : V) : Prop :=
  IsFunctionFrom R S S ∧
    (∀ f, f ∈ˢ S → EventuallyEqualOmega f (value R f)) ∧
    ∀ f, f ∈ˢ S → ∀ g, g ∈ˢ S → EventuallyEqualOmega f g → value R f = value R g

/-- **Source:** Jech, Chapter 9, Exercise 9.4, selecting one representative in each class.
**Statement:** Under explicit Choice, every internal sequence carrier admits an actual class-constant representative graph.
**Proof:** Form the actual image family of nonempty finite-change classes, select a member of each class with the bounded choice theorem, and compose that selector with the class map.
**Formalization:** This is the sole simultaneous selection used in the infinite-arity coloring.
**Axiom note:** The choice assumption is supplied as an explicit parameter. -/
theorem omegaChange_representatives (hAC : AxiomOfChoice V) (S : V) :
    ∃ R : V, IsOmegaChangeRepresentative R S := by
  let C := image (omegaChangeClass S) S
  have hne : ∀ X, X ∈ˢ C → ∃ f, f ∈ˢ S ∧ f ∈ˢ X := by
    intro X hX
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hX
    exact ⟨f, hf, mem_sep.mpr ⟨hf, EventuallyEqualOmega.refl f⟩⟩
  obtain ⟨q, hq, hselect⟩ := hAC.select C S (fun X f => f ∈ˢ X) hne
  let R := graph S (fun f => value q (omegaChangeClass S f))
  have hclass : ∀ f, f ∈ˢ S → omegaChangeClass S f ∈ˢ C :=
    fun f hf => mem_image.mpr ⟨f, hf, rfl⟩
  refine ⟨R, graph_isFunctionFrom (fun f hf => function_value_mem hq (hclass f hf)), ?_, ?_⟩
  · intro f hf
    change EventuallyEqualOmega f (value (graph S _) f)
    rw [value_graph_on S _ hf]
    exact (mem_sep.mp (hselect _ (hclass f hf))).2
  · intro f hf g hg hfg
    change value (graph S _) f = value (graph S _) g
    rw [value_graph_on S _ hf, value_graph_on S _ hg, omegaChangeClass_eq hfg]

end Jech.Chapter09
