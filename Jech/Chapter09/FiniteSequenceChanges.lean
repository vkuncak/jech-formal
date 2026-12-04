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

We also construct the exact number of differing coordinates. A bound
on disagreement makes the separated disagreement set a subset of a
finite ordinal. Its size is then the unique natural ordinal that admits
a counting bijection with that set.

<details class="proof" markdown="1">
<summary>Counting finite changes</summary>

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
**Formalization:** The bound and every tested index are internal finite ordinals. -/
def EventuallyEqualOmega (f g : V) : Prop :=
  ∃ N, N ∈ˢ omega ∧ ∀ n, n ∈ˢ omega → N ⊆ˢ n → value f n = value g n

private theorem vnat_subset_iff_le {m n : Nat} : (vnat m : V) ⊆ˢ vnat n ↔ m ≤ n :=
  (natural_cardinalLE_iff_subset (vnat_mem_omega m) (vnat_mem_omega n)).symm.trans
    vnat_cardinalLE_iff

/-- **Source:** Jech, Chapter 9, Exercise 9.4, p.122.
**Statement:** Eventual agreement can also be tested at indices supplied by numerals.
**Proof:** Translate ordinal inclusion into comparison of the two numeral indices.
**Formalization:** This recovers the numeral formulation as a compatibility equivalence. -/
theorem eventuallyEqualOmega_iff_numerals {f g : V} :
    EventuallyEqualOmega f g ↔ ∃ N : Nat, ∀ n : Nat, N ≤ n → value f (vnat n) = value g (vnat n) := by
  constructor
  · rintro ⟨N, hN, h⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hN
    exact ⟨m, fun n hn => h _ (vnat_mem_omega n) (vnat_subset_iff_le.mpr hn)⟩
  · rintro ⟨m, hm⟩
    refine ⟨vnat m, vnat_mem_omega m, ?_⟩
    intro n hn hmn
    obtain ⟨j, rfl⟩ := mem_omega_iff.mp hn
    exact hm j (vnat_subset_iff_le.mp hmn)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equivalence relation.
**Statement:** Every sequence eventually agrees with itself.
**Proof:** Zero is an agreement bound.
**Formalization:** Requires no graph hypotheses or Choice. -/
theorem EventuallyEqualOmega.refl (f : V) : EventuallyEqualOmega f f :=
  ⟨empty, empty_mem_omega, fun _ _ _ => rfl⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equivalence relation.
**Statement:** Eventual agreement is symmetric.
**Proof:** Reverse each equality after the same bound.
**Formalization:** The original bound is retained. -/
theorem EventuallyEqualOmega.symm {f g : V} (h : EventuallyEqualOmega f g) :
    EventuallyEqualOmega g f := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun n hn hNn => (h n hn hNn).symm⟩

/-- **Source:** Jech, Chapter 9, Exercise 9.4, equivalence relation.
**Statement:** Eventual agreement is transitive.
**Proof:** Beyond the maximum of two bounds, compose the corresponding equalities.
**Formalization:** A single natural maximum supplies an explicit bound. -/
theorem EventuallyEqualOmega.trans {f g h : V}
    (hfg : EventuallyEqualOmega f g) (hgh : EventuallyEqualOmega g h) :
    EventuallyEqualOmega f h := by
  obtain ⟨N, hN, hfg⟩ := hfg
  obtain ⟨M, hM, hgh⟩ := hgh
  rcases (ordinal_natural hN).subset_total (ordinal_natural hM) with hNM | hMN
  · exact ⟨M, hM, fun n hn hMn => (hfg n hn (Subset.trans hNM hMn)).trans (hgh n hn hMn)⟩
  · exact ⟨N, hN, fun n hn hNn => (hfg n hn hNn).trans (hgh n hn (Subset.trans hMN hNn))⟩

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
  · rintro ⟨N, hN, hAgree⟩
    apply finiteSet_subset (natural_finiteSet hN)
    intro n hn
    obtain ⟨hnω, hne⟩ := mem_sep.mp hn
    rcases (ordinal_natural hnω).trichotomy (ordinal_natural hN) with hlt | rfl | hlt
    · exact hlt
    · exact (hne (hAgree n hnω (Subset.refl _))).elim
    · exact (hne (hAgree n hnω ((ordinal_natural hnω).subset_of_mem hlt))).elim
  · intro hfin
    obtain ⟨N, hN, hbound⟩ := finite_naturals_bounded hfin sep_subset
    refine ⟨N, hN, ?_⟩
    intro n hn hNn
    apply Classical.byContradiction
    intro hne
    exact (ordinal_natural hn).not_mem_self (hNn n (hbound n (mem_sep.mpr ⟨hn, hne⟩)))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, canonical counting bound.
**Definition:** The least natural agreement bound is the least index from which all coordinate values agree.
**Rationale:** Leastness avoids an arbitrary selection among bounds.
**Formalization:** The value is totalized when no bound exists. -/
noncomputable def omegaAgreementBound (f g : V) : V :=
  ordinalLeast omega (fun N => ∀ n, n ∈ˢ omega → N ⊆ˢ n → value f n = value g n)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the finite-count bound.
**Statement:** Eventual agreement gives a natural least bound and agreement at every later position.
**Proof:** Apply ordinal leastness to the inhabited predicate of natural bounds.
**Formalization:** The comparison of indices is internal ordinal inclusion. -/
theorem omegaAgreementBound_spec_internal {f g : V} (h : EventuallyEqualOmega f g) :
    omegaAgreementBound f g ∈ˢ omega ∧
      ∀ n, n ∈ˢ omega → omegaAgreementBound f g ⊆ˢ n → value f n = value g n :=
  (ordinalLeast_spec ordinal_omega _ h).imp_right And.left

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the finite-count bound.
**Statement:** Agreement after the least bound also holds at coordinates supplied by numerals.
**Proof:** Compare the corresponding internal ordinals.
**Formalization:** This is the numeral form of the internal least-bound specification. -/
theorem omegaAgreementBound_spec {f g : V} (h : EventuallyEqualOmega f g) :
    omegaAgreementBound f g ∈ˢ omega ∧
      ∀ n : Nat, naturalValue (omegaAgreementBound f g) ≤ n →
        value f (vnat n) = value g (vnat n) := by
  have ⟨hb, hagree⟩ := omegaAgreementBound_spec_internal h
  refine ⟨hb, fun n hn => hagree _ (vnat_mem_omega n) ?_⟩
  rw [← vnat_naturalValue hb]
  exact vnat_subset_iff_le.mpr hn

/-- **Source:** Jech, Chapter 9, Exercise 9.4, parity of finite disagreement.
**Definition:** Take the canonical natural ordinal equinumerous with the disagreement set.
**Rationale:** The counting ordinal provides an internal input for parity.
**Formalization:** The least ordinal with a counting bijection is selected within omega. -/
noncomputable def omegaDifferenceOrdinal (f g : V) : V :=
  ordinalLeast omega (fun n => HasSize (omegaDisagreement f g) n)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, binary parity from a natural count.
**Statement:** The chosen disagreement ordinal always belongs to omega.
**Proof:** A successful selection belongs to omega and the default value is zero.
**Formalization:** The count is total even when the differences are infinite. -/
theorem omegaDifferenceOrdinal_mem (f g : V) : omegaDifferenceOrdinal f g ∈ˢ omega := by
  classical
  unfold omegaDifferenceOrdinal ordinalLeast
  split
  · next h => exact (Classical.choose_spec h).1
  · exact empty_mem_omega

/-- **Source:** Jech, Chapter 9, Exercise 9.4, exact finite disagreement count.
**Statement:** For eventually equal graphs, the whole disagreement set has the stated natural ordinal size.
**Proof:** Eventual agreement gives a finite counting witness, and leastness selects one.
**Formalization:** The selected size witnesses an actual internal bijection. -/
theorem omegaDifferenceOrdinal_size {f g : V} (h : EventuallyEqualOmega f g) :
    HasSize (omegaDisagreement f g) (omegaDifferenceOrdinal f g) :=
  (ordinalLeast_spec ordinal_omega _ (eventuallyEqualOmega_iff_finite.mp h)).2.1

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the parity-changing step.
**Statement:** Changing one agreeing coordinate increases the disagreement ordinal by one successor.
**Proof:** The new disagreement set is the old set with the previously absent coordinate adjoined.
**Formalization:** Uniqueness of the internal finite cardinality identifies the new ordinal. -/
theorem omegaDifferenceOrdinal_single_change {f g r j : V}
    (hfr : EventuallyEqualOmega f r) (hgr : EventuallyEqualOmega g r) (hj : j ∈ˢ omega)
    (hagree : value f j = value r j) (hchange : value g j ≠ value r j)
    (hother : ∀ n, n ∈ˢ omega → n ≠ j → value g n = value f n) :
    omegaDifferenceOrdinal g r = vsucc (omegaDifferenceOrdinal f r) := by
  have he : omegaDisagreement g r = binUnion (omegaDisagreement f r) (sing j) := by
    apply ext
    intro x
    simp only [omegaDisagreement, mem_sep, mem_binUnion, mem_sing]
    by_cases he : x = j
    · subst x
      simp [hj, hchange]
    · simp only [he, or_false]
      refine ⟨fun ⟨hx, hn⟩ => ⟨hx, ?_⟩, fun ⟨hx, hn⟩ => ⟨hx, ?_⟩⟩
      · rw [hother x hx he] at hn
        exact hn
      · rwa [hother x hx he]
  have hsize := hasSize_adjoin (omegaDifferenceOrdinal_size hfr) (omegaDifferenceOrdinal_mem f r)
    (fun h => (mem_sep.mp h).2 hagree)
  exact hasSize_unique (omegaDifferenceOrdinal_mem g r)
    (vsucc_mem_omega (omegaDifferenceOrdinal_mem f r)) (omegaDifferenceOrdinal_size hgr) (he.symm ▸ hsize)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, parity of finite disagreement.
**Definition:** Read the numeral of the internal disagreement ordinal.
**Rationale:** This provides numeral-valued compatibility for the original counting API.
**Formalization:** The internal ordinal is constructed before transporting to Lean naturals. -/
noncomputable def omegaDifferenceCount (f g : V) : Nat := naturalValue (omegaDifferenceOrdinal f g)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, exact finite disagreement count.
**Statement:** For eventually equal graphs, the whole disagreement set has the size coded by the numeral count.
**Proof:** Recover the original internal counting ordinal from its numeral.
**Formalization:** This is the numeral formulation of the internal counting theorem. -/
theorem omegaDifferenceCount_size {f g : V} (h : EventuallyEqualOmega f g) :
    HasSize (omegaDisagreement f g) (vnat (omegaDifferenceCount f g)) := by
  rw [omegaDifferenceCount, vnat_naturalValue (omegaDifferenceOrdinal_mem f g)]
  exact omegaDifferenceOrdinal_size h

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the parity-changing step.
**Statement:** Changing one agreeing coordinate increments the numeral count.
**Proof:** Apply the internal successor law and read the numeral of both sides.
**Formalization:** This retains the numeral API for the single-coordinate comparison. -/
theorem omegaDifferenceCount_single_change {f g r : V} {j : Nat}
    (hfr : EventuallyEqualOmega f r) (hgr : EventuallyEqualOmega g r)
    (hagree : value f (vnat j) = value r (vnat j))
    (hchange : value g (vnat j) ≠ value r (vnat j))
    (hother : ∀ n : Nat, n ≠ j → value g (vnat n) = value f (vnat n)) :
    omegaDifferenceCount g r = omegaDifferenceCount f r + 1 := by
  have hAt (n : V) (hn : n ∈ˢ (omega : V)) (hne : n ≠ vnat j) : value g n = value f n := by
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    exact hother k (fun h => hne (congrArg vnat h))
  have h := omegaDifferenceOrdinal_single_change hfr hgr (vnat_mem_omega j) hagree hchange hAt
  have hg : vnat (omegaDifferenceCount g r) = omegaDifferenceOrdinal g r :=
    vnat_naturalValue (omegaDifferenceOrdinal_mem g r)
  have hf : vnat (omegaDifferenceCount f r) = omegaDifferenceOrdinal f r :=
    vnat_naturalValue (omegaDifferenceOrdinal_mem f r)
  exact finiteOrdinal_eq_iff.mp (hg.trans (h.trans (congrArg vsucc hf.symm)))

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
