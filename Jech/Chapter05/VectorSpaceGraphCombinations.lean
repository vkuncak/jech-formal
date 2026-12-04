import Jech.Chapter02.FiniteSequenceFolds
import Jech.Chapter05.VectorSpaceGraphBases

/-!
# Finite combinations in coded vector spaces

A coefficient sequence and a generator sequence share an internal
finite ordinal as domain. At each index, the scalar-action graph gives
the corresponding multiple. A finite recursion adds these multiples
using the vector-addition graph. If the generators lie in a subspace,
each running sum lies there as well.

Conversely, every span member comes from a finite subset of the
generators. Enumerate that subset by an internal finite ordinal. Removing
the last generator writes the vector as a member of the preceding span
plus one scalar multiple. Induction supplies the coefficients for the
preceding span, so adjoining the final coefficient gives a graph for the
entire combination.
-/

namespace Jech.Chapter05.VectorSpaceGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def combinationStep (S c v n : V) : V :=
  boundedGraph (prod n (carrier S)) (carrier S) (fun p =>
    let i := pairFirst p
    add S (pairSecond p) (smul S (value c i) (value v i)))

/-- **Source:** Jech, Chapter 5, finite linear combinations in the basis application, p. 50.
**Definition:** Sum the scalar multiples obtained by evaluating the coefficient
and vector sequences at each index of the finite ordinal.
**Rationale:** A single running sum accumulates the specified linear expression.
**Formalization:** The step function and the recursion history are internal graphs. -/
noncomputable def linearCombination (S c v n : V) : V :=
  finiteFold (carrier S) (combinationStep S c v n) (zero S) n

private theorem combinationStep_function {S c v n : V} (hS : IsVectorSpaceGraph S)
    (hc : ∀ i, i ∈ˢ n → value c i ∈ˢ FieldGraph.carrier (scalarField S))
    (hv : ∀ i, i ∈ˢ n → value v i ∈ˢ carrier S) :
    IsFunctionFrom (combinationStep S c v n) (prod n (carrier S)) (carrier S) := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨i, hi, x, hx, rfl⟩ := mem_prod.mp hp
  dsimp only
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hS.toIsVectorSpaceOn.add_closed hx (hS.toIsVectorSpaceOn.smul_closed (hc i hi) (hv i hi))

private theorem combinationStep_value {S c v n i x : V} (hS : IsVectorSpaceGraph S)
    (hi : i ∈ˢ n) (hx : x ∈ˢ carrier S)
    (hc : value c i ∈ˢ FieldGraph.carrier (scalarField S)) (hv : value v i ∈ˢ carrier S) :
    value (combinationStep S c v n) (kpair i x) = add S x (smul S (value c i) (value v i)) := by
  have hmem := hS.toIsVectorSpaceOn.add_closed hx (hS.toIsVectorSpaceOn.smul_closed hc hv)
  unfold combinationStep
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hi, hx⟩) (by
    dsimp only
    rwa [pairFirst_kpair, pairSecond_kpair]), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, finite linear combinations in the basis application, p. 50.
**Statement:** A combination over the empty ordinal is zero.
**Proof:** The recursion performs no updates.
**Formalization:** Neither input graph is evaluated at an index in the empty domain. -/
theorem linearCombination_zero {S : V} (hS : IsVectorSpaceGraph S) (c v : V) :
    linearCombination S c v empty = zero S :=
  finiteFold_zero hS.toIsVectorSpaceOn.zero_mem (combinationStep_function hS
    (fun i hi => (not_mem_empty i hi).elim) (fun i hi => (not_mem_empty i hi).elim))

private theorem linearCombination_succ_of_values {S c v c' v' n : V} (hS : IsVectorSpaceGraph S)
    (hn : n ∈ˢ (omega : V))
    (hc : ∀ i, i ∈ˢ n → value c i ∈ˢ FieldGraph.carrier (scalarField S))
    (hv : ∀ i, i ∈ˢ n → value v i ∈ˢ carrier S)
    (hc' : ∀ i, i ∈ˢ vsucc n → value c' i ∈ˢ FieldGraph.carrier (scalarField S))
    (hv' : ∀ i, i ∈ˢ vsucc n → value v' i ∈ˢ carrier S)
    (hcEq : ∀ i, i ∈ˢ n → value c i = value c' i)
    (hvEq : ∀ i, i ∈ˢ n → value v i = value v' i) :
    linearCombination S c' v' (vsucc n) =
      add S (linearCombination S c v n) (smul S (value c' n) (value v' n)) := by
  have hshort := combinationStep_function hS hc hv
  have hlong := combinationStep_function hS hc' hv'
  have hagree (i : V) (hi : i ∈ˢ n) (x : V) (hx : x ∈ˢ carrier S) :
      value (combinationStep S c v n) (kpair i x) =
        value (combinationStep S c' v' (vsucc n)) (kpair i x) := by
    have hi' := mem_vsucc.mpr (Or.inl hi)
    rw [combinationStep_value hS hi hx (hc i hi) (hv i hi),
      combinationStep_value hS hi' hx (hc' i hi') (hv' i hi'), hcEq i hi, hvEq i hi]
  have hz := hS.toIsVectorSpaceOn.zero_mem
  change finiteFold (carrier S) (combinationStep S c' v' (vsucc n)) (zero S) (vsucc n) = _
  rw [finiteFold_succ hn hz hshort hlong hagree]
  exact combinationStep_value hS (self_mem_vsucc n) (finiteFold_mem hn hz hshort)
    (hc' n (self_mem_vsucc n)) (hv' n (self_mem_vsucc n))

/-- **Source:** Jech, Chapter 5, finite linear combinations in the basis application, p. 50.
**Statement:** Appending a coefficient and vector to matching prefixes adds their scalar multiple to the preceding sum.
**Proof:** Equal input values on the prefix give equal running-sum updates there.
**Formalization:** The prefix and longer lists of coefficients and vectors are actual function graphs. -/
theorem linearCombination_succ {S c v c' v' n : V} (hS : IsVectorSpaceGraph S)
    (hn : n ∈ˢ (omega : V))
    (hc : IsFunctionFrom c n (FieldGraph.carrier (scalarField S)))
    (hv : IsFunctionFrom v n (carrier S))
    (hc' : IsFunctionFrom c' (vsucc n) (FieldGraph.carrier (scalarField S)))
    (hv' : IsFunctionFrom v' (vsucc n) (carrier S))
    (hcEq : ∀ i, i ∈ˢ n → value c i = value c' i)
    (hvEq : ∀ i, i ∈ˢ n → value v i = value v' i) :
    linearCombination S c' v' (vsucc n) =
      add S (linearCombination S c v n) (smul S (value c' n) (value v' n)) :=
  linearCombination_succ_of_values hS hn
    (fun _ hi => function_value_mem hc hi) (fun _ hi => function_value_mem hv hi)
    (fun _ hi => function_value_mem hc' hi) (fun _ hi => function_value_mem hv' hi) hcEq hvEq

/-- **Source:** Jech, Chapter 5, closure under linear combinations in the basis application, p. 50.
**Statement:** A combination of vectors in a coded subspace belongs to that subspace.
**Proof:** Start at zero and use closure under scalar action and addition at each successor.
**Formalization:** Induction is on the internal finite domain of the two sequences. -/
theorem linearCombination_mem_subspace {S W c v n : V} (hS : IsVectorSpaceGraph S)
    (hW : IsVectorGraphSubspace S W) (hn : n ∈ˢ (omega : V))
    (hc : IsFunctionFrom c n (FieldGraph.carrier (scalarField S))) (hv : IsFunctionFrom v n W) :
    linearCombination S c v n ∈ˢ W := by
  refine natural_induction (fun m => m ⊆ˢ n → linearCombination S c v m ∈ˢ W)
    ?_ ?_ hn (Subset.refl _)
  · intro _
    rw [linearCombination_zero hS]
    exact hW.zero_mem
  · intro m hm ih hsub
    have hs : m ⊆ˢ n := Subset.trans (fun _ hi => mem_vsucc.mpr (Or.inl hi)) hsub
    rw [linearCombination_succ_of_values hS hm
      (fun _ hi => function_value_mem hc (hs _ hi))
      (fun _ hi => hW.subset _ (function_value_mem hv (hs _ hi)))
      (fun _ hi => function_value_mem hc (hsub _ hi))
      (fun _ hi => hW.subset _ (function_value_mem hv (hsub _ hi))) (fun _ _ => rfl) (fun _ _ => rfl)]
    have hm' := hsub m (self_mem_vsucc m)
    exact hW.add_mem (ih hs) (hW.smul_mem (function_value_mem hc hm') (function_value_mem hv hm'))

/-- **Source:** Jech, Chapter 5, linear combinations of spanning generators in the basis application, p. 50.
**Statement:** A combination of vectors from the generator set belongs to its span.
**Proof:** Each generator belongs to the span, and the span is a subspace.
**Formalization:** The same generator graph is read as a graph into the span. -/
theorem linearCombination_mem_span {S A c v n : V} (hS : IsVectorSpaceGraph S)
    (hA : A ⊆ˢ carrier S) (hn : n ∈ˢ (omega : V))
    (hc : IsFunctionFrom c n (FieldGraph.carrier (scalarField S))) (hv : IsFunctionFrom v n A) :
    linearCombination S c v n ∈ˢ span S A := by
  refine linearCombination_mem_subspace hS (span_isSubspace hS A) hn hc ⟨hv.1, hv.2.1, ?_⟩
  intro x hx
  exact mem_span.mpr ⟨hA x (hv.2.2 x hx), fun _ _ hAW => hAW x (hv.2.2 x hx)⟩

private theorem ran_split_succ {A v n : V} (hv : IsFunctionFrom v (vsucc n) A) :
    ran v = binUnion (ran (restrict v n)) (sing (value v n)) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    have hi' : i ∈ˢ vsucc n := hv.2.1 ▸ mem_dom.mpr ⟨x, hi⟩
    rcases mem_vsucc.mp hi' with hin | rfl
    · exact mem_binUnion.mpr (Or.inl (mem_ran.mpr ⟨i, kpair_mem_restrict.mpr ⟨hi, hin⟩⟩))
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr (value_eq_of_pair hv.1 hi).symm))
  · intro hx
    rcases mem_binUnion.mp hx with h | h
    · obtain ⟨i, hi⟩ := mem_ran.mp h
      exact mem_ran.mpr ⟨i, (kpair_mem_restrict.mp hi).1⟩
    · exact (mem_sing.mp h).symm ▸ value_mem_ran hv.1 (hv.2.1.symm ▸ self_mem_vsucc n)

private theorem append_isFunctionFrom {A c n a : V} (hc : IsFunctionFrom c n A)
    (hn : IsOrdinal n) (ha : a ∈ˢ A) : IsFunctionFrom (sequenceAppend c n a) (vsucc n) A := by
  have hseq : IsSequence c n := ⟨hn, hc.1, hc.2.1⟩
  refine ⟨(hseq.append a).2.1, (hseq.append a).2.2, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_ran.mp hx
  rcases kpair_mem_sequenceAppend.mp hi with h | ⟨_, h⟩
  · exact hc.2.2 x (mem_ran.mpr ⟨i, h⟩)
  · exact h.symm ▸ ha

private theorem coefficients_of_mem_span_range {S : V} (hS : IsVectorSpaceGraph S) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    ∀ {v x}, IsFunctionFrom v n (carrier S) → x ∈ˢ span S (ran v) →
      ∃ c, IsFunctionFrom c n (FieldGraph.carrier (scalarField S)) ∧ linearCombination S c v n = x := by
  refine natural_induction (fun n => ∀ {v x}, IsFunctionFrom v n (carrier S) →
    x ∈ˢ span S (ran v) →
      ∃ c, IsFunctionFrom c n (FieldGraph.carrier (scalarField S)) ∧ linearCombination S c v n = x)
    ?_ ?_ hn
  · intro v x hv hx
    have hr : ran v = empty := by
      apply eq_empty
      intro y hy
      obtain ⟨i, hi⟩ := mem_ran.mp hy
      exact not_mem_empty i (hv.2.1 ▸ mem_dom.mpr ⟨y, hi⟩)
    rw [hr, span_eq_linearSpan hS, linearSpan_empty hS.toIsVectorSpaceOn] at hx
    let c := graph empty (fun _ => FieldGraph.zero (scalarField S))
    exact ⟨c, graph_isFunctionFrom (fun _ _ => hS.scalars.zero_mem),
      (linearCombination_zero hS c v).trans (mem_sing.mp hx).symm⟩
  · intro m hm ih v x hv hx
    let u := restrict v m
    have hu : IsFunctionFrom u m (carrier S) :=
      functionFrom_restrict_of_subset hv (fun _ hi => mem_vsucc.mpr (Or.inl hi))
    have hvlast := function_value_mem hv (self_mem_vsucc m)
    have hr : ran v = binUnion (ran u) (sing (value v m)) := ran_split_succ hv
    rw [hr, span_eq_linearSpan hS] at hx
    obtain ⟨y, hy, a, ha, hxa⟩ :=
      (mem_linearSpan_adjoin (hE := hS.toIsVectorSpaceOn) hu.2.2 hvlast).mp hx
    have hy' : y ∈ˢ span S (ran u) := (span_eq_linearSpan hS _).symm ▸ hy
    obtain ⟨c, hc, hyc⟩ := ih hu hy'
    let c' := sequenceAppend c m a
    have hseq : IsSequence c m := ⟨ordinal_natural hm, hc.1, hc.2.1⟩
    have hc' : IsFunctionFrom c' (vsucc m) (FieldGraph.carrier (scalarField S)) :=
      append_isFunctionFrom hc (ordinal_natural hm) ha
    have hcEq (i : V) (hi : i ∈ˢ m) : value c i = value c' i :=
      (value_sequenceAppend_of_mem hseq a hi).symm
    have huEq (i : V) (hi : i ∈ˢ m) : value u i = value v i :=
      value_restrict hv.1 (hv.2.1.symm ▸ mem_vsucc.mpr (Or.inl hi)) hi
    refine ⟨c', hc', ?_⟩
    rw [linearCombination_succ hS hm hc hu hc' hv hcEq huEq, hyc,
      show value c' m = a from value_sequenceAppend_last hseq a]
    exact hxa.symm

/-- **Source:** Jech, Chapter 5, finite linear combinations in the basis application, p. 50.
**Statement:** A vector belongs to the span exactly when it is the value of a
combination of finitely many generators and scalar coefficients.
**Proof:** A finite subset witnesses span membership. Enumerate it and repeatedly remove
the last generator, extracting the corresponding coefficient. The converse is subspace closure.
**Formalization:** The generators and coefficients are supplied as actual function graphs
on an ordinal in omega. -/
theorem mem_span_iff_linearCombination {S A x : V} (hS : IsVectorSpaceGraph S)
    (hA : A ⊆ˢ carrier S) :
    x ∈ˢ span S A ↔
      ∃ n, n ∈ˢ (omega : V) ∧ ∃ c v,
        IsFunctionFrom c n (FieldGraph.carrier (scalarField S)) ∧ IsFunctionFrom v n A ∧
          linearCombination S c v n = x := by
  constructor
  · intro hx
    obtain ⟨H, hfin, hHA, hxH⟩ := (mem_span_iff_finite hS hA).mp hx
    obtain ⟨n, hn, v, hv⟩ := hfin
    have hvA : IsFunctionFrom v n A := ⟨hv.1.1, hv.1.2.1, Subset.trans hv.1.2.2 hHA⟩
    have hvS : IsFunctionFrom v n (carrier S) := ⟨hvA.1, hvA.2.1, Subset.trans hvA.2.2 hA⟩
    obtain ⟨c, hc, hcx⟩ := coefficients_of_mem_span_range hS hn hvS (hv.2.2.symm ▸ hxH)
    exact ⟨n, hn, c, v, hc, hvA, hcx⟩
  · rintro ⟨n, hn, c, v, hc, hv, rfl⟩
    exact linearCombination_mem_span hS hA hn hc hv

/-- **Source:** Jech, Chapter 5, spanning by a Hamel basis in the basis application, p. 50.
**Statement:** Every vector has a finite coefficient and generator expression over a Hamel basis of the code.
**Proof:** It belongs to the basis span, so take the finite graphs that witness span membership.
**Formalization:** Both witnesses have the same internal finite ordinal as domain. -/
theorem basis_expansion {S B x : V} (hS : IsVectorSpaceGraph S)
    (hB : IsVectorGraphHamelBasis S B) (hx : x ∈ˢ carrier S) :
    ∃ n, n ∈ˢ (omega : V) ∧ ∃ c v,
      IsFunctionFrom c n (FieldGraph.carrier (scalarField S)) ∧ IsFunctionFrom v n B ∧
        linearCombination S c v n = x :=
  (mem_span_iff_linearCombination hS hB.1.1).mp (hB.2.symm ▸ hx)

end Jech.Chapter05.VectorSpaceGraph
