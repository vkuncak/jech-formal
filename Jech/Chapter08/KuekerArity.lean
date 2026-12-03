import Jech.Chapter03.CanonicalPairing

/-!
# A checked arity schedule

The one-operation proof must arrange that every pair $(k,m)$,
consisting of an output index and a support length, is assigned
an arity $n$ with $m\le n$. It must also leave arity one
available for the separate successor operation on singleton
supports. A bare pairing bijection does not by itself state
either of these requirements.

Use the already constructed canonical ordinal pairing function
and assign

$$n(k,m)=\Gamma(k,m)+2.$$

For natural inputs this is a natural arity. The canonical
pairing order puts the entire $m\times m$ square before
$(0,m)$ and puts $(0,m)$ no later than $(k,m)$. Its order
type is at least $m$, so $n(k,m)\ge m$. The two successor
steps make every assigned arity different from zero and one.
The assignment is injective and has an actual inverse graph
on its range. Unused arities may later receive a harmless
default output; every required pair is still represented.

<details class="proof" markdown="1">
<summary>Why decoding and the length bound are exact</summary>

Strict order preservation makes the canonical pairing injective.
Taking the union twice recovers the pairing value from its two
ordinal successors, so the shifted arity map remains injective.
The inverse graph therefore recovers the original ordered pair
at each assigned arity. This is an internal graph identity, not
an appeal to an unspecified external coding convention.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, the pairing schedule in Theorem 8.28, p.103.
**Statement:** The second coordinate of an ordinal pair is at most its canonical pairing code.
**Proof:** Compare the pair with the first excluded pair of the second coordinate's square and use extensiveness of square order type.
**Formalization:** Proves the coordinate bound needed for support padding rather than assuming it of an arbitrary pairing. -/
theorem canonicalGamma_ge_second {k m : V} (hk : IsOrdinal k) (hm : IsOrdinal m) :
    m ⊆ˢ canonicalGamma (kpair k m) := by
  classical
  have hg := canonicalGamma_ordinal (isOrdinalPair_kpair hk hm)
  have hbase : m ⊆ˢ canonicalGamma (kpair empty m) := by
    rw [← canonicalSquareType_eq_gamma_cut hm]
    exact canonicalSquareType_extensive hm
  by_cases hk0 : k = empty
  · simpa only [hk0] using hbase
  have hz : (empty : V) ∈ˢ k := hk.zero_mem_iff.mpr hk0
  have hmax := ordinal_max hk hm
  have hcomp : CanonicalPairOrder (kpair empty m) (kpair k m) := by
    apply (canonicalPairOrder_kpair _ _ _ _).mpr
    rw [ordinalMax_eq_right (empty_subset m)]
    rcases (hm.subset_iff hmax).mp (subset_binUnion_right k m) with he | hlt
    · exact Or.inr ⟨he, Or.inl hz⟩
    · exact Or.inl hlt
  have hlt := (canonicalGamma_order_iff (isOrdinalPair_kpair ordinal_empty hm)
    (isOrdinalPair_kpair hk hm)).mp hcomp
  exact Subset.trans hbase (hg.subset_of_mem hlt)

/-- **Source:** Jech, Chapter 8, reserved arities in Theorem 8.28, p.103.
**Definition:** Encode an output index and support length by twice taking the successor of their canonical pairing value.
**Rationale:** Ensures enough positions for the support and reserves the singleton arity for the successor rule.
**Formalization:** Both inputs and the arity are actual internal natural ordinals. -/
noncomputable def kuekerArity (k m : V) : V := vsucc (vsucc (canonicalGamma (kpair k m)))

/-- **Source:** Jech, Chapter 8, natural arity bounds in Theorem 8.28, p.103.
**Statement:** A pair of natural inputs has a natural assigned arity.
**Proof:** The canonical natural square has order type omega, and omega is closed under successors.
**Formalization:** Reuses the checked natural-square pairing theorem. -/
theorem kuekerArity_mem_omega {k m : V} (hk : k ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    kuekerArity k m ∈ˢ (omega : V) := by
  have h := canonicalGamma_mem_squareType ordinal_omega (kpair_mem_prod.mpr ⟨hk, hm⟩)
  rw [canonicalSquareType_omega] at h
  exact vsucc_mem_omega (vsucc_mem_omega h)

/-- **Source:** Jech, Chapter 8, padding condition in Theorem 8.28, p.103.
**Statement:** The assigned arity is at least the original support length.
**Proof:** The pairing code bounds the second coordinate, and successors only enlarge it.
**Formalization:** States the exact internal ordinal inclusion used by the finite-support extension theorem. -/
theorem kuekerArity_ge_support {k m : V} (hk : k ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    m ⊆ˢ kuekerArity k m := by
  intro x hx
  exact mem_vsucc.mpr (Or.inl (mem_vsucc.mpr (Or.inl
    (canonicalGamma_ge_second (ordinal_natural hk) (ordinal_natural hm) x hx))))

/-- **Source:** Jech, Chapter 8, reservation of singleton inputs in Theorem 8.28, p.103.
**Statement:** No assigned pair arity is one.
**Proof:** Taking the union of an equality with one would make a successor ordinal empty.
**Formalization:** Verifies compatibility of the pairing rule with the separate singleton successor rule. -/
theorem kuekerArity_ne_one {k m : V} (hk : k ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    kuekerArity k m ≠ (vnat 1 : V) := by
  intro he
  have hg := canonicalGamma_ordinal (isOrdinalPair_kpair (ordinal_natural hk) (ordinal_natural hm))
  change vsucc (vsucc (canonicalGamma (kpair k m))) = vsucc empty at he
  have h := congrArg sUnion he
  rw [hg.succ.union_succ, ordinal_empty.union_succ] at h
  exact vsucc_ne_empty _ h

/-- **Source:** Jech, Chapter 8, the actual arity coding graph in Theorem 8.28, p.103.
**Definition:** Map the natural square to the assigned natural arities.
**Rationale:** Its inverse graph will decode the pair at every used arity.
**Formalization:** Replacement is bounded by the existing internal natural square. -/
noncomputable def kuekerArityMap : V := graph (prod (omega : V) omega)
  (fun p => vsucc (vsucc (canonicalGamma p)))

/-- **Source:** Jech, Chapter 8, injective arity encoding, p.103.
**Statement:** The arity graph is an internal injection from the natural square into omega.
**Proof:** Natural pairing codes stay below omega, and two successive union operations reduce equal shifted codes to equal canonical pairing values.
**Formalization:** Establishes the inverse graph's uniqueness on its actual range. -/
theorem kuekerArityMap_isInjection : IsInjectionFrom (kuekerArityMap : V) (prod omega omega) omega := by
  apply graph_isInjectionFrom
  · intro p hp
    have h := canonicalGamma_mem_squareType ordinal_omega hp
    rw [canonicalSquareType_omega] at h
    exact vsucc_mem_omega (vsucc_mem_omega h)
  · intro p q hp hq he
    have hp' := ordinalPair_of_mem_square ordinal_omega hp
    have hq' := ordinalPair_of_mem_square ordinal_omega hq
    have hgp := canonicalGamma_ordinal hp'
    have hgq := canonicalGamma_ordinal hq'
    have h := congrArg sUnion he
    rw [hgp.succ.union_succ, hgq.succ.union_succ] at h
    have h' := congrArg sUnion h
    rw [hgp.union_succ, hgq.union_succ] at h'
    exact canonicalGamma_injective hp' hq' h'

/-- **Source:** Jech, Chapter 8, every required pair is scheduled, p.103.
**Statement:** The assigned arity of each pair belongs to the arity map's range.
**Proof:** Its defining graph pair is a range witness.
**Formalization:** Makes no unnecessary claim that every natural arity is used. -/
theorem kuekerArity_mem_range {k m : V} (hk : k ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    kuekerArity k m ∈ˢ ran (kuekerArityMap : V) :=
  mem_ran.mpr ⟨kpair k m, kpair_mem_graph.mpr ⟨kpair_mem_prod.mpr ⟨hk, hm⟩, rfl⟩⟩

/-- **Source:** Jech, Chapter 8, exact decoding in Theorem 8.28, p.103.
**Statement:** The inverse arity graph recovers the original ordered pair at its assigned arity.
**Proof:** Evaluate the inverse of the proved injection at its defining graph pair.
**Formalization:** Gives literal equality of actual pair codes. -/
theorem kuekerArity_decode {k m : V} (hk : k ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    value (Jech.Chapter01.inverse (kuekerArityMap : V)) (kuekerArity k m) = kpair k m :=
  value_inverse_of_pair kuekerArityMap_isInjection.2
    (kpair_mem_graph.mpr ⟨kpair_mem_prod.mpr ⟨hk, hm⟩, rfl⟩)

end Jech.Chapter08
