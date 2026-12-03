import Jech.Chapter04.BaireHeadTail

/-!
# The whole irrational line as Baire space

## Integer intervals and continued-fraction tails

Every irrational real lies strictly between one integer and its successor.
Subtracting that integer leaves an irrational in the open unit interval,
where the continued-fraction homeomorphism applies. The integer itself
is encoded by the first Baire coordinate, using the explicit signed
enumeration; the tail supplies the positive continued-fraction digits.

Thus the map below sends a Baire point $f$ to

$$
k(f(0)) + [0;f(1)+1,f(2)+1,\ldots],
$$

where $k(0),k(1),k(2),\ldots=0,-1,1,-2,\ldots$.
Each integer interval is open in the irrational subspace, because its
endpoints are rational and hence absent. The first-coordinate cylinders
are likewise open in Baire space. This is why the separate interval
homeomorphisms fit together into a homeomorphism of the whole spaces.

<details class="proof" markdown="1">
<summary>The global bijection</summary>

The Archimedean integer bracket supplies $k\leq x<k+1$; irrationality
excludes equality at the lower endpoint. Subtracting $k$ preserves
irrationality and gives a point strictly between zero and one.
Its recovered expansion, with the index of $k$ prepended, maps back to $x$.

For uniqueness, two open integer intervals cannot meet unless their
integer indices agree: their strict inequalities imply each integer
is at most the other. Cancelling the common integer translate then
identifies the continued-fraction values, hence their tails. Equality
of the heads and tails gives equality of the internal Baire graphs.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

private theorem realOfInt_succ (k : Int) :
    realAdd (realOne : V) (realOfRat (k : Rat)) = realOfRat ((k + 1 : Int) : Rat) := by
  change realAdd (realOfRat 1 : V) (realOfRat (k : Rat)) = _
  rw [realAdd_realOfRat, Rat.intCast_add, Rat.intCast_one]
  congr 1
  grind

/-- **Source:** Jech, Chapter 4, rational translates of irrational points, p.42.
**Statement:** Adding a rational real to an irrational real preserves irrationality.
**Proof:** Rewrite the sum as subtraction of the opposite rational and apply the proved subtraction law.
**Formalization:** Uses the actual real cut operations and the existing irrational carrier. -/
theorem irrational_add_rat {x : V} (hx : x ∈ˢ (irrationalSet : V)) (q : Rat) :
    realAdd x (realOfRat q) ∈ˢ (irrationalSet : V) := by
  have h := irrational_sub_rat hx (-q)
  simpa only [realSub, realNeg_realOfRat, Rat.neg_neg] using h

/-- **Source:** Jech, Chapter 4, passing from unit-interval irrationals to all irrationals, p.42.
**Statement:** Every irrational real lies strictly between consecutive embedded integers.
**Proof:** Apply the complete-field integer bracket and exclude the rational lower endpoint.
**Formalization:** The witness is a finite integer numeral; no sequence of choices is formed. -/
theorem irrational_integer_bracket {x : V} (hx : x ∈ˢ (irrationalSet : V)) :
    ∃ k : Int, RealLT (realOfRat (k : Rat)) x ∧
      RealLT x (realOfRat ((k + 1 : Int) : Rat)) := by
  have h := mem_irrationalSet_iff.mp hx
  let X : RealFieldPoint V := ⟨x, h.1⟩
  obtain ⟨k, hk0, hk1⟩ := OrderedFieldPoint.integer_bracket real_orderedField real_complete X
  have hkne : (k : RealFieldPoint V) ≠ X := by
    intro he
    have he' := congrArg OrderedFieldPoint.val he
    rw [realFieldPoint_int] at he'
    exact h.2 (k : Rat) he'.symm
  have hklt : (k : RealFieldPoint V) < X := by grind
  refine ⟨k, ?_, ?_⟩
  · change RealLT ((k : RealFieldPoint V).val) x at hklt
    rwa [realFieldPoint_int] at hklt
  · change RealLT x (realAdd (k : RealFieldPoint V).val (1 : RealFieldPoint V).val) at hk1
    rw [realFieldPoint_int, OrderedFieldPoint.val_one, realAdd_comm, realOfInt_succ] at hk1
    exact hk1

/-- **Source:** Jech, Chapter 4, disjoint integer intervals for the irrational-line coding, p.42.
**Statement:** A real in two open intervals between consecutive integers has the same lower integer in both.
**Proof:** Compose the interval inequalities and reflect integer casts to derive both integer bounds.
**Formalization:** Establishes uniqueness independently of any chosen integer-part function. -/
theorem integer_interval_unique {x : V} {k l : Int}
    (hk : RealLT (realOfRat (k : Rat)) x ∧ RealLT x (realOfRat ((k + 1 : Int) : Rat)))
    (hl : RealLT (realOfRat (l : Rat)) x ∧ RealLT x (realOfRat ((l + 1 : Int) : Rat))) :
    k = l := by
  have hkl : (k : RealFieldPoint V) < ((l + 1 : Int) : RealFieldPoint V) := by
    change RealLT (k : RealFieldPoint V).val ((l + 1 : Int) : RealFieldPoint V).val
    rw [realFieldPoint_int, realFieldPoint_int]
    exact hk.1.trans hl.2
  have hlk : (l : RealFieldPoint V) < ((k + 1 : Int) : RealFieldPoint V) := by
    change RealLT (l : RealFieldPoint V).val ((k + 1 : Int) : RealFieldPoint V).val
    rw [realFieldPoint_int, realFieldPoint_int]
    exact hl.1.trans hk.2
  have h1 := Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast k (l + 1) hkl
  have h2 := Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast l (k + 1) hlk
  omega

/-- **Source:** Jech, Chapter 4, fractional part of an irrational point, p.42.
**Statement:** Subtracting the lower integer of an irrational's strict bracket gives an irrational unit-interval point.
**Proof:** Rational subtraction preserves irrationality; order translation gives the zero-one bounds.
**Formalization:** Uses the exact existing irrational unit-interval carrier. -/
theorem irrational_fractional_part {x : V} (hx : x ∈ˢ (irrationalSet : V)) {k : Int}
    (hk : RealLT (realOfRat (k : Rat)) x ∧ RealLT x (realOfRat ((k + 1 : Int) : Rat))) :
    realSub x (realOfRat (k : Rat)) ∈ˢ (irrationalUnitInterval : V) := by
  have hxR := (mem_irrationalSet_iff.mp hx).1
  refine mem_irrationalUnitInterval_iff.mpr ⟨irrational_sub_rat hx (k : Rat),
    (realSub_pos_iff hxR (realOfRat_mem _)).mpr hk.1, ?_⟩
  apply (realSub_lt_iff_add hxR (realOfRat_mem _) real_zero_one_mem.2).mpr
  rw [realOfInt_succ]
  exact hk.2

/-- **Source:** Jech, Chapter 4, the first-coordinate integer interval, p.42.
**Definition:** Decode the first Baire coordinate as the lower integer of its image interval.
**Rationale:** Distinct first coordinates label disjoint integer translates.
**Formalization:** The value is an auxiliary integer numeral derived from an actual graph value. -/
noncomputable def irrationalLineInteger (f : V) : Int :=
  signedNatural (naturalValue (value f empty))

/-- **Source:** Jech, Chapter 4, continued fractions for the whole irrational line, p.42.
**Definition:** Add the encoded integer to the continued-fraction value of the tail.
**Rationale:** Every irrational belongs to exactly one translated unit interval.
**Formalization:** The assignment uses only the constructed real operations and internal tail graph. -/
noncomputable def irrationalLineReal (f : V) : V :=
  realAdd (continuedFractionReal (baireTail f)) (realOfRat (irrationalLineInteger f : Rat))

/-- **Source:** Jech, Chapter 4, range of the whole-line coding, p.42.
**Statement:** Every assigned whole-line value is irrational.
**Proof:** The tail has an irrational continued-fraction value and the added integer is rational.
**Formalization:** This range statement holds even for the totalized assignment outside the Baire carrier. -/
theorem irrationalLineReal_mem (f : V) : irrationalLineReal f ∈ˢ (irrationalSet : V) :=
  irrational_add_rat (continuedFractionReal_irrational (baireTail f)) _

/-- **Source:** Jech, Chapter 4, interval of the first coordinate, p.42.
**Statement:** The whole-line value lies strictly between its encoded integer and the successor integer.
**Proof:** Translate the strict zero-one bounds of its continued-fraction tail.
**Formalization:** Identifies the exact integer strip containing each output. -/
theorem irrationalLineReal_bracket (f : V) :
    RealLT (realOfRat (irrationalLineInteger f : Rat)) (irrationalLineReal f) ∧
      RealLT (irrationalLineReal f) (realOfRat ((irrationalLineInteger f + 1 : Int) : Rat)) := by
  have h := continuedFractionReal_between_zero_one (baireTail f)
  have hr := (continuedFractionReal_spec (baireTail f)).1
  have hc := realOfRat_mem (V := V) (irrationalLineInteger f : Rat)
  have hl := realAdd_lt_add_right real_zero_one_mem.1 hr hc h.1
  have hu := realAdd_lt_add_right hr real_zero_one_mem.2 hc h.2
  rw [realZero_add hc] at hl
  rw [realOfInt_succ] at hu
  exact ⟨hl, hu⟩

/-- **Source:** Jech, Chapter 4, injectivity of the whole irrational-line coding, p.42.
**Statement:** Equal whole-line values of Baire points come from equal actual sequence graphs.
**Proof:** Disjoint integer strips identify their heads; cancellation and continued-fraction uniqueness identify their tails.
**Formalization:** The head-and-tail graph identity completes the equality. -/
theorem irrationalLineReal_injective {f g : V} (hf : f ∈ˢ (baireSpace : V))
    (hg : g ∈ˢ (baireSpace : V)) (he : irrationalLineReal f = irrationalLineReal g) : f = g := by
  have hfi := irrationalLineReal_bracket f
  rw [he] at hfi
  have hk := integer_interval_unique hfi (irrationalLineReal_bracket g)
  have hh : value f empty = value g empty :=
    naturalValue_injective (function_value_mem (mem_baireSpace.mp hf) empty_mem_omega)
      (function_value_mem (mem_baireSpace.mp hg) empty_mem_omega)
      (signedNatural_injective hk)
  unfold irrationalLineReal at he
  rw [hk] at he
  have ht := continuedFractionReal_injective (baireTail_mem hf) (baireTail_mem hg)
    (realAdd_right_cancel (continuedFractionReal_spec (baireTail f)).1
      (continuedFractionReal_spec (baireTail g)).1 (realOfRat_mem _) he)
  rw [← baireCons_head_tail hf, ← baireCons_head_tail hg, hh, ht]

/-- **Source:** Jech, Chapter 4, surjectivity onto all irrational reals, p.42.
**Statement:** Every irrational real is the whole-line value of an actual Baire point.
**Proof:** Take its strict integer bracket and prepend that integer's explicit index to the recovered fractional-part expansion.
**Formalization:** Produces a single internal graph directly; no countable representative choice is needed. -/
theorem irrationalLineReal_surjective {x : V} (hx : x ∈ˢ (irrationalSet : V)) :
    ∃ f, f ∈ˢ (baireSpace : V) ∧ irrationalLineReal f = x := by
  obtain ⟨k, hk⟩ := irrational_integer_bracket hx
  have hy := irrational_fractional_part hx hk
  let g := continuedFractionExpansion (realSub x (realOfRat (k : Rat)))
  have hg : g ∈ˢ (baireSpace : V) := continuedFractionExpansion_mem hy
  refine ⟨baireCons (vnat (signedNaturalIndex k)) g,
    baireCons_mem (vnat_mem_omega _) hg, ?_⟩
  have hhead : irrationalLineInteger (baireCons (vnat (signedNaturalIndex k)) g) = k := by
    rw [irrationalLineInteger, baireCons_zero, naturalValue_vnat, signedNatural_index]
  rw [irrationalLineReal, baireTail_cons (vnat_mem_omega _) hg, hhead]
  rw [continuedFractionExpansion_reconstruct hy]
  exact realSub_add_cancel (mem_irrationalSet_iff.mp hx).1 (realOfRat_mem _)

/-- **Source:** Jech, Chapter 4, actual map onto the irrational line, p.42.
**Definition:** Collect the whole-line continued-fraction assignment on the actual Baire carrier.
**Rationale:** The topological comparison must be witnessed by an internal graph.
**Formalization:** Replacement supplies that graph with exact omega-sequence inputs. -/
noncomputable def irrationalLineMap : V := graph baireSpace irrationalLineReal

/-- **Source:** Jech, Chapter 4, whole-line continued-fraction bijection, p.42.
**Statement:** The whole-line graph is a bijection from Baire space onto the irrational real carrier.
**Proof:** Its output theorem, injectivity, and explicit preimages verify the graph-bijection criterion.
**Formalization:** Source and range are the exact actual internal sets. -/
theorem irrationalLineMap_bijective :
    IsBijectionFrom (irrationalLineMap : V) baireSpace irrationalSet :=
  graph_isBijectionFrom (fun _ _ => irrationalLineReal_mem _)
    (fun _ _ hf hg he => irrationalLineReal_injective hf hg he)
    (fun _ hx => irrationalLineReal_surjective hx)

/-!
## Why the pieces fit continuously

A neighborhood of the image contains a real interval around it.
Subtract the fixed integer for the first coordinate. The resulting
interval is a neighborhood of the tail's continued-fraction value,
so a sufficiently long tail prefix maps into it. Prescribing the
head and that tail prefix gives one ordinary Baire cylinder.

In the reverse direction, take a prefix cylinder around the inverse
point. Translate its tail's continued-fraction interval by the encoded
integer, and also stay in that open integer strip. Every irrational
in this real neighborhood must have the same first coordinate; its
fractional part lies in the same continued-fraction prefix interval.
It therefore has the required Baire prefix.

**Theorem.** Baire space is homeomorphic to the entire irrational
subspace of the real line. The homeomorphism is given by the explicit
integer-head and continued-fraction-tail graph above.

<details class="proof" markdown="1">
<summary>Local continuity on each integer strip</summary>

Translation preserves and reflects real order, so it carries open
intervals to open intervals. Apply the unit-interval continued-fraction
continuity theorem after subtracting the fixed integer, and use the
head-and-tail prefix identity. For inverse continuity, intersect the
translated prefix interval with its integer strip. Uniqueness of the
integer bracket forces the same head throughout this neighborhood;
the exact continued-fraction cylinder correspondence then forces the
tail prefix. These local neighborhoods prove open-preimage continuity
in both directions for the internal graph bijection.

</details>
-/

private theorem real_translated_bounds {x a b c : V} (hx : x ∈ˢ (realSet : V))
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) (hc : c ∈ˢ (realSet : V)) :
    (RealLT (realSub a c) x ∧ RealLT x (realSub b c)) ↔
      (RealLT a (realAdd x c) ∧ RealLT (realAdd x c) b) := by
  have hl := realSub_lt_iff_add ha hc hx
  have hu := realAdd_lt_iff hx (realSub_mem_realSet hb hc) hc
  rw [realSub_add_cancel hb hc] at hu
  exact ⟨fun h => ⟨hl.mp h.1, hu.mpr h.2⟩,
    fun h => ⟨hl.mpr h.1, hu.mp h.2⟩⟩

private theorem real_interval_open {a b : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) : orderInterval RealLT realSet a b ∈ˢ (realTopology : V) :=
  (intervals_basis_orderTopology real_dense real_noEndpoints).1 _
    (mem_intervalBasis.mpr ⟨a, ha, b, hb, rfl⟩)

/-- **Source:** Jech, Chapter 4, the irrational subspace, p.42.
**Definition:** The whole irrational line carries the subspace topology inherited from the real line.
**Rationale:** This is the target of the source's Baire-space homeomorphism assertion.
**Formalization:** The carrier remains the existing actual difference of the real and rational-image sets. -/
noncomputable def irrationalTopology : V := subspaceTopology realTopology irrationalSet

/-- **Source:** Jech, Chapter 4, topology of the irrational subspace, p.42.
**Statement:** The stated open family is a topology on the actual irrational carrier.
**Proof:** Restrict the proved real topology to the irrational subset.
**Formalization:** The carrier bound follows from difference membership. -/
theorem irrational_topology : IsTopologyOn (irrationalTopology : V) irrationalSet :=
  subspaceTopology_isTopology real_topology (fun _ hx => (mem_diff.mp hx).1)

/-- **Source:** Jech, Chapter 4, inverse of the whole-line correspondence, p.42.
**Statement:** Evaluating the inverse graph and then the whole-line assignment recovers every irrational real.
**Proof:** Apply the internal bijection inverse law and evaluate the forward graph.
**Formalization:** The inverse is itself the actual reversed graph, without an additional selection. -/
theorem irrationalLineMap_inverse_value {x : V} (hx : x ∈ˢ (irrationalSet : V)) :
    irrationalLineReal (value (Jech.Chapter01.inverse irrationalLineMap) x) = x := by
  have hf := function_value_mem (inverse_isBijectionFrom irrationalLineMap_bijective).1 hx
  have he := bijection_value_inverse irrationalLineMap_bijective hx
  change value (graph baireSpace irrationalLineReal) _ = x at he
  rwa [value_graph_on baireSpace irrationalLineReal hf] at he

/-- **Source:** Jech, Chapter 4, continuity into the whole irrational line, p.42.
**Statement:** The integer-head and continued-fraction-tail graph is continuous into the irrational subspace.
**Proof:** Fix the head and use a tail cylinder mapping into a translated real interval.
**Formalization:** Local neighborhoods are actual Baire cylinders and actual traces of real-open intervals. -/
theorem irrationalLineMap_continuous :
    IsContinuousFrom (irrationalLineMap : V) baireSpace baireTopology irrationalSet irrationalTopology := by
  have hmap := (irrationalLineMap_bijective (V := V)).1
  refine ⟨hmap, ?_⟩
  intro U hU
  apply baire_isTopology.open_of_local
  intro f hfU
  obtain ⟨hf, hv⟩ := (preimage_mem_iff hmap).mp hfU
  change value (graph baireSpace irrationalLineReal) f ∈ˢ U at hv
  rw [value_graph_on baireSpace irrationalLineReal hf] at hv
  obtain ⟨W, hW, rfl⟩ := mem_subspaceTopology.mp hU
  obtain ⟨I, hI, hfI, hIW⟩ :=
    (intervals_basis_orderTopology real_dense real_noEndpoints).2.2 W hW _ (mem_inter.mp hv).2
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hI
  have hbounds := (mem_orderInterval.mp hfI).2
  let c : V := realOfRat (irrationalLineInteger f : Rat)
  have hc : c ∈ˢ (realSet : V) := realOfRat_mem _
  let J : V := orderInterval RealLT realSet (realSub a c) (realSub b c)
  have hJ : J ∈ˢ (realTopology : V) :=
    real_interval_open (realSub_mem_realSet ha hc) (realSub_mem_realSet hb hc)
  let C : V := inter irrationalUnitInterval J
  have hC : C ∈ˢ (irrationalUnitTopology : V) := mem_subspaceTopology.mpr ⟨J, hJ, rfl⟩
  have htf := baireTail_mem hf
  have htailC : continuedFractionReal (baireTail f) ∈ˢ C :=
    mem_inter.mpr ⟨continuedFractionReal_mem_unit _, mem_orderInterval.mpr
      ⟨(continuedFractionReal_spec _).1,
        (real_translated_bounds (continuedFractionReal_spec _).1 ha hb hc).mpr hbounds⟩⟩
  have htailPre : baireTail f ∈ˢ inverseImage (continuedFractionMap : V) C := by
    apply (preimage_mem_iff continuedFractionMap_function).mpr
    refine ⟨htf, ?_⟩
    change value (graph baireSpace continuedFractionReal) _ ∈ˢ C
    rwa [value_graph_on baireSpace continuedFractionReal htf]
  obtain ⟨n, hn, hprefix⟩ := baire_open_prefix
    (continuedFractionMap_continuous.2 C hC) htailPre
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  refine ⟨baireCylinder (bairePrefix f (vnat (N + 1))),
    baireCylinder_open (bairePrefix_mem hf (vnat_mem_omega _)), bairePrefix_self_mem hf, ?_⟩
  intro g hgC
  have hg := (mem_baireCylinder.mp hgC).1
  have hsplit := (baireHeadTail_prefix hf hg N).mp hgC
  have hki : irrationalLineInteger g = irrationalLineInteger f :=
    congrArg (fun z => signedNatural (naturalValue z)) hsplit.1
  have htg := baireTail_mem hg
  have hgv := ((preimage_mem_iff continuedFractionMap_function).mp (hprefix _ hsplit.2)).2
  change value (graph baireSpace continuedFractionReal) (baireTail g) ∈ˢ C at hgv
  rw [value_graph_on baireSpace continuedFractionReal htg] at hgv
  have hgb := (mem_orderInterval.mp (mem_inter.mp hgv).2).2
  have hgI : irrationalLineReal g ∈ˢ orderInterval RealLT realSet a b := by
    refine mem_orderInterval.mpr ⟨(mem_irrationalSet_iff.mp (irrationalLineReal_mem g)).1, ?_⟩
    rw [irrationalLineReal, hki]
    exact (real_translated_bounds (continuedFractionReal_spec _).1 ha hb hc).mp hgb
  apply (preimage_mem_iff hmap).mpr
  refine ⟨hg, ?_⟩
  change value (graph baireSpace irrationalLineReal) g ∈ˢ _
  rw [value_graph_on baireSpace irrationalLineReal hg]
  exact mem_inter.mpr ⟨irrationalLineReal_mem g, hIW _ hgI⟩

/-- **Source:** Jech, Chapter 4, continuity of the global expansion, p.42.
**Statement:** The inverse whole-line graph is continuous from the irrational subspace to Baire space.
**Proof:** A translated continued-fraction prefix interval inside its integer strip forces the required head and tail prefix.
**Formalization:** The local target neighborhood is an actual intersection of two real intervals with the irrational carrier. -/
theorem irrationalLineMap_inverse_continuous :
    IsContinuousFrom (Jech.Chapter01.inverse (irrationalLineMap : V))
      irrationalSet irrationalTopology baireSpace baireTopology := by
  have hinv := (inverse_isBijectionFrom (irrationalLineMap_bijective (V := V))).1
  refine ⟨hinv, ?_⟩
  intro U hU
  apply irrational_topology.open_of_local
  intro x hxU
  obtain ⟨hx, hfU⟩ := (preimage_mem_iff hinv).mp hxU
  let f := value (Jech.Chapter01.inverse (irrationalLineMap : V)) x
  have hf : f ∈ˢ (baireSpace : V) := function_value_mem hinv hx
  have hfx : irrationalLineReal f = x := irrationalLineMap_inverse_value hx
  obtain ⟨n, hn, hC⟩ := baire_open_prefix hU hfU
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  let a : V := realOfRat (continuedFractionLeft
    (continuedFractionMatrix (continuedFractionDigits (baireTail f)) N))
  let b : V := realOfRat (continuedFractionRight
    (continuedFractionMatrix (continuedFractionDigits (baireTail f)) N))
  let c : V := realOfRat (irrationalLineInteger f : Rat)
  let d : V := realOfRat ((irrationalLineInteger f + 1 : Int) : Rat)
  have ha : a ∈ˢ (realSet : V) := realOfRat_mem _
  have hb : b ∈ˢ (realSet : V) := realOfRat_mem _
  have hc : c ∈ˢ (realSet : V) := realOfRat_mem _
  have hd : d ∈ˢ (realSet : V) := realOfRat_mem _
  let I : V := orderInterval RealLT realSet (realAdd a c) (realAdd b c)
  let S : V := orderInterval RealLT realSet c d
  have hI : I ∈ˢ (realTopology : V) :=
    real_interval_open (realAdd_mem_realSet ha hc) (realAdd_mem_realSet hb hc)
  have hS : S ∈ˢ (realTopology : V) := real_interval_open hc hd
  have hxi : x ∈ˢ I := by
    rw [← hfx]
    have hbnd := continuedFractionReal_interior (baireTail f) N
    exact mem_orderInterval.mpr ⟨(mem_irrationalSet_iff.mp (irrationalLineReal_mem f)).1,
      realAdd_lt_add_right ha (continuedFractionReal_spec _).1 hc hbnd.1,
      realAdd_lt_add_right (continuedFractionReal_spec _).1 hb hc hbnd.2⟩
  have hxs : x ∈ˢ S := by
    rw [← hfx]
    exact mem_orderInterval.mpr ⟨(mem_irrationalSet_iff.mp (irrationalLineReal_mem f)).1,
      irrationalLineReal_bracket f⟩
  refine ⟨inter irrationalSet (inter I S),
    mem_subspaceTopology.mpr ⟨inter I S, real_topology.inter_mem hI hS, rfl⟩,
    mem_inter.mpr ⟨hx, mem_inter.mpr ⟨hxi, hxs⟩⟩, ?_⟩
  intro y hyN
  obtain ⟨hy, hyIS⟩ := mem_inter.mp hyN
  obtain ⟨hyI, hyS⟩ := mem_inter.mp hyIS
  let g := value (Jech.Chapter01.inverse (irrationalLineMap : V)) y
  have hg : g ∈ˢ (baireSpace : V) := function_value_mem hinv hy
  have hgy : irrationalLineReal g = y := irrationalLineMap_inverse_value hy
  have hstrip := (mem_orderInterval.mp hyS).2
  rw [← hgy] at hstrip
  have hki : irrationalLineInteger g = irrationalLineInteger f :=
    integer_interval_unique (irrationalLineReal_bracket g) hstrip
  have hhead : value g empty = value f empty :=
    naturalValue_injective (function_value_mem (mem_baireSpace.mp hg) empty_mem_omega)
      (function_value_mem (mem_baireSpace.mp hf) empty_mem_omega) (signedNatural_injective hki)
  have hib := (mem_orderInterval.mp hyI).2
  rw [← hgy, irrationalLineReal, hki] at hib
  have htailI : continuedFractionReal (baireTail g) ∈ˢ orderInterval RealLT realSet a b :=
    mem_orderInterval.mpr ⟨(continuedFractionReal_spec _).1,
      (realAdd_lt_iff ha (continuedFractionReal_spec _).1 hc).mp hib.1,
      (realAdd_lt_iff (continuedFractionReal_spec _).1 hb hc).mp hib.2⟩
  have htail := (continuedFraction_cylinder_iff_interval (baireTail_mem hf) (baireTail_mem hg) N).mpr htailI
  have hfull := (baireHeadTail_prefix hf hg N).mpr ⟨hhead, htail⟩
  exact (preimage_mem_iff hinv).mpr
    ⟨hy, hC _ (bairePrefixCylinder_succ_subset hf N _ hfull)⟩

/-- **Source:** Jech, Chapter 4, Baire space is homeomorphic to the irrationals, p.42.
**Statement:** The explicit integer-head and continued-fraction-tail graph is a homeomorphism onto the entire irrational line.
**Proof:** Combine the whole-line bijection with its checked continuity in both directions.
**Formalization:** The graph and its inverse are internal functions between the exact constructed topological carriers. -/
theorem irrationalLine_homeomorphism :
    IsHomeomorphismFrom (irrationalLineMap : V) baireSpace baireTopology irrationalSet irrationalTopology :=
  ⟨irrationalLineMap_bijective, irrationalLineMap_continuous, irrationalLineMap_inverse_continuous⟩

/-- **Source:** Jech, Chapter 4, the irrational-line model of Baire space, p.42.
**Statement:** Baire space is homeomorphic to the whole irrational subspace of the real line.
**Proof:** Use the explicitly constructed whole-line continued-fraction graph.
**Formalization:** This completes the source's whole-line conclusion; it strengthens the already proved cardinality comparison without repeating that exercise. -/
theorem baire_homeomorphic_irrationals :
    Homeomorphic (baireSpace : V) baireTopology irrationalSet irrationalTopology :=
  ⟨irrationalLineMap, irrationalLine_homeomorphism⟩

end Jech.Chapter04
