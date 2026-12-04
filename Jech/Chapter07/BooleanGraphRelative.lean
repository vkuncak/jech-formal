import Jech.Chapter02.BoundedGraphs
import Jech.Chapter07.BooleanGraphHomomorphisms

/-!
# Relative algebras of Boolean codes

The portion of a Boolean algebra below a positive element is again a
Boolean algebra. Its join and meet graphs are restricted from the
original code. Its complement graph first applies the ambient
complement and then projects the result below the new unit. The
projection is an onto homomorphism of actual codes.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

namespace BooleanGraph

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Definition:** The internal carrier of the part below a given element.
**Rationale:** This part uses the given element as its new unit.
**Formalization:** Separate the bounded members from the original carrier. -/
noncomputable def relativeCarrier (B a : V) : V :=
  sep (carrier B) (fun x => BooleanLE (zero B) (meet B) (neg B) x a)

/-- **Source:** Jech, Chapter 7, Exercise 7.23, p. 87.
**Definition:** The graph of the projection into the part below a.
**Rationale:** Meeting with a retains the part of each member below a.
**Formalization:** Separate the pairs of the given shape from the product of the two carriers. -/
noncomputable def relativeProjection (B a : V) : V :=
  boundedGraph (carrier B) (relativeCarrier B a) (meet B a)

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Definition:** The relative algebra code below a.
**Rationale:** Restrict join and meet and apply the relative projection after
ambient complementation.
**Formalization:** The operations are restrictions and a composite of internal graphs. -/
noncomputable def relative (B a : V) : V :=
  let A := relativeCarrier B a
  encode A (zero B) a (restrict (joinGraph B) (prod A A)) (restrict (meetGraph B) (prod A A))
    (compose (relativeProjection B a) (restrict (negGraph B) A))

variable {B a : V}

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Statement:** The relative code has the prescribed carrier.
**Proof:** Read the first coordinate of the tuple.
**Formalization:** The carrier equality holds for the construction on any two sets. -/
@[simp] theorem carrier_relative : carrier (relative B a) = relativeCarrier B a := by
  simp [relative]

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Statement:** The relative code retains the ambient zero.
**Proof:** Read the second coordinate of the tuple.
**Formalization:** Both zeros are elements of the same set universe. -/
@[simp] theorem zero_relative : zero (relative B a) = zero B := by
  simp [relative]

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Statement:** The chosen bound is the unit of the relative code.
**Proof:** Read the third coordinate of the tuple.
**Formalization:** The result is equality with the original selected element. -/
@[simp] theorem one_relative : one (relative B a) = a := by
  simp [relative]

private theorem restrict_function {f A C X Y : V} (hf : IsFunctionFrom f A C)
    (hX : X ⊆ˢ A) (hY : ∀ x, x ∈ˢ X → value f x ∈ˢ Y) :
    IsFunctionFrom (restrict f X) X Y := by
  refine ⟨restrict_isFunction hf.1 X, ext (fun x => ?_), ?_⟩
  · rw [mem_dom_restrict, hf.2.1]
    exact ⟨And.right, fun hx => ⟨hX x hx, hx⟩⟩
  · intro y hy
    obtain ⟨x, hp⟩ := mem_ran.mp hy
    have ⟨hpair, hx⟩ := kpair_mem_restrict.mp hp
    rw [← value_eq_of_pair hf.1 hpair]
    exact hY x hx

private theorem relative_subset : relativeCarrier B a ⊆ˢ carrier B := sep_subset

private theorem relative_square_subset :
    prod (relativeCarrier B a) (relativeCarrier B a) ⊆ˢ prod (carrier B) (carrier B) := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  exact kpair_mem_prod.mpr ⟨relative_subset x hx, relative_subset y hy⟩

private theorem projection_mem (hB : IsBooleanGraph B) (ha : a ∈ˢ carrier B)
    {x : V} (hx : x ∈ˢ carrier B) : meet B a x ∈ˢ relativeCarrier B a :=
  mem_sep.mpr ⟨hB.meet_closed ha hx, hB.toIsBooleanAlgebraOn.meet_le_left ha hx⟩

private theorem relativeLaws (hB : IsBooleanGraph B) (ha : a ∈ˢ carrier B) (hne : a ≠ zero B) :
    IsBooleanAlgebraOn (relativeCarrier B a) (zero B) a (join B) (meet B) (fun x => meet B a (neg B x)) := by
  let h := hB.toIsBooleanAlgebraOn
  have leA {x : V} (hx : x ∈ˢ relativeCarrier B a) : BooleanLE (zero B) (meet B) (neg B) x a :=
    (mem_sep.mp hx).2
  have memB {x : V} (hx : x ∈ˢ relativeCarrier B a) : x ∈ˢ carrier B := relative_subset x hx
  refine ⟨mem_sep.mpr ⟨h.zero_mem, h.zero_le ha⟩, mem_sep.mpr ⟨ha, h.le_refl ha⟩, hne.symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact mem_sep.mpr ⟨h.join_closed (memB hx) (memB hy), h.join_le (memB hx) (memB hy) ha (leA hx) (leA hy)⟩
  · intro x y hx hy
    have hm := h.meet_closed (memB hx) (memB hy)
    exact mem_sep.mpr ⟨hm, h.le_trans hm (memB hx) ha (h.meet_le_left (memB hx) (memB hy)) (leA hx)⟩
  · intro x hx
    exact projection_mem hB ha (h.neg_closed (memB hx))
  · exact fun hx hy => h.join_comm (memB hx) (memB hy)
  · exact fun hx hy => h.meet_comm (memB hx) (memB hy)
  · exact fun hx hy hz => h.join_assoc (memB hx) (memB hy) (memB hz)
  · exact fun hx hy hz => h.meet_assoc (memB hx) (memB hy) (memB hz)
  · exact fun hx hy hz => h.meet_join_distrib (memB hx) (memB hy) (memB hz)
  · exact fun hx hy hz => h.join_meet_distrib (memB hx) (memB hy) (memB hz)
  · exact fun hx hy => h.meet_join_absorb (memB hx) (memB hy)
  · exact fun hx hy => h.join_meet_absorb (memB hx) (memB hy)
  · intro x hx
    rw [h.join_meet_distrib (memB hx) ha (h.neg_closed (memB hx)),
      (h.le_iff_join_eq (memB hx) ha).mp (leA hx), h.join_neg (memB hx), h.meet_one ha]
  · intro x hx
    rw [← h.meet_assoc (memB hx) ha (h.neg_closed (memB hx)),
      (h.le_iff_meet_eq (memB hx) ha).mp (leA hx), h.meet_neg (memB hx)]

/-- **Source:** Jech, Chapter 7, Exercise 7.23, p. 87.
**Statement:** The projection is a function onto the relative carrier.
**Proof:** Each value lies below the bound and each member there is fixed by projection.
**Formalization:** The graph has the original carrier as its exact domain and
the relative carrier as its exact range. -/
theorem relativeProjection_isFunctionOnto (hB : IsBooleanGraph B) (ha : a ∈ˢ carrier B) :
    IsFunctionOnto (relativeProjection B a) (carrier B) (relativeCarrier B a) := by
  have hf : IsFunctionFrom (relativeProjection B a) (carrier B) (relativeCarrier B a) :=
    boundedGraph_isFunctionFrom (fun _ hx => projection_mem hB ha hx)
  refine ⟨hf, ext (fun x => ?_)⟩
  refine ⟨hf.2.2 x, fun hx => mem_ran.mpr ⟨x, ?_⟩⟩
  have hxB := relative_subset x hx
  have hle := (mem_sep.mp hx).2
  have he : meet B a x = x :=
    (hB.meet_comm ha hxB).trans ((hB.toIsBooleanAlgebraOn.le_iff_meet_eq hxB ha).mp hle)
  exact kpair_mem_boundedGraph.mpr ⟨hxB, hx, he.symm⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.23, p. 87.
**Statement:** The value of projection at an ambient member is its meet with a.
**Proof:** The graph contains the required pair inside the product bound.
**Formalization:** The bound a belongs to the ambient algebra. -/
theorem relativeProjection_value (hB : IsBooleanGraph B) (ha : a ∈ˢ carrier B)
    {x : V} (hx : x ∈ˢ carrier B) : value (relativeProjection B a) x = meet B a x :=
  value_boundedGraph hx (projection_mem hB ha hx)

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Statement:** Relative join agrees with ambient join on the relative carrier.
**Proof:** Restriction preserves the value at a retained ordered pair.
**Formalization:** Both sides evaluate internal operation graphs. -/
theorem join_relative (hB : IsBooleanGraph B)
    {x y : V} (hx : x ∈ˢ relativeCarrier B a) (hy : y ∈ˢ relativeCarrier B a) :
    join (relative B a) x y = join B x y := by
  rw [join, relative, joinGraph_encode]
  exact value_restrict hB.join_isFunction.1
    (hB.join_isFunction.2.1.symm ▸ kpair_mem_prod.mpr ⟨relative_subset x hx, relative_subset y hy⟩)
    (kpair_mem_prod.mpr ⟨hx, hy⟩)

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Statement:** Relative meet agrees with ambient meet on the relative carrier.
**Proof:** Restriction preserves the value at a retained ordered pair.
**Formalization:** Both sides evaluate internal operation graphs. -/
theorem meet_relative (hB : IsBooleanGraph B)
    {x y : V} (hx : x ∈ˢ relativeCarrier B a) (hy : y ∈ˢ relativeCarrier B a) :
    meet (relative B a) x y = meet B x y := by
  rw [meet, relative, meetGraph_encode]
  exact value_restrict hB.meet_isFunction.1
    (hB.meet_isFunction.2.1.symm ▸ kpair_mem_prod.mpr ⟨relative_subset x hx, relative_subset y hy⟩)
    (kpair_mem_prod.mpr ⟨hx, hy⟩)

private theorem relative_neg_function (hB : IsBooleanGraph B) :
    IsFunctionFrom (restrict (negGraph B) (relativeCarrier B a)) (relativeCarrier B a) (carrier B) :=
  restrict_function hB.neg_isFunction relative_subset
    (fun x hx => hB.neg_closed (relative_subset x hx))

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Statement:** Relative complement is the meet of the bound and the ambient complement.
**Proof:** Evaluate the composite graph at a relative carrier member.
**Formalization:** The complement graph first applies ambient complement on its
restricted domain, then applies the internal projection. -/
theorem neg_relative (hB : IsBooleanGraph B) (ha : a ∈ˢ carrier B)
    {x : V} (hx : x ∈ˢ relativeCarrier B a) :
    neg (relative B a) x = meet B a (neg B x) := by
  rw [neg, relative, negGraph_encode,
    value_compose_from (relativeProjection_isFunctionOnto hB ha).1 (relative_neg_function hB) hx,
    value_restrict hB.neg_isFunction.1 (hB.neg_isFunction.2.1.symm ▸ relative_subset x hx) hx]
  exact relativeProjection_value hB ha (hB.neg_closed (relative_subset x hx))

/-- **Source:** Jech, Chapter 7, relative Boolean algebras, p. 79.
**Statement:** The part of a coded Boolean algebra below a positive element is a valid code.
**Proof:** The restricted operations inherit their original values and the
complement is the meet of the bound and the ambient complement.
**Formalization:** The inherited Boolean laws apply to the restricted carrier,
and each new graph has its exact domain. -/
theorem isBooleanGraph_relative (hB : IsBooleanGraph B) (ha : a ∈ˢ carrier B)
    (hne : a ≠ zero B) : IsBooleanGraph (relative B a) := by
  have hrel := relativeLaws hB ha hne
  have hjoin : IsFunctionFrom (restrict (joinGraph B) (prod (relativeCarrier B a) (relativeCarrier B a)))
      (prod (relativeCarrier B a) (relativeCarrier B a)) (relativeCarrier B a) := by
    apply restrict_function hB.join_isFunction relative_square_subset
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact hrel.join_closed hx hy
  have hmeet : IsFunctionFrom (restrict (meetGraph B) (prod (relativeCarrier B a) (relativeCarrier B a)))
      (prod (relativeCarrier B a) (relativeCarrier B a)) (relativeCarrier B a) := by
    apply restrict_function hB.meet_isFunction relative_square_subset
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact hrel.meet_closed hx hy
  apply isBooleanGraph_encode _ hjoin hmeet
    (compose_isFunctionFrom (relativeProjection_isFunctionOnto hB ha).1 (relative_neg_function hB))
  apply hrel.congr_operations
  · intro x y hx hy
    simpa only [join, relative, joinGraph_encode] using join_relative hB hx hy
  · intro x y hx hy
    simpa only [meet, relative, meetGraph_encode] using meet_relative hB hx hy
  · intro x hx
    simpa only [neg, relative, negGraph_encode] using neg_relative hB ha hx

/-- **Source:** Jech, Chapter 7, Exercise 7.23, p. 87.
**Statement:** The projection onto the relative code preserves the constants and operations.
**Proof:** Distribute the meet with a across joins, use associativity for meets,
and compute the relative complement by the ambient De Morgan law.
**Formalization:** The projected values lie in the domain of the directly constructed
relative operation graphs. -/
theorem relativeProjection_homomorphism (hB : IsBooleanGraph B) (ha : a ∈ˢ carrier B) :
    IsBooleanGraphHomomorphism B (relative B a) (relativeProjection B a) := by
  have hP := (relativeProjection_isFunctionOnto hB ha).1
  have hval := fun {x : V} (hx : x ∈ˢ carrier B) => relativeProjection_value hB ha hx
  have hmem := fun {x : V} (hx : x ∈ˢ carrier B) => function_value_mem hP hx
  have hA := hB.toIsBooleanAlgebraOn
  refine ⟨by simpa only [carrier_relative] using hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zero_relative, hval hB.zero_mem, hA.meet_zero ha]
  · rw [one_relative, hval hB.one_mem, hA.meet_one ha]
  · intro x y hx hy
    rw [join_relative hB (hmem hx) (hmem hy), hval (hB.join_closed hx hy), hval hx, hval hy,
      hB.meet_join_distrib ha hx hy]
  · intro x y hx hy
    rw [meet_relative hB (hmem hx) (hmem hy), hval (hB.meet_closed hx hy), hval hx, hval hy]
    calc
      meet B a (meet B x y) = meet B (meet B a a) (meet B x y) := by rw [hA.meet_self ha]
      _ = meet B a (meet B a (meet B x y)) := hB.meet_assoc ha ha (hB.meet_closed hx hy)
      _ = meet B a (meet B (meet B a x) y) := by rw [hB.meet_assoc ha hx hy]
      _ = meet B a (meet B (meet B x a) y) := by rw [hB.meet_comm ha hx]
      _ = meet B a (meet B x (meet B a y)) := by rw [hB.meet_assoc hx ha hy]
      _ = meet B (meet B a x) (meet B a y) := (hB.meet_assoc ha hx (hB.meet_closed ha hy)).symm
  · intro x hx
    rw [neg_relative hB ha (hmem hx), hval (hB.neg_closed hx), hval hx, hA.neg_meet ha hx,
      hA.meet_join_distrib ha (hB.neg_closed ha) (hB.neg_closed hx),
      hB.meet_neg ha, hA.zero_join (hB.meet_closed ha (hB.neg_closed hx))]

end BooleanGraph
end Jech.Chapter07
