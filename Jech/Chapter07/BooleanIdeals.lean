import Jech.Chapter07.BooleanHomomorphisms
import Jech.Chapter07.Filters

/-!
# Ideals and filters in a Boolean algebra

The earlier notions of small and large subsets extend to abstract
Boolean algebras by replacing union with join, intersection with
meet, and inclusion with the Boolean order.

**Equation (7.13).** An ideal $I$ is a subset of the algebra that
contains zero, excludes one, is closed under binary joins, and is
downward closed in the Boolean order.

**Equation (7.14).** A filter $F$ contains one, excludes zero, is
closed under binary meets, and is upward closed. All ideals and
filters here are proper. On the power-set algebra these definitions
are exactly the earlier set-family definitions.

Complementation exchanges the two notions. The dual family consists
of those algebra members whose complements belong to the original
family. De Morgan's laws exchange the closure properties, and
order reversal exchanges upward and downward closure. Applying the
duality twice returns the original family.

## Kernels are ideals

For a homomorphism $h:B\to C$, its **kernel** is

$$\{x\in B:h(x)=0_C\},$$

as in equation (7.15). It is an ideal. The preserved zero belongs
to it, while the preserved unit does not because the target is
nontrivial. Join preservation gives join closure. Order preservation
and the fact that only zero lies below zero give downward closure.

These ideals record precisely the elements a homomorphism collapses
to zero. The subsequent quotient construction reverses this process:
starting from an ideal, it constructs a Boolean algebra in which
exactly those elements become zero.

<details class="proof" markdown="1">
<summary>Duality and kernel closure</summary>

If $I$ is an ideal, one is in its dual because its complement is
zero; zero is excluded because its complement is one. Complements
of two dual members belong to $I$, so their join belongs to $I$.
That join is the complement of the original meet. If a dual member
is increased, its complement decreases, and ideal closure applies.
The reverse filter-to-ideal argument uses the other De Morgan law.

For the kernel, the image of a join of two zero-image elements is
the join of two zeros, hence zero. If an element lies below a
zero-image element, its image lies below zero and must equal zero.
These arguments use no choice principle.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, equation (7.13), p.80.
**Definition:** A proper Boolean ideal contains zero, excludes one,
is closed under joins, and is downward closed in the carrier order.
**Rationale:** Abstracts the family of small subsets.
**Formalization:** The ideal itself is an actual internal subset of B. -/
structure IsBooleanIdeal (_hB : IsBooleanAlgebraOn B zero one join meet neg) (I : V) : Prop where
  subset : I ⊆ˢ B
  zero_mem : zero ∈ˢ I
  one_not_mem : ¬ one ∈ˢ I
  join_mem : ∀ {x y}, x ∈ˢ I → y ∈ˢ I → join x y ∈ˢ I
  downwards : ∀ {x y}, x ∈ˢ I → y ∈ˢ B → BooleanLE zero meet neg y x → y ∈ˢ I

/-- **Source:** Jech, Chapter 7, equation (7.14), p.80.
**Definition:** A proper Boolean filter contains one, excludes zero,
is closed under meets, and is upward closed in the carrier order.
**Rationale:** Abstracts the family of large subsets.
**Formalization:** The filter is an actual internal subset of B. -/
structure IsBooleanFilter (_hB : IsBooleanAlgebraOn B zero one join meet neg) (F : V) : Prop where
  subset : F ⊆ˢ B
  one_mem : one ∈ˢ F
  zero_not_mem : ¬ zero ∈ˢ F
  meet_mem : ∀ {x y}, x ∈ˢ F → y ∈ˢ F → meet x y ∈ˢ F
  upwards : ∀ {x y}, x ∈ˢ F → y ∈ˢ B → BooleanLE zero meet neg x y → y ∈ˢ F

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, ideal closure in (7.13), p.80.
**Statement:** A join belongs to an ideal exactly when both operands do.
**Proof:** Downward closure uses each operand's join bound; the reverse
direction is join closure.
**Formalization:** All operand memberships in the algebra are explicit. -/
theorem IsBooleanIdeal.join_mem_iff {I x y : V} (hI : IsBooleanIdeal hB I)
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    join x y ∈ˢ I ↔ x ∈ˢ I ∧ y ∈ˢ I :=
  ⟨fun h => ⟨hI.downwards h hx (hB.le_join_left hx hy),
    hI.downwards h hy (hB.le_join_right hx hy)⟩, fun h => hI.join_mem h.1 h.2⟩

/-- **Source:** Jech, Chapter 7, filter closure in (7.14), p.80.
**Statement:** A meet belongs to a filter exactly when both operands do.
**Proof:** Upward closure uses the two meet bounds; the reverse
direction is meet closure.
**Formalization:** Gives the abstract counterpart of intersection membership. -/
theorem IsBooleanFilter.meet_mem_iff {F x y : V} (hF : IsBooleanFilter hB F)
    (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    meet x y ∈ˢ F ↔ x ∈ˢ F ∧ y ∈ˢ F :=
  ⟨fun h => ⟨hF.upwards h hx (hB.meet_le_left hx hy),
    hF.upwards h hy (hB.meet_le_right hx hy)⟩, fun h => hF.meet_mem h.1 h.2⟩

/-- **Source:** Jech, Chapter 7, dual Boolean ideals and filters,
pp.80–81. **Definition:** The dual consists of carrier members whose
complements belong to the original family.
**Rationale:** Complementation reverses the order and exchanges join and meet.
**Formalization:** Separation bounds the family by the actual algebra carrier. -/
noncomputable def booleanDual (B : V) (neg : V → V) (F : V) : V :=
  sep B (fun x => neg x ∈ˢ F)

/-- **Source:** Jech, Chapter 7, dual-family membership, pp.80–81.
**Statement:** Membership in the dual is exactly carrier membership
and original membership of the complement.
**Proof:** Expand Separation.
**Formalization:** The carrier condition is retained explicitly. -/
theorem mem_booleanDual {F x : V} :
    x ∈ˢ booleanDual B neg F ↔ x ∈ˢ B ∧ neg x ∈ˢ F := mem_sep

/-- **Source:** Jech, Chapter 7, ideals and filters are dual, pp.80–81.
**Statement:** The dual of a proper Boolean ideal is a proper Boolean filter.
**Proof:** Use the constant-complement laws, De Morgan's law, and
order reversal. **Formalization:** Constructs all filter properties
on the actual dual family without a choice assumption. -/
theorem IsBooleanIdeal.dual_filter {I : V} (hI : IsBooleanIdeal hB I) :
    IsBooleanFilter hB (booleanDual B neg I) := by
  refine ⟨sep_subset, mem_booleanDual.mpr ⟨hB.one_mem, hB.neg_one.symm ▸ hI.zero_mem⟩,
    ?_, ?_, ?_⟩
  · intro h
    have hz := (mem_booleanDual.mp h).2
    rw [hB.neg_zero] at hz
    exact hI.one_not_mem hz
  · intro x y hx hy
    have hx' := mem_booleanDual.mp hx
    have hy' := mem_booleanDual.mp hy
    apply mem_booleanDual.mpr
    refine ⟨hB.meet_closed hx'.1 hy'.1, ?_⟩
    rw [hB.neg_meet hx'.1 hy'.1]
    exact hI.join_mem hx'.2 hy'.2
  · intro x y hx hy hxy
    have hx' := mem_booleanDual.mp hx
    exact mem_booleanDual.mpr ⟨hy,
      hI.downwards hx'.2 (hB.neg_closed hy) (hB.neg_antitone hx'.1 hy hxy)⟩

/-- **Source:** Jech, Chapter 7, filters and ideals are dual, pp.80–81.
**Statement:** The dual of a proper Boolean filter is a proper Boolean ideal.
**Proof:** Complements exchange the constants and binary operations;
order reversal exchanges the closure direction.
**Formalization:** Uses the proved abstract Boolean identities. -/
theorem IsBooleanFilter.dual_ideal {F : V} (hF : IsBooleanFilter hB F) :
    IsBooleanIdeal hB (booleanDual B neg F) := by
  refine ⟨sep_subset, mem_booleanDual.mpr ⟨hB.zero_mem, hB.neg_zero.symm ▸ hF.one_mem⟩,
    ?_, ?_, ?_⟩
  · intro h
    have ho := (mem_booleanDual.mp h).2
    rw [hB.neg_one] at ho
    exact hF.zero_not_mem ho
  · intro x y hx hy
    have hx' := mem_booleanDual.mp hx
    have hy' := mem_booleanDual.mp hy
    apply mem_booleanDual.mpr
    refine ⟨hB.join_closed hx'.1 hy'.1, ?_⟩
    rw [hB.neg_join hx'.1 hy'.1]
    exact hF.meet_mem hx'.2 hy'.2
  · intro x y hx hy hyx
    have hx' := mem_booleanDual.mp hx
    exact mem_booleanDual.mpr ⟨hy,
      hF.upwards hx'.2 (hB.neg_closed hy) (hB.neg_antitone hy hx'.1 hyx)⟩

/-- **Source:** Jech, Chapter 7, involution of Boolean duality,
pp.80–81. **Statement:** Dualizing a carrier subset twice returns it.
**Proof:** Complement twice and use the carrier's complement closure.
**Formalization:** An exact equality of the actual internal families. -/
theorem booleanDual_involution (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {F : V} (hF : F ⊆ˢ B) : booleanDual B neg (booleanDual B neg F) = F := by
  apply ext
  intro x
  constructor
  · intro hx
    have h := mem_booleanDual.mp hx
    have h' := (mem_booleanDual.mp h.2).2
    rwa [hB.neg_neg h.1] at h'
  · intro hx
    apply mem_booleanDual.mpr
    refine ⟨hF x hx, mem_booleanDual.mpr ⟨hB.neg_closed (hF x hx), ?_⟩⟩
    rwa [hB.neg_neg (hF x hx)]

/-- **Source:** Jech, Chapter 7, generalization of subset ideals,
p.80. **Statement:** Every proper ideal of subsets is the corresponding
Boolean ideal on the power-set algebra.
**Proof:** The carrier and join laws agree, and Boolean comparison
is precisely subset inclusion.
**Formalization:** Reuses the original set-ideal structure, avoiding
any alternate definition of ideals on a set. -/
theorem IsIdealOn.booleanIdeal {I S : V} (hI : IsIdealOn I S) :
    IsBooleanIdeal (setAlgebra_isBoolean (power_isSetAlgebra S) hI.carrier_ne_empty) I := by
  refine ⟨hI.subset_power, hI.empty_mem, hI.whole_not_mem, hI.union_mem, ?_⟩
  intro x y hx hy hyx
  exact hI.downwards hx ((booleanLE_set_iff_subset (mem_power.mp hy)).mp hyx)

/-- **Source:** Jech, Chapter 7, generalization of subset filters,
p.80. **Statement:** Every proper filter of subsets is the corresponding
Boolean filter on the power-set algebra.
**Proof:** The meet operation is intersection and Boolean order is inclusion.
**Formalization:** Reuses the existing actual family and filter witnesses. -/
theorem IsFilterOn.booleanFilter {F S : V} (hF : IsFilterOn F S) :
    IsBooleanFilter (setAlgebra_isBoolean (power_isSetAlgebra S) hF.carrier_ne_empty) F := by
  refine ⟨hF.subset_power, hF.whole_mem, hF.empty_not_mem, hF.inter_mem, ?_⟩
  intro x y hx hy hxy
  exact hF.upwards hx (mem_power.mp hy)
    ((booleanLE_set_iff_subset (hF.mem_subset hx)).mp hxy)

/-- **Source:** Jech, Chapter 7, homomorphism kernel (7.15), p.80.
**Definition:** The kernel is the source-carrier subset mapped to
the target zero. **Rationale:** It records exactly what the map
collapses to zero. **Formalization:** Bounded Separation constructs
the actual subset from the internal function graph. -/
noncomputable def booleanKernel (B targetZero f : V) : V :=
  sep B (fun x => value f x = targetZero)

/-- **Source:** Jech, Chapter 7, kernels are ideals after (7.15), p.80.
**Statement:** The kernel of every Boolean homomorphism is a proper
Boolean ideal. **Proof:** Preserve zero, unit and joins; use order
preservation to show downward closure of the zero fiber.
**Formalization:** The target's nontriviality proves properness. -/
theorem IsBooleanHomomorphism.kernel_ideal
    {C c0 c1 f : V} {cj cm : V → V → V} {cn : V → V}
    {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}
    (hf : IsBooleanHomomorphism hB hC f) :
    IsBooleanIdeal hB (booleanKernel B c0 f) := by
  refine ⟨sep_subset, mem_sep.mpr ⟨hB.zero_mem, hf.map_zero⟩, ?_, ?_, ?_⟩
  · intro h
    have he := (mem_sep.mp h).2
    rw [hf.map_one] at he
    exact hC.zero_ne_one he.symm
  · intro x y hx hy
    have hx' := mem_sep.mp hx
    have hy' := mem_sep.mp hy
    apply mem_sep.mpr
    refine ⟨hB.join_closed hx'.1 hy'.1, ?_⟩
    rw [hf.map_join hx'.1 hy'.1, hx'.2, hy'.2, hC.join_self hC.zero_mem]
  · intro x y hx hy hyx
    have hx' := mem_sep.mp hx
    apply mem_sep.mpr
    refine ⟨hy, ?_⟩
    have h := hf.monotone hy hx'.1 hyx
    rw [hx'.2] at h
    exact (hC.le_zero_iff (function_value_mem hf.function hy)).mp h

end Jech.Chapter07
