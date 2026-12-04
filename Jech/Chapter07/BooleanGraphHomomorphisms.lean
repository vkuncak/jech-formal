import Jech.Chapter07.BooleanGraphBridge
import Jech.Chapter07.BooleanIsomorphisms

/-!
# Homomorphisms of Boolean algebra codes

A homomorphism is an internal function graph whose source is the
carrier coordinate of the source algebra. It preserves the constants
and the results of evaluating the operation graphs. A bijective
homomorphism has an internal inverse, and homomorphisms compose by
ordinary composition of relations.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, equation (7.12), p. 79.
**Definition:** An exact function from one code's carrier into another's that
preserves zero, the unit, join, meet and complement.
**Rationale:** Preservation is stated directly in terms of the code coordinates.
**Formalization:** The same graph is evaluated on both sides of each preservation law. -/
structure IsBooleanGraphHomomorphism (B C f : V) : Prop where
  function : IsFunctionFrom f (BooleanGraph.carrier B) (BooleanGraph.carrier C)
  map_zero : value f (BooleanGraph.zero B) = BooleanGraph.zero C
  map_one : value f (BooleanGraph.one B) = BooleanGraph.one C
  map_join : ∀ {x y}, x ∈ˢ BooleanGraph.carrier B → y ∈ˢ BooleanGraph.carrier B →
    value f (BooleanGraph.join B x y) = BooleanGraph.join C (value f x) (value f y)
  map_meet : ∀ {x y}, x ∈ˢ BooleanGraph.carrier B → y ∈ˢ BooleanGraph.carrier B →
    value f (BooleanGraph.meet B x y) = BooleanGraph.meet C (value f x) (value f y)
  map_neg : ∀ {x}, x ∈ˢ BooleanGraph.carrier B →
    value f (BooleanGraph.neg B x) = BooleanGraph.neg C (value f x)

/-- **Source:** Jech, Chapter 7, Boolean embeddings, p. 79.
**Definition:** A Boolean graph embedding is a homomorphism whose graph is injective.
**Rationale:** Preservation and injectivity identify the source with the image.
**Formalization:** Injectivity is a property of the graph already used by the homomorphism. -/
def IsBooleanGraphEmbedding (B C f : V) : Prop :=
  IsBooleanGraphHomomorphism B C f ∧ IsInjective f

/-- **Source:** Jech, Chapter 7, Boolean isomorphisms, p. 79.
**Definition:** A Boolean graph isomorphism is an embedding onto the target carrier.
**Rationale:** Surjectivity makes the inverse defined on the whole target.
**Formalization:** The actual range of the same graph equals the carrier coordinate. -/
def IsBooleanGraphIsomorphism (B C f : V) : Prop :=
  IsBooleanGraphEmbedding B C f ∧ ran f = BooleanGraph.carrier C

variable {B C D f g : V}

/-- **Source:** Jech, Chapter 7, equation (7.12), p. 79.
**Statement:** Evaluating a Boolean graph homomorphism on its source yields a target member.
**Proof:** Apply the graph's exact function predicate.
**Formalization:** Membership uses the projected carriers of the two codes. -/
theorem IsBooleanGraphHomomorphism.value_mem (hf : IsBooleanGraphHomomorphism B C f)
    {x : V} (hx : x ∈ˢ BooleanGraph.carrier B) : value f x ∈ˢ BooleanGraph.carrier C :=
  function_value_mem hf.function hx

/-- **Source:** Jech, Chapter 7, composing maps satisfying (7.12), p. 79.
**Statement:** The composite of Boolean graph homomorphisms is a Boolean graph homomorphism.
**Proof:** Evaluation of the composite is consecutive evaluation, so every preservation
law follows by applying the two given preservation laws in order.
**Formalization:** The function condition records the composite's exact source carrier. -/
theorem IsBooleanGraphHomomorphism.compose (hB : IsBooleanGraph B)
    (hg : IsBooleanGraphHomomorphism C D g) (hf : IsBooleanGraphHomomorphism B C f) :
    IsBooleanGraphHomomorphism B D (Jech.Chapter01.compose g f) := by
  refine ⟨compose_isFunctionFrom hg.function hf.function, ?_, ?_, ?_, ?_, ?_⟩
  · rw [value_compose_from hg.function hf.function hB.zero_mem, hf.map_zero, hg.map_zero]
  · rw [value_compose_from hg.function hf.function hB.one_mem, hf.map_one, hg.map_one]
  · intro x y hx hy
    rw [value_compose_from hg.function hf.function (hB.join_closed hx hy),
      hf.map_join hx hy, hg.map_join (hf.value_mem hx) (hf.value_mem hy),
      value_compose_from hg.function hf.function hx, value_compose_from hg.function hf.function hy]
  · intro x y hx hy
    rw [value_compose_from hg.function hf.function (hB.meet_closed hx hy),
      hf.map_meet hx hy, hg.map_meet (hf.value_mem hx) (hf.value_mem hy),
      value_compose_from hg.function hf.function hx, value_compose_from hg.function hf.function hy]
  · intro x hx
    rw [value_compose_from hg.function hf.function (hB.neg_closed hx), hf.map_neg hx,
      hg.map_neg (hf.value_mem hx), value_compose_from hg.function hf.function hx]

/-- **Source:** Jech, Chapter 7, equation (7.12), p. 79.
**Statement:** The graph homomorphism laws agree with the earlier laws specialized to
the evaluated operations.
**Proof:** Both presentations have the same six function and preservation fields.
**Formalization:** The graph of the map is unchanged by the comparison. -/
theorem isBooleanGraphHomomorphism_iff (hB : IsBooleanGraph B) (hC : IsBooleanGraph C) :
    IsBooleanGraphHomomorphism B C f ↔ IsBooleanHomomorphism hB.toIsBooleanAlgebraOn
      hC.toIsBooleanAlgebraOn f :=
  ⟨fun h => ⟨h.function, h.map_zero, h.map_one, h.map_join, h.map_meet, h.map_neg⟩,
    fun h => ⟨h.function, h.map_zero, h.map_one, h.map_join, h.map_meet, h.map_neg⟩⟩

/-- **Source:** Jech, Chapter 7, Boolean embeddings, p. 79.
**Statement:** Injective homomorphisms agree under the comparison of Boolean presentations.
**Proof:** Use the homomorphism comparison and keep the same injectivity proof.
**Formalization:** Injectivity is one predicate of the same graph in both presentations. -/
theorem isBooleanGraphEmbedding_iff (hB : IsBooleanGraph B) (hC : IsBooleanGraph C) :
    IsBooleanGraphEmbedding B C f ↔ IsBooleanEmbedding hB.toIsBooleanAlgebraOn hC.toIsBooleanAlgebraOn f :=
  and_congr_left_iff.mpr (fun _ => isBooleanGraphHomomorphism_iff hB hC)

/-- **Source:** Jech, Chapter 7, Boolean isomorphisms, p. 79.
**Statement:** Bijective homomorphisms agree under the comparison of Boolean presentations.
**Proof:** Keep the same injectivity and range equality and build the bijection
using the exact function already supplied by the homomorphism.
**Formalization:** The comparison fixes the actual domain, range and graph. -/
theorem isBooleanGraphIsomorphism_iff (hB : IsBooleanGraph B) (hC : IsBooleanGraph C) :
    IsBooleanGraphIsomorphism B C f ↔ IsBooleanIsomorphism hB.toIsBooleanAlgebraOn hC.toIsBooleanAlgebraOn f := by
  rw [IsBooleanGraphIsomorphism, isBooleanGraphEmbedding_iff hB hC, IsBooleanEmbedding, IsBooleanIsomorphism]
  exact ⟨fun h => ⟨h.1.1, h.1.1.function, h.1.2, h.2⟩,
    fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2⟩⟩

/-- **Source:** Jech, Chapter 7, Boolean automorphisms, p. 79.
**Statement:** The identity graph on a coded algebra's carrier is a Boolean graph isomorphism.
**Proof:** Use the checked identity isomorphism for the evaluated Boolean algebra.
**Formalization:** The graph is the identity on the actual carrier coordinate. -/
theorem booleanGraph_identity_isomorphism (hB : IsBooleanGraph B) :
    IsBooleanGraphIsomorphism B B (identityOrderMap (BooleanGraph.carrier B)) :=
  (isBooleanGraphIsomorphism_iff hB hB).mpr (boolean_identity_isomorphism hB.toIsBooleanAlgebraOn)

/-- **Source:** Jech, Chapter 7, Boolean isomorphisms, p. 79.
**Statement:** The inverse of a Boolean graph isomorphism is a Boolean graph isomorphism.
**Proof:** Invert the isomorphism of the evaluated operations and apply the comparison.
**Formalization:** Inversion swaps the two coordinates of each pair in the graph. -/
theorem IsBooleanGraphIsomorphism.inverse (hB : IsBooleanGraph B) (hC : IsBooleanGraph C)
    (hf : IsBooleanGraphIsomorphism B C f) :
    IsBooleanGraphIsomorphism C B (Jech.Chapter01.inverse f) :=
  (isBooleanGraphIsomorphism_iff hC hB).mpr ((isBooleanGraphIsomorphism_iff hB hC).mp hf).inverse

/-- **Source:** Jech, Chapter 7, Boolean isomorphisms, p. 79.
**Statement:** Two composable Boolean graph isomorphisms give an isomorphism.
**Proof:** Translate both maps to the earlier isomorphism predicate and compose.
**Formalization:** The result is an isomorphism of the actual composite graph. -/
theorem IsBooleanGraphIsomorphism.compose (hB : IsBooleanGraph B) (hC : IsBooleanGraph C)
    (hD : IsBooleanGraph D) (hg : IsBooleanGraphIsomorphism C D g) (hf : IsBooleanGraphIsomorphism B C f) :
    IsBooleanGraphIsomorphism B D (Jech.Chapter01.compose g f) :=
  (isBooleanGraphIsomorphism_iff hB hD).mpr
    (((isBooleanGraphIsomorphism_iff hC hD).mp hg).compose ((isBooleanGraphIsomorphism_iff hB hC).mp hf))

/-- **Source:** Jech, Chapter 7, equation (7.12), p. 79.
**Statement:** Encoding the source and target operations preserves and reflects
the homomorphism predicate of an existing internal map.
**Proof:** Use the agreement of each operation on its carrier and apply the
map's exact range condition to the inputs of the target operation.
**Formalization:** The ordered pairs of the homomorphism itself stay the same. -/
theorem isBooleanGraphHomomorphism_ofOperations_iff {b0 b1 c0 c1 : V}
    {bj bm cj cm : V → V → V} {bn cn : V → V}
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) :
    IsBooleanGraphHomomorphism (BooleanGraph.ofOperations B b0 b1 bj bm bn)
      (BooleanGraph.ofOperations C c0 c1 cj cm cn) f ↔ IsBooleanHomomorphism hB hC f := by
  constructor
  · intro hf
    have hF : IsFunctionFrom f B C := by
      simpa only [BooleanGraph.carrier_ofOperations] using hf.function
    have sourceMem {x : V} (hx : x ∈ˢ B) :
        x ∈ˢ BooleanGraph.carrier (BooleanGraph.ofOperations B b0 b1 bj bm bn) := by
      simpa only [BooleanGraph.carrier_ofOperations] using hx
    refine ⟨hF, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [BooleanGraph.zero_ofOperations] using hf.map_zero
    · simpa only [BooleanGraph.one_ofOperations] using hf.map_one
    · intro x y hx hy
      have h := hf.map_join (sourceMem hx) (sourceMem hy)
      simpa only [BooleanGraph.join_ofOperations hx hy,
        BooleanGraph.join_ofOperations (function_value_mem hF hx) (function_value_mem hF hy)] using h
    · intro x y hx hy
      have h := hf.map_meet (sourceMem hx) (sourceMem hy)
      simpa only [BooleanGraph.meet_ofOperations hx hy,
        BooleanGraph.meet_ofOperations (function_value_mem hF hx) (function_value_mem hF hy)] using h
    · intro x hx
      have h := hf.map_neg (sourceMem hx)
      simpa only [BooleanGraph.neg_ofOperations hx,
        BooleanGraph.neg_ofOperations (function_value_mem hF hx)] using h
  · intro hf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [BooleanGraph.carrier_ofOperations] using hf.function
    · simpa only [BooleanGraph.zero_ofOperations] using hf.map_zero
    · simpa only [BooleanGraph.one_ofOperations] using hf.map_one
    · intro x y hx hy
      simp only [BooleanGraph.carrier_ofOperations] at hx hy
      rw [BooleanGraph.join_ofOperations hx hy,
        BooleanGraph.join_ofOperations (function_value_mem hf.function hx) (function_value_mem hf.function hy)]
      exact hf.map_join hx hy
    · intro x y hx hy
      simp only [BooleanGraph.carrier_ofOperations] at hx hy
      rw [BooleanGraph.meet_ofOperations hx hy,
        BooleanGraph.meet_ofOperations (function_value_mem hf.function hx) (function_value_mem hf.function hy)]
      exact hf.map_meet hx hy
    · intro x hx
      simp only [BooleanGraph.carrier_ofOperations] at hx
      rw [BooleanGraph.neg_ofOperations hx, BooleanGraph.neg_ofOperations (function_value_mem hf.function hx)]
      exact hf.map_neg hx

end Jech.Chapter07
