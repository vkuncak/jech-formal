import Jech.Chapter05.FieldGraphAlgebraicity
import Jech.Chapter05.FieldGraphFiniteSums

/-!
# Finite linear combinations in an extension

The generators and their coefficients are finite function graphs on
a common internal ordinal. Multiplying a generator by its mapped
coefficient gives a term graph. A finite sum in the target field
evaluates the combination. Powers of one point form a generator graph
of this kind, and the associated combinations evaluate polynomials.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def powerStep (F x n : V) : V :=
  boundedGraph (prod n (FieldGraph.carrier F)) (FieldGraph.carrier F)
    (fun t => FieldGraph.mul F x (pairSecond t))

private theorem powerStep_result {F x n : V} (hF : IsFieldGraph F) (hx : x ∈ˢ FieldGraph.carrier F) :
    IsFunctionFrom (powerStep F x n) (prod n (FieldGraph.carrier F)) (FieldGraph.carrier F) := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨i, _, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairSecond_kpair]
  exact hF.mul_closed hx hy

private theorem value_powerStep {F x n i y : V} (hF : IsFieldGraph F)
    (hx : x ∈ˢ FieldGraph.carrier F) (hi : i ∈ˢ n) (hy : y ∈ˢ FieldGraph.carrier F) :
    value (powerStep F x n) (kpair i y) = FieldGraph.mul F x y := by
  unfold powerStep
  have h : FieldGraph.mul F x (pairSecond (kpair i y)) ∈ˢ FieldGraph.carrier F := by
    rw [pairSecond_kpair]
    exact hF.mul_closed hx hy
  rw [value_boundedGraph (kpair_mem_prod.mpr ⟨hi, hy⟩) h, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** The power of a point is the finite iteration of multiplication
by that point starting from the field's one.
**Rationale:** The finite recursive history computes successive powers.
**Formalization:** The recursion acts on actual operation graphs and internal naturals. -/
noncomputable def fieldGraphPower (F x n : V) : V :=
  finiteFold (FieldGraph.carrier F) (powerStep F x n) (FieldGraph.one F) n

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A finite power of a point lies in the same field.
**Proof:** The recursive graph keeps every value in the carrier.
**Formalization:** The exponent is an internal natural number. -/
theorem fieldGraphPower_mem {F x n : V} (hF : IsFieldGraph F)
    (hx : x ∈ˢ FieldGraph.carrier F) (hn : n ∈ˢ (omega : V)) :
    fieldGraphPower F x n ∈ˢ FieldGraph.carrier F :=
  finiteFold_mem hn hF.one_mem (powerStep_result hF hx)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The zeroth power of a carrier point is one.
**Proof:** The zero-length recursion retains its initial value.
**Formalization:** The exponent is the empty ordinal. -/
theorem fieldGraphPower_zero {F x : V} (hF : IsFieldGraph F)
    (hx : x ∈ˢ FieldGraph.carrier F) :
    fieldGraphPower F x empty = FieldGraph.one F :=
  finiteFold_zero hF.one_mem (powerStep_result hF hx)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The successor power is the point times its preceding power.
**Proof:** Both step graphs agree below the preceding index, and the
extra step performs one multiplication.
**Formalization:** Comparison is restricted to the common internal domain. -/
theorem fieldGraphPower_succ {F x n : V} (hF : IsFieldGraph F)
    (hx : x ∈ˢ FieldGraph.carrier F) (hn : n ∈ˢ (omega : V)) :
    fieldGraphPower F x (vsucc n) = FieldGraph.mul F x (fieldGraphPower F x n) := by
  unfold fieldGraphPower
  rw [finiteFold_succ hn hF.one_mem (powerStep_result hF hx) (powerStep_result hF hx)]
  · exact value_powerStep hF hx (self_mem_vsucc n) (fieldGraphPower_mem hF hx hn)
  · intro i hi y hy
    rw [value_powerStep hF hx hi hy, value_powerStep hF hx (mem_vsucc.mpr (Or.inl hi)) hy]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** Form the finite sequence of powers strictly below a given bound.
**Rationale:** Reduced polynomials are linear combinations of these powers.
**Formalization:** The graph uses bounded Separation on the domain and field carrier. -/
noncomputable def fieldGraphPowerSequence (F x n : V) : V :=
  boundedGraph n (FieldGraph.carrier F) (fieldGraphPower F x)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The power sequence has the given domain and values in the field.
**Proof:** Every index below a natural number is natural, and its power is in the carrier.
**Formalization:** This is an exact-domain function assertion. -/
theorem fieldGraphPowerSequence_isFunctionFrom {F x n : V} (hF : IsFieldGraph F)
    (hx : x ∈ˢ FieldGraph.carrier F) (hn : n ∈ˢ (omega : V)) :
    IsFunctionFrom (fieldGraphPowerSequence F x n) n (FieldGraph.carrier F) :=
  boundedGraph_isFunctionFrom (fun _ hi => fieldGraphPower_mem hF hx (omega_transitive _ _ hn hi))

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A value in the power sequence is the power at that index.
**Proof:** Evaluate the bounded graph at a domain member.
**Formalization:** The claim is on indices in the given internal domain. -/
theorem fieldGraphPowerSequence_value {F x n i : V} (hF : IsFieldGraph F)
    (hx : x ∈ˢ FieldGraph.carrier F) (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    value (fieldGraphPowerSequence F x n) i = fieldGraphPower F x i :=
  value_boundedGraph hi (fieldGraphPower_mem hF hx (omega_transitive _ _ hn hi))

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** Form the graph of the terms in a finite linear combination.
**Rationale:** Each coefficient is mapped to the generator's field before multiplication.
**Formalization:** Terms are constructed by bounded Separation. -/
noncomputable def fieldGraphCombinationTerms (F e s c n : V) : V :=
  boundedGraph n (FieldGraph.carrier F)
    (fun i => FieldGraph.mul F (value e (value c i)) (value s i))

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** A combination term is the mapped coefficient times the generator.
**Proof:** The prescribed product belongs to the field, so its pair is in the graph.
**Formalization:** The assertion assumes carrier membership of the inputs at that index. -/
theorem fieldGraphCombinationTerms_value {K F e s c n i : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hi : i ∈ˢ n)
    (hc : value c i ∈ˢ FieldGraph.carrier K) (hs : value s i ∈ˢ FieldGraph.carrier F) :
    value (fieldGraphCombinationTerms F e s c n) i =
      FieldGraph.mul F (value e (value c i)) (value s i) :=
  value_boundedGraph hi (hF.mul_closed (he.value_mem hc) hs)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** A finite linear combination is the internal sum of its terms.
**Rationale:** This combines a coefficient graph and a generator graph.
**Formalization:** The supplied length bounds both graph evaluations. -/
noncomputable def fieldGraphLinearCombination (F e s c n : V) : V :=
  fieldGraphFiniteSum F (fieldGraphCombinationTerms F e s c n) n

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** Being in a finite span means being a combination of a fixed
generator graph with coefficients in the base field.
**Rationale:** An explicit coefficient graph supplies each span witness.
**Formalization:** The coefficient graph has the same exact domain as the generators. -/
def InFieldGraphSpan (K F e s x : V) : Prop :=
  ∃ c, IsFunctionFrom c (dom s) (FieldGraph.carrier K) ∧
    fieldGraphLinearCombination F e s c (dom s) = x

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** An internal finite combination with bounded terms belongs to the target field.
**Proof:** Each term is a product of field elements, so the sum remains a carrier member.
**Formalization:** The domain bound is an internal natural. -/
theorem fieldGraphLinearCombination_mem {K F e s c n : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hn : n ∈ˢ (omega : V))
    (hs : ∀ i, i ∈ˢ n → value s i ∈ˢ FieldGraph.carrier F)
    (hc : ∀ i, i ∈ˢ n → value c i ∈ˢ FieldGraph.carrier K) :
    fieldGraphLinearCombination F e s c n ∈ˢ FieldGraph.carrier F := by
  apply fieldGraphFiniteSum_mem hF hn
  intro i hi
  rw [fieldGraphCombinationTerms_value hF he hi (hc i hi) (hs i hi)]
  exact hF.mul_closed (he.value_mem (hc i hi)) (hs i hi)

private theorem successor_index_mem {i n : V} (hn : n ∈ˢ (omega : V))
    (hi : i ∈ˢ n) : vsucc i ∈ˢ vsucc n := by
  have hN := ordinal_natural hn
  rcases ((hN.mem hi).succ.subset_iff hN).mp (hN.succ_subset_iff.mpr hi) with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Evaluating a coefficient graph gives the linear combination
of the corresponding powers.
**Proof:** Removing the first coefficient gives the tail Horner recursion.
The first power is one and the powers in the tail have an extra factor
of the evaluation point, which factors out of the internal sum.
**Formalization:** The coefficient and generator graphs have the same
internal ordinal as their domain. -/
theorem polynomialGraphEvaluate_eq_linearCombination {K F e x p : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hx : x ∈ˢ FieldGraph.carrier F)
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) (FieldGraph.carrier K)) :
    polynomialGraphEvaluate F e x p =
      fieldGraphLinearCombination F e (fieldGraphPowerSequence F x (dom p)) p (dom p) := by
  have inductive_goal (n : V) (hn : n ∈ˢ (omega : V)) :
      ∀ p, dom p = n → IsFunctionFrom p n (FieldGraph.carrier K) →
        polynomialGraphEvaluate F e x p =
          fieldGraphLinearCombination F e (fieldGraphPowerSequence F x n) p n := by
    refine natural_induction (fun n => ∀ p, dom p = n →
      IsFunctionFrom p n (FieldGraph.carrier K) →
      polynomialGraphEvaluate F e x p =
        fieldGraphLinearCombination F e (fieldGraphPowerSequence F x n) p n) ?_ ?_ hn
    · intro p hp hfun
      unfold fieldGraphLinearCombination
      rw [polynomialGraphEvaluate_zero_length hF hx he.isInjectionFrom.1 (hp.symm ▸ hfun) hp,
        fieldGraphFiniteSum_zero hF]
    · intro n hn' ih p hp hfun
      let tail := boundedGraph n (FieldGraph.carrier K) (fun i => value p (vsucc i))
      have htail : IsFunctionFrom tail n (FieldGraph.carrier K) :=
        boundedGraph_isFunctionFrom (fun _ hi => function_value_mem hfun (successor_index_mem hn' hi))
      have htailval (i : V) (hi : i ∈ˢ n) : value tail i = value p (vsucc i) :=
        value_boundedGraph hi (function_value_mem hfun (successor_index_mem hn' hi))
      have hts := fieldGraphPowerSequence_isFunctionFrom hF hx hn'
      have hps := fieldGraphPowerSequence_isFunctionFrom hF hx (vsucc_mem_omega hn')
      let ps := fieldGraphPowerSequence F x (vsucc n)
      let ts := fieldGraphPowerSequence F x n
      let big := fieldGraphCombinationTerms F e ps p (vsucc n)
      let small := fieldGraphCombinationTerms F e ts tail n
      let scaled := boundedGraph n (FieldGraph.carrier F) (fun i => FieldGraph.mul F x (value small i))
      have memSmall (i : V) (hi : i ∈ˢ n) : value small i ∈ˢ FieldGraph.carrier F := by
        rw [fieldGraphCombinationTerms_value hF he hi (function_value_mem htail hi)
          (function_value_mem hts hi)]
        exact hF.mul_closed (he.value_mem (function_value_mem htail hi)) (function_value_mem hts hi)
      have memBig (i : V) (hi : i ∈ˢ vsucc n) : value big i ∈ˢ FieldGraph.carrier F := by
        rw [fieldGraphCombinationTerms_value hF he hi (function_value_mem hfun hi)
          (function_value_mem hps hi)]
        exact hF.mul_closed (he.value_mem (function_value_mem hfun hi)) (function_value_mem hps hi)
      have scaledVal (i : V) (hi : i ∈ˢ n) :
          value scaled i = FieldGraph.mul F x (value small i) :=
        value_boundedGraph hi (hF.mul_closed hx (memSmall i hi))
      have shifted (i : V) (hi : i ∈ˢ n) : value scaled i = value big (vsucc i) := by
        have hi' := successor_index_mem hn' hi
        have hiω := omega_transitive _ _ hn' hi
        have hcoef := he.value_mem (function_value_mem hfun hi')
        have hpow := fieldGraphPower_mem hF hx hiω
        rw [scaledVal i hi,
          fieldGraphCombinationTerms_value hF he hi (function_value_mem htail hi)
            (function_value_mem hts hi),
          fieldGraphCombinationTerms_value hF he hi' (function_value_mem hfun hi')
            (function_value_mem hps hi'),
          htailval i hi]
        change FieldGraph.mul F x (FieldGraph.mul F (value e (value p (vsucc i)))
          (value (fieldGraphPowerSequence F x n) i)) =
          FieldGraph.mul F (value e (value p (vsucc i))) (value (fieldGraphPowerSequence F x (vsucc n)) (vsucc i))
        rw [fieldGraphPowerSequence_value hF hx hn' hi,
          fieldGraphPowerSequence_value hF hx (vsucc_mem_omega hn') hi', fieldGraphPower_succ hF hx hiω,
          ← hF.mul_assoc hx hcoef hpow, hF.mul_comm hx hcoef, hF.mul_assoc hcoef hx hpow]
      have hfirst : (empty : V) ∈ˢ vsucc n := by
        rcases ordinal_empty.trichotomy (ordinal_natural hn') with h | h | h
        · exact mem_vsucc.mpr (Or.inl h)
        · exact mem_vsucc.mpr (Or.inr h)
        · exact (not_mem_empty _ h).elim
      have hHead : value big empty = value e (value p empty) := by
        rw [fieldGraphCombinationTerms_value hF he hfirst (function_value_mem hfun hfirst)
          (function_value_mem hps hfirst)]
        change FieldGraph.mul F (value e (value p empty)) (value (fieldGraphPowerSequence F x (vsucc n)) empty) = _
        rw [fieldGraphPowerSequence_value hF hx (vsucc_mem_omega hn') hfirst, fieldGraphPower_zero hF hx,
          hF.mul_one (he.value_mem (function_value_mem hfun hfirst))]
      have hCons : dom p = vsucc (dom tail) := hp.trans (congrArg vsucc htail.2.1.symm)
      have hTailNat : dom tail ∈ˢ (omega : V) := htail.2.1.symm ▸ hn'
      rw [polynomialGraphEvaluate_cons hF hx he.isInjectionFrom.1 hTailNat (hp.symm ▸ hfun)
        (htail.2.1.symm ▸ htail) hCons (fun i hi => (htailval i (htail.2.1 ▸ hi)).symm)]
      rw [ih tail htail.2.1 htail]
      change _ = fieldGraphFiniteSum F big (vsucc n)
      rw [fieldGraphFiniteSum_head hF hn' memBig shifted, hHead,
        fieldGraphFiniteSum_mul_left hF hn' hx memSmall scaledVal]
      rfl
  exact inductive_goal (dom p) hn p rfl hp

end Jech.Chapter05
