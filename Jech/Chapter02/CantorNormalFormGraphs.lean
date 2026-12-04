import Jech.Chapter02.CantorNormalFormArithmetic

/-!
# Cantor normal form as internal finite sequences

The terms of an expansion form two function graphs on a common finite
ordinal. A third graph records the partial sums, including zero and the
whole sum. A leading division term extends these three graphs by one
stage. Its remainder is a smaller ordinal, so transfinite induction
gives a finite domain for the entire expansion.

For uniqueness, the bounds of the leading interval determine its
exponent, then ordinal division recovers its coefficient and the
value of the tail. Induction on the actual finite domain identifies
both graphs.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, finite sum in Theorem 2.26, p. 24.
**Definition:** An internal finite sum is witnessed by a partial-sum
function on the successor of the length, beginning at zero, adding the
specified term at each successor, and ending at the stated value.
**Rationale:** The partial sums determine the value of the displayed
expansion. **Formalization:** Every stage is a value of the actual
internal history. -/
def IsFiniteCantorSum (a n B K : V) : Prop :=
  ∃ s : V, IsSequence s (vsucc n) ∧ value s empty = empty ∧
    (∀ i, i ∈ˢ n → value s (vsucc i) =
      ordinalAdd (value s i) (ordinalMul (ordinalPower omega (value B i)) (value K i))) ∧
    value s n = a

/-- **Source:** Jech, Chapter 2, Theorem 2.26, p. 24.
**Definition:** An internal Cantor normal form has positive finite length,
ordinal exponents, positive finite coefficients, decreasing exponents, and
the stated internal finite-sum value.
**Rationale:** These are exactly the textbook expansion requirements.
**Formalization:** The domains, exponent graph, coefficient graph,
and partial-sum witness are all internal sets. -/
structure IsSetCantorNormalForm (a n B K : V) : Prop where
  /-- The common sequence domain is a finite ordinal. -/
  finite : n ∈ˢ omega
  /-- There is at least one term. -/
  positive : n ≠ empty
  /-- The exponent graph has precisely that domain. -/
  exponents : IsSequence B n
  /-- The coefficient graph has precisely the same domain. -/
  coefficients : IsSequence K n
  /-- Each term has an ordinal exponent and a positive finite coefficient. -/
  terms : ∀ i, i ∈ˢ n → IsOrdinal (value B i) ∧
    value K i ∈ˢ omega ∧ value K i ≠ empty
  /-- Every later exponent is strictly smaller than every earlier exponent. -/
  decreasing : ∀ i, i ∈ˢ n → ∀ j, j ∈ˢ n → i ∈ˢ j → value B j ∈ˢ value B i
  /-- An actual internal partial-sum graph witnesses the expansion equation. -/
  sum : IsFiniteCantorSum a n B K

/-- **Source:** Jech, Chapter 2, value of a finite expansion in
Theorem 2.26, p. 24. **Statement:** The internal partial-sum recurrence
determines a unique final value for fixed finite exponent and coefficient
sequences. **Proof:** Finite induction equates every partial sum, hence
the final ones. **Formalization:** The result is independent of the chosen
partial-sum witness and uses induction on the internal domain. -/
theorem finiteCantorSum_unique {a b n B K : V} (hn : n ∈ˢ omega)
    (ha : IsFiniteCantorSum a n B K) (hb : IsFiniteCantorSum b n B K) : a = b := by
  obtain ⟨s, _, hs0, hsstep, hsN⟩ := ha
  obtain ⟨t, _, ht0, htstep, htN⟩ := hb
  have he := natural_induction (fun i => i ∈ˢ vsucc n → value s i = value t i) (by
    intro _
    exact hs0.trans ht0.symm) (by
    intro i _ ih hi
    have hin : i ∈ˢ n := by
      rcases mem_vsucc.mp hi with hit | he
      · exact (ordinal_natural hn).transitive _ _ hit (self_mem_vsucc i)
      · exact he ▸ self_mem_vsucc i
    rw [hsstep _ hin, htstep _ hin, ih (mem_vsucc.mpr (Or.inl hin))]) hn (self_mem_vsucc n)
  exact hsN.symm.trans (he.trans htN)

private theorem cnf_zero_mem_succ {n : V} (hn : n ∈ˢ (omega : V)) : empty ∈ˢ vsucc n :=
  (ordinal_natural hn).succ.zero_mem_iff.mpr (vsucc_ne_empty n)

private theorem cnf_succ_mem_succ {i n : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    vsucc i ∈ˢ vsucc n := by
  have h := (ordinal_natural hn).succ_subset_iff.mpr hi
  rcases (((ordinal_natural hn).mem hi).succ.subset_iff (ordinal_natural hn)).mp h with he | hlt
  · exact mem_vsucc.mpr (Or.inr he)
  · exact mem_vsucc.mpr (Or.inl hlt)

private theorem cnf_mem_of_succ_mem_succ {i n : V} (hn : n ∈ˢ (omega : V))
    (hi : vsucc i ∈ˢ vsucc n) : i ∈ˢ n := by
  rcases mem_vsucc.mp hi with hi | he
  · exact (ordinal_natural hn).transitive _ _ hi (self_mem_vsucc i)
  · exact he ▸ self_mem_vsucc i

private noncomputable def cnfPrepend (n x : V) (F : V → V) : V := by
  classical
  exact graph (vsucc n) (fun i => if i = empty then x else F (sUnion i))

private theorem cnfPrepend_sequence {n : V} (hn : n ∈ˢ (omega : V)) (x : V) (F : V → V) :
    IsSequence (cnfPrepend n x F) (vsucc n) := by
  unfold cnfPrepend
  exact ⟨(ordinal_natural hn).succ, graph_isFunction _ _, dom_graph _ _⟩

private theorem cnfPrepend_zero {n : V} (hn : n ∈ˢ (omega : V)) (x : V) (F : V → V) :
    value (cnfPrepend n x F) empty = x := by
  classical
  rw [cnfPrepend, value_graph_on _ _ (cnf_zero_mem_succ hn), ite_eq_left rfl]

private theorem cnfPrepend_succ {n i : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n)
    (x : V) (F : V → V) : value (cnfPrepend n x F) (vsucc i) = F i := by
  classical
  rw [cnfPrepend, value_graph_on _ _ (cnf_succ_mem_succ hn hi), ite_eq_right (vsucc_ne_empty i),
    ((ordinal_natural hn).mem hi).union_succ]

private noncomputable def cnfTail (n B : V) : V := graph n (fun i => value B (vsucc i))

private theorem cnfTail_sequence {n : V} (hn : n ∈ˢ (omega : V)) (B : V) :
    IsSequence (cnfTail n B) n :=
  ⟨ordinal_natural hn, graph_isFunction _ _, dom_graph _ _⟩

private theorem cnfTail_value {n i : V} (hi : i ∈ˢ n) (B : V) :
    value (cnfTail n B) i = value B (vsucc i) :=
  value_graph_on _ _ hi

private theorem cnfSequence_zero_eq {B K : V} (hB : IsSequence B empty) (hK : IsSequence K empty) : B = K := by
  apply function_ext hB.2.1 hK.2.1 (hB.2.2.trans hK.2.2.symm)
  intro i hi
  exact (not_mem_empty i (hB.2.2 ▸ hi)).elim

private structure CantorGraphTerms (n B K : V) : Prop where
  finite : n ∈ˢ omega
  exponents : IsSequence B n
  coefficients : IsSequence K n
  terms : ∀ i, i ∈ˢ n → IsOrdinal (value B i) ∧ value K i ∈ˢ omega ∧ value K i ≠ empty
  decreasing : ∀ i, i ∈ˢ n → ∀ j, j ∈ˢ n → i ∈ˢ j → value B j ∈ˢ value B i

private theorem CantorGraphTerms.tail {n B K : V} (h : CantorGraphTerms (vsucc n) B K)
    (hn : n ∈ˢ (omega : V)) : CantorGraphTerms n (cnfTail n B) (cnfTail n K) := by
  refine ⟨hn, cnfTail_sequence hn B, cnfTail_sequence hn K, ?_, ?_⟩
  · intro i hi
    rw [cnfTail_value hi, cnfTail_value hi]
    exact h.terms _ (cnf_succ_mem_succ hn hi)
  · intro i hi j hj hij
    rw [cnfTail_value hj, cnfTail_value hi]
    exact h.decreasing _ (cnf_succ_mem_succ hn hi) _ (cnf_succ_mem_succ hn hj)
      (cnf_succ_mem_succ (omega_transitive n j hn hj) hij)

private theorem CantorGraphTerms.prepend {n B K b k : V} (h : CantorGraphTerms n B K)
    (hb : IsOrdinal b) (hk : k ∈ˢ (omega : V)) (hkpos : k ≠ empty)
    (hbelow : ∀ i, i ∈ˢ n → value B i ∈ˢ b) :
    CantorGraphTerms (vsucc n) (cnfPrepend n b (value B)) (cnfPrepend n k (value K)) := by
  have hn := h.finite
  have hn' := vsucc_mem_omega hn
  refine ⟨hn', cnfPrepend_sequence hn b _, cnfPrepend_sequence hn k _, ?_, ?_⟩
  · intro i hi
    by_cases hi0 : i = empty
    · rw [hi0, cnfPrepend_zero hn, cnfPrepend_zero hn]
      exact ⟨hb, hk, hkpos⟩
    · obtain ⟨j, _, rfl⟩ := natural_is_successor (omega_transitive _ i hn' hi) hi0
      have hj := cnf_mem_of_succ_mem_succ hn hi
      rw [cnfPrepend_succ hn hj, cnfPrepend_succ hn hj]
      exact h.terms j hj
  · intro i hi j hj hij
    have hj0 : j ≠ empty := ne_empty_of_mem hij
    obtain ⟨j, _, rfl⟩ := natural_is_successor (omega_transitive _ j hn' hj) hj0
    have hjn := cnf_mem_of_succ_mem_succ hn hj
    rw [cnfPrepend_succ hn hjn]
    by_cases hi0 : i = empty
    · rw [hi0, cnfPrepend_zero hn]
      exact hbelow j hjn
    · obtain ⟨i, _, rfl⟩ := natural_is_successor (omega_transitive _ i hn' hi) hi0
      have hin := cnf_mem_of_succ_mem_succ hn hi
      rw [cnfPrepend_succ hn hin]
      exact h.decreasing i hin j hjn (cnf_mem_of_succ_mem_succ (omega_transitive n j hn hjn) hij)

private noncomputable def cnfTerm (B K i : V) : V :=
  ordinalMul (ordinalPower omega (value B i)) (value K i)

private theorem cnfTerm_ordinal {n B K : V} (h : CantorGraphTerms n B K) {i : V} (hi : i ∈ˢ n) :
    IsOrdinal (cnfTerm B K i) := by
  have ht := h.terms i hi
  exact ordinal_mul (ordinal_power ordinal_omega ht.1) (ordinal_natural ht.2.1)

private theorem cnfPower_subset_term {n B K : V} (h : CantorGraphTerms n B K) {i : V} (hi : i ∈ˢ n) :
    ordinalPower omega (value B i) ⊆ˢ cnfTerm B K i := by
  have ht := h.terms i hi
  have hK := ordinal_natural ht.2.1
  have hP := ordinal_power ordinal_omega ht.1
  have hmul := ordinalMul_mono_right hP ordinal_empty.succ hK
    (hK.succ_subset_iff.mpr (hK.zero_mem_iff.mpr ht.2.2))
  rwa [ordinalMul_one hP] at hmul

private theorem cnfSum_zero (B K : V) : IsFiniteCantorSum empty empty B K := by
  let S : V := graph (vsucc empty) (fun _ => empty)
  have h0 : value S empty = empty := value_graph_on _ _ (self_mem_vsucc empty)
  exact ⟨S, ⟨ordinal_empty.succ, graph_isFunction _ _, dom_graph _ _⟩, h0,
    fun i hi => (not_mem_empty i hi).elim, h0⟩

private theorem cnfSum_prepend {n B K C L r : V} (hn : n ∈ˢ (omega : V))
    (hhead : IsOrdinal (cnfTerm B K empty))
    (ht : ∀ i, i ∈ˢ n → IsOrdinal (cnfTerm C L i))
    (he : ∀ i, i ∈ˢ n → cnfTerm B K (vsucc i) = cnfTerm C L i)
    (h : IsFiniteCantorSum r n C L) :
    IsFiniteCantorSum (ordinalAdd (cnfTerm B K empty) r) (vsucc n) B K := by
  obtain ⟨S, _, h0, hstep, hfin⟩ := h
  let T := cnfPrepend (vsucc n) empty (fun i => ordinalAdd (cnfTerm B K empty) (value S i))
  have hn' := vsucc_mem_omega hn
  have hz := cnfPrepend_zero hn' (empty : V) (fun i => ordinalAdd (cnfTerm B K empty) (value S i))
  have hval {i : V} (hi : i ∈ˢ vsucc n) : value T (vsucc i) =
      ordinalAdd (cnfTerm B K empty) (value S i) := cnfPrepend_succ hn' hi _ _
  refine ⟨T, cnfPrepend_sequence hn' _ _, hz, ?_, ?_⟩
  · intro i hi
    change value T (vsucc i) = ordinalAdd (value T i) (cnfTerm B K i)
    by_cases hi0 : i = empty
    · rw [hi0, hval (cnf_zero_mem_succ hn), hz, h0, ordinalAdd_zero, ordinalAdd_zero_left hhead]
    · obtain ⟨j, _, rfl⟩ := natural_is_successor (omega_transitive _ i hn' hi) hi0
      have hj := cnf_mem_of_succ_mem_succ hn hi
      rw [hval hi, hval (mem_vsucc.mpr (Or.inl hj)), he j hj, hstep j hj]
      have hS (i : V) (hi : i ∈ˢ vsucc n) : IsOrdinal (value S i) := by
        have hiω := omega_transitive _ i hn' hi
        refine natural_induction (fun i => i ∈ˢ vsucc n → IsOrdinal (value S i)) ?_ ?_ hiω hi
        · intro _
          rw [h0]
          exact ordinal_empty
        · intro k _ ih hk
          have hkn := cnf_mem_of_succ_mem_succ hn hk
          rw [hstep k hkn]
          exact ordinal_add (ih (mem_vsucc.mpr (Or.inl hkn))) (ht k hkn)
      exact ordinalAdd_assoc hhead (hS j (mem_vsucc.mpr (Or.inl hj))) (ht j hj)
  · rw [hval (self_mem_vsucc n), hfin]

private theorem cnfTerm_tail {n B K i : V} (hi : i ∈ˢ n) :
    cnfTerm B K (vsucc i) = cnfTerm (cnfTail n B) (cnfTail n K) i := by
  rw [cnfTerm, cnfTerm, cnfTail_value hi, cnfTail_value hi]

private structure CantorGraphValue (a n B K : V) : Prop where
  sum : IsFiniteCantorSum a n B K
  ordinal : IsOrdinal a
  powers : ∀ i, i ∈ˢ n → ordinalPower omega (value B i) ⊆ˢ a
  bound : ∀ b, IsOrdinal b → (∀ i, i ∈ˢ n → value B i ∈ˢ b) → a ∈ˢ ordinalPower omega b

private theorem CantorGraphTerms.evaluate {n B K : V} (h : CantorGraphTerms n B K) :
    ∃ a, CantorGraphValue a n B K := by
  refine natural_induction (fun n => ∀ B K, CantorGraphTerms n B K →
    ∃ a, CantorGraphValue a n B K) ?_ ?_ h.finite B K h
  · intro B K _
    refine ⟨empty, cnfSum_zero B K, ordinal_empty, fun i hi => (not_mem_empty i hi).elim, ?_⟩
    intro b hb _
    exact (ordinal_power ordinal_omega hb).zero_mem_iff.mpr
      (ordinalPower_ne_zero ordinal_omega omega_ne_zero hb)
  · intro n hn ih B K h
    let C := cnfTail n B
    let L := cnfTail n K
    have htail : CantorGraphTerms n C L := h.tail hn
    obtain ⟨r, hr⟩ := ih C L htail
    have h0 := cnf_zero_mem_succ hn
    have hterm := cnfTerm_ordinal h h0
    have hsum := cnfSum_prepend hn hterm (fun _ hi => cnfTerm_ordinal htail hi)
      (fun _ hi => cnfTerm_tail hi) hr.sum
    refine ⟨ordinalAdd (cnfTerm B K empty) r, hsum, ordinal_add hterm hr.ordinal, ?_, ?_⟩
    · intro i hi
      by_cases he : i = empty
      · rw [he]
        exact (cnfPower_subset_term h h0).trans (ordinalAdd_left_subset hterm hr.ordinal)
      · obtain ⟨j, _, rfl⟩ := natural_is_successor (omega_transitive _ i h.finite hi) he
        have hj := cnf_mem_of_succ_mem_succ hn hi
        rw [← cnfTail_value hj B]
        exact (hr.powers j hj).trans (ordinalAdd_right_subset hterm hr.ordinal)
    · intro b hb hall
      have hfirst := h.terms _ h0
      have hrest := hr.bound (value B empty) hfirst.1 (by
        intro i hi
        rw [cnfTail_value hi]
        exact h.decreasing _ h0 _ (cnf_succ_mem_succ hn hi)
          (cnf_zero_mem_succ (omega_transitive n i hn hi)))
      have htop := cantor_term_remainder_lt hfirst.1 hfirst.2.1 hrest
      exact omegaPower_normal.monotone hfirst.1.succ hb (hb.succ_subset_iff.mpr (hall _ h0)) _ htop

private theorem CantorGraphTerms.evaluate_at {a n B K : V} (h : CantorGraphTerms n B K)
    (hs : IsFiniteCantorSum a n B K) : CantorGraphValue a n B K := by
  obtain ⟨r, hr⟩ := h.evaluate
  rwa [finiteCantorSum_unique h.finite hr.sum hs] at hr

private theorem CantorGraphTerms.value_ne_zero {a n B K : V} (h : CantorGraphTerms n B K)
    (hn : n ≠ empty) (hs : IsFiniteCantorSum a n B K) : a ≠ empty := by
  have h0 := (ordinal_natural h.finite).zero_mem_iff.mpr hn
  intro he
  have hp := (h.evaluate_at hs).powers _ h0
  rw [he] at hp
  exact ordinalPower_ne_zero ordinal_omega omega_ne_zero (h.terms _ h0).1 (eq_empty (fun x hx => not_mem_empty x (hp x hx)))

private theorem CantorGraphTerms.exponents_below {a n B K b : V} (h : CantorGraphTerms n B K)
    (hs : IsFiniteCantorSum a n B K) (hb : IsOrdinal b) (ha : a ∈ˢ ordinalPower omega b) :
    ∀ i, i ∈ˢ n → value B i ∈ˢ b := by
  intro i hi
  have hval := h.evaluate_at hs
  have hbi := (h.terms i hi).1
  rcases hbi.trichotomy hb with hlt | he | hgt
  · exact hlt
  · exact (hval.ordinal.not_mem_self (hval.powers i hi a (he.symm ▸ ha))).elim
  · have hpow := omegaPower_normal.monotone hb hbi (hbi.subset_of_mem hgt)
    exact (hval.ordinal.not_mem_self (hval.powers i hi a (hpow a ha))).elim

private theorem cantor_graph_expansion_exists (a : V) (ha : IsOrdinal a) :
    ∃ n B K, CantorGraphTerms n B K ∧ IsFiniteCantorSum a n B K := by
  refine ordinal_induction (fun a => ∃ n B K, CantorGraphTerms n B K ∧ IsFiniteCantorSum a n B K) ?_ a ha
  intro a ha ih
  by_cases hzero : a = empty
  · subst a
    let E : V := graph empty (fun _ => empty)
    have hE : IsSequence E empty := ⟨ordinal_empty, graph_isFunction _ _, dom_graph _ _⟩
    refine ⟨empty, E, E, ⟨empty_mem_omega, hE, hE, ?_, ?_⟩, cnfSum_zero E E⟩
    · exact fun i hi => (not_mem_empty i hi).elim
    · exact fun i hi => (not_mem_empty i hi).elim
  · obtain ⟨b, k, r, hb, _, hk, hkpos, hrb, hra, he⟩ := cantor_leading_term ha hzero
    obtain ⟨n, B, K, ht, hs⟩ := ih r hra
    let C := cnfPrepend n b (value B)
    let L := cnfPrepend n k (value K)
    have hcl : CantorGraphTerms (vsucc n) C L :=
      ht.prepend hb hk hkpos (ht.exponents_below hs hb hrb)
    have hn := ht.finite
    have hsum := cnfSum_prepend hn (cnfTerm_ordinal hcl (cnf_zero_mem_succ hn))
      (fun _ hi => cnfTerm_ordinal ht hi) (by
        intro i hi
        simp only [cnfTerm, C, L, cnfPrepend_succ hn hi]) hs
    refine ⟨vsucc n, C, L, hcl, ?_⟩
    dsimp only [C, L] at hsum
    rwa [cnfTerm, cnfPrepend_zero hn, cnfPrepend_zero hn, ← he] at hsum

private theorem CantorGraphTerms.decompose {a n B K : V} (h : CantorGraphTerms (vsucc n) B K)
    (hn : n ∈ˢ (omega : V)) (hs : IsFiniteCantorSum a (vsucc n) B K) :
    ∃ r, IsFiniteCantorSum r n (cnfTail n B) (cnfTail n K) ∧
      r ∈ˢ ordinalPower omega (value B empty) ∧ a = ordinalAdd (cnfTerm B K empty) r := by
  have htail := h.tail hn
  obtain ⟨r, hr⟩ := htail.evaluate
  have h0 := cnf_zero_mem_succ hn
  have hbound := hr.bound _ (h.terms _ h0).1 (by
    intro i hi
    rw [cnfTail_value hi]
    exact h.decreasing _ h0 _ (cnf_succ_mem_succ hn hi)
      (cnf_zero_mem_succ (omega_transitive n i hn hi)))
  have hsum := cnfSum_prepend hn (cnfTerm_ordinal h h0) (fun _ hi => cnfTerm_ordinal htail hi)
    (fun _ hi => cnfTerm_tail hi) hr.sum
  exact ⟨r, hr.sum, hbound, finiteCantorSum_unique h.finite hs hsum⟩

private theorem CantorGraphTerms.leading_interval {a n B K r : V} (h : CantorGraphTerms (vsucc n) B K)
    (hn : n ∈ˢ (omega : V)) (hs : IsFiniteCantorSum a (vsucc n) B K)
    (hr : r ∈ˢ ordinalPower omega (value B empty)) (he : a = ordinalAdd (cnfTerm B K empty) r) :
    ordinalPower omega (value B empty) ⊆ˢ a ∧ a ∈ˢ ordinalPower omega (vsucc (value B empty)) := by
  have h0 := cnf_zero_mem_succ hn
  have ht := h.terms _ h0
  refine ⟨(h.evaluate_at hs).powers _ h0, ?_⟩
  rw [he]
  exact cantor_term_remainder_lt ht.1 ht.2.1 hr

private theorem cnfLeading_unique {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b) (hc : IsOrdinal c)
    (hB : ordinalPower omega b ⊆ˢ a ∧ a ∈ˢ ordinalPower omega (vsucc b))
    (hC : ordinalPower omega c ⊆ˢ a ∧ a ∈ˢ ordinalPower omega (vsucc c)) : b = c := by
  rcases hb.trichotomy hc with hlt | he | hgt
  · have hpow := omegaPower_normal.monotone hb.succ hc (hc.succ_subset_iff.mpr hlt)
    exact (ha.not_mem_self (hC.1 a (hpow a hB.2))).elim
  · exact he
  · have hpow := omegaPower_normal.monotone hc.succ hb (hb.succ_subset_iff.mpr hgt)
    exact (ha.not_mem_self (hB.1 a (hpow a hC.2))).elim

private theorem cnfSequence_succ_ext {n B C : V} (hn : n ∈ˢ (omega : V))
    (hB : IsSequence B (vsucc n)) (hC : IsSequence C (vsucc n))
    (hhead : value B empty = value C empty) (htail : cnfTail n B = cnfTail n C) : B = C := by
  apply function_ext hB.2.1 hC.2.1 (hB.2.2.trans hC.2.2.symm)
  intro i hi
  have hi' := hB.2.2 ▸ hi
  by_cases he : i = empty
  · exact he.symm ▸ hhead
  · obtain ⟨j, _, rfl⟩ := natural_is_successor (omega_transitive _ i (vsucc_mem_omega hn) hi') he
    have hj := cnf_mem_of_succ_mem_succ hn hi'
    rw [← cnfTail_value hj B, ← cnfTail_value hj C, htail]

private theorem cantor_graph_expansion_unique {a n B K m C L : V}
    (h : CantorGraphTerms n B K) (g : CantorGraphTerms m C L)
    (hs : IsFiniteCantorSum a n B K) (gs : IsFiniteCantorSum a m C L) :
    n = m ∧ B = C ∧ K = L := by
  refine natural_induction (fun n => ∀ a B K m C L, CantorGraphTerms n B K → CantorGraphTerms m C L →
    IsFiniteCantorSum a n B K → IsFiniteCantorSum a m C L → n = m ∧ B = C ∧ K = L)
    ?_ ?_ h.finite a B K m C L h g hs gs
  · intro a B K m C L h g hs gs
    have ha := finiteCantorSum_unique h.finite hs (cnfSum_zero B K)
    have hm : m = empty := Classical.byContradiction (fun hm => g.value_ne_zero hm gs ha)
    subst m
    exact ⟨rfl, cnfSequence_zero_eq h.exponents g.exponents, cnfSequence_zero_eq h.coefficients g.coefficients⟩
  · intro n hn ih a B K m C L h g hs gs
    have hm : m ≠ empty := by
      intro he
      subst m
      exact h.value_ne_zero (vsucc_ne_empty n) hs (finiteCantorSum_unique g.finite gs (cnfSum_zero C L))
    obtain ⟨m, hmω, rfl⟩ := natural_is_successor g.finite hm
    obtain ⟨r, hrs, hr, hre⟩ := h.decompose hn hs
    obtain ⟨s, hss, hsr, hse⟩ := g.decompose hmω gs
    have ht := h.terms _ (cnf_zero_mem_succ hn)
    have gt := g.terms _ (cnf_zero_mem_succ hmω)
    have hlead := cnfLeading_unique (h.evaluate_at hs).ordinal ht.1 gt.1
      (h.leading_interval hn hs hr hre) (g.leading_interval hmω gs hsr hse)
    have hsum := hre.symm.trans hse
    unfold cnfTerm at hsum
    rw [← hlead] at hsum hsr
    obtain ⟨hcoef, he⟩ := ordinal_division_unique (ordinal_power ordinal_omega ht.1)
      (ordinal_natural ht.2.1) (ordinal_natural gt.2.1) hr hsr hsum
    subst s
    obtain ⟨he, hB, hK⟩ := ih r _ _ m _ _ (h.tail hn) (g.tail hmω) hrs hss
    subst m
    exact ⟨rfl, cnfSequence_succ_ext hn h.exponents g.exponents hlead hB,
      cnfSequence_succ_ext hn h.coefficients g.coefficients hcoef hK⟩

private theorem IsSetCantorNormalForm.graphTerms {a n B K : V} (h : IsSetCantorNormalForm a n B K) :
    CantorGraphTerms n B K :=
  ⟨h.finite, h.exponents, h.coefficients, h.terms, h.decreasing⟩

/-- **Source:** Jech, Chapter 2, uniqueness in Theorem 2.26, p. 24.
**Statement:** Two internal Cantor normal forms for one ordinal have the same length and the same exponent and coefficient graphs.
**Proof:** The leading-power intervals identify the exponent, and ordinal division identifies the coefficient and remainder. Finite induction identifies the tail graphs.
**Formalization:** Uniqueness is equality of the actual set-coded functions. -/
theorem IsSetCantorNormalForm.unique {a n B K m C L : V}
    (h : IsSetCantorNormalForm a n B K) (g : IsSetCantorNormalForm a m C L) :
    n = m ∧ B = C ∧ K = L :=
  cantor_graph_expansion_unique h.graphTerms g.graphTerms h.sum g.sum

/-- **Source:** Jech, Chapter 2, leading-exponent bound in Theorem 2.26, p. 24.
**Statement:** The first exponent of an internal normal form is at most its represented ordinal.
**Proof:** The leading omega power is included in the sum, and omega exponentiation is extensive.
**Formalization:** The first position of the exponent graph is the empty ordinal. -/
theorem IsSetCantorNormalForm.leading_exponent_le {a n B K : V}
    (h : IsSetCantorNormalForm a n B K) : value B empty ⊆ˢ a := by
  have h0 := (ordinal_natural h.finite).zero_mem_iff.mpr h.positive
  exact (omegaPower_extensive (h.terms _ h0).1).trans ((h.graphTerms.evaluate_at h.sum).powers _ h0)

/-- **Source:** Jech, Chapter 2, Theorem 2.26, p. 24.
**Statement:** Every nonzero ordinal has a unique internal finite Cantor normal form whose leading exponent is at most the ordinal.
**Proof:** Apply ordinal induction to the remainder after the leading term, and extend the remainder's graphs by one stage. The leading-power comparison and finite induction prove the bound and uniqueness.
**Formalization:** The witnesses are a positive finite ordinal and two actual function graphs. An internal partial-sum graph witnesses their sum. -/
theorem cantor_normal_form_set {a : V} (ha : IsOrdinal a) (hne : a ≠ empty) :
    ∃ n B K : V, IsSetCantorNormalForm a n B K ∧ value B empty ⊆ˢ a ∧
      ∀ m C L, IsSetCantorNormalForm a m C L → m = n ∧ C = B ∧ L = K := by
  obtain ⟨n, B, K, h, hs⟩ := cantor_graph_expansion_exists a ha
  have hn : n ≠ empty := by
    intro he
    subst n
    exact hne (finiteCantorSum_unique h.finite hs (cnfSum_zero B K))
  have hnf : IsSetCantorNormalForm a n B K :=
    ⟨h.finite, hn, h.exponents, h.coefficients, h.terms, h.decreasing, hs⟩
  exact ⟨n, B, K, hnf, hnf.leading_exponent_le, fun _ _ _ h' => h'.unique hnf⟩

end Jech.Chapter02
