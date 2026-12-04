import Jech.Chapter03.OrdinalSelections
import Jech.Chapter03.Hartogs
import Jech.Chapter03.CanonicalPairing

/-!
# Cofinality and regular cardinals

## How many stages are needed to approach a limit?

Let $\alpha>0$ be a limit ordinal. A subset $C\subseteq\alpha$ is
**cofinal** in $\alpha$ when $\sup C=\alpha$. Equivalently, every
$\xi<\alpha$ lies below some member of $C$. Thus a cofinal set reaches
arbitrarily far into the ordinal; it need not contain every point.

An increasing sequence $\langle\alpha_\xi:\xi<\beta\rangle$ is
cofinal in $\alpha$ when all its values are below $\alpha$ and their
supremum is $\alpha$. Here the indexing ordinal $\beta$ is itself a
nonzero limit. The **cofinality** of $\alpha$, written
$\operatorname{cf}\alpha$, is the least possible such length.
The identity enumeration witnesses that a length exists, so
$\operatorname{cf}\alpha\leq\alpha$.

Both qualifications on the target matter: the chapter's convention
counts zero as a limit ordinal, but the definition in this section
concerns positive limits. Likewise the values are strictly below the
target. Allowing the target itself as a constant value would change
the question completely.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, cofinality definition, p. 31.
**Definition:** A subset is cofinal in an ordinal when its union is that
ordinal. **Rationale:** Union is the supremum of a set of ordinals.
**Formalization:** The subset condition is included explicitly. -/
def IsCofinalSubset (C a : V) : Prop := C ⊆ˢ a ∧ sUnion C = a

/-- **Source:** Jech, Chapter 3, cofinal maps underlying Lemmas 3.7–3.9,
pp. 31–32. **Definition:** A map is cofinal when it maps its exact domain
into the target and the supremum of its range equals that target.
**Rationale:** This auxiliary notion does not require increasing values.
**Formalization:** All functions and their ranges are internal sets. -/
def IsCofinalMap (f b a : V) : Prop :=
  IsFunctionFrom f b a ∧ sequenceSup f = a

/-- **Source:** Jech, Chapter 3, definition of a cofinal sequence, p. 31.
**Definition:** An increasing cofinal sequence is a strictly increasing
cofinal map with nonzero limit length.
**Rationale:** This retains all the source's domain and limit requirements.
**Formalization:** Strict increase uses ordinal membership on both sides. -/
def IsIncreasingCofinalSequence (f b a : V) : Prop :=
  IsCofinalMap f b a ∧ IsLimitOrdinal b ∧ b ≠ empty ∧
    ∀ i, i ∈ˢ b → ∀ j, j ∈ˢ b → i ∈ˢ j → value f i ∈ˢ value f j

private theorem ordinal_le_lt {x y z : V} (hx : IsOrdinal x)
    (hy : IsOrdinal y) (hz : IsOrdinal z) (hxy : x ⊆ˢ y) (hyz : y ∈ˢ z) :
    x ∈ˢ z := by
  rcases (hx.subset_iff hy).mp hxy with he | h
  · exact he ▸ hyz
  · exact hz.transitive y x hyz h

private theorem above_two {a x y : V} (ha : IsLimitOrdinal a)
    (hx : x ∈ˢ a) (hy : y ∈ˢ a) :
    ∃ z, z ∈ˢ a ∧ x ∈ˢ z ∧ y ∈ˢ z := by
  rcases (ha.1.mem hx).trichotomy (ha.1.mem hy) with h | h | h
  · exact ⟨vsucc y, ha.succ_mem hy, mem_vsucc.mpr (Or.inl h), self_mem_vsucc y⟩
  · exact ⟨vsucc y, ha.succ_mem hy, h ▸ self_mem_vsucc y, self_mem_vsucc y⟩
  · exact ⟨vsucc x, ha.succ_mem hx, self_mem_vsucc x, mem_vsucc.mpr (Or.inl h)⟩

/-- **Source:** Jech, Chapter 3, suprema and boundedness, pp. 31–32.
**Statement:** A function taking values below an ordinal has an ordinal
supremum no greater than that ordinal. **Proof:** Its range consists of
ordinals, each contained in the target; apply the union properties.
**Formalization:** No monotonicity or nonempty domain is required. -/
theorem ordinal_sup_of_function {f b a : V} (ha : IsOrdinal a)
    (hf : IsFunctionFrom f b a) :
    IsOrdinal (sequenceSup f) ∧ sequenceSup f ⊆ˢ a := by
  refine ⟨ordinal_sequenceSup (fun y hy => ha.mem (hf.2.2 y hy)), ?_⟩
  exact union_subset_iff.mpr (fun y hy => ha.subset_of_mem (hf.2.2 y hy))

/-- **Source:** Jech, Chapter 3, cofinality and unboundedness, p. 31.
**Statement:** A map into an ordinal is cofinal exactly when every target
member lies strictly below some value. **Proof:** Expand membership in
the union of the range. **Formalization:** This characterization retains
an actual domain position witnessing each comparison. -/
theorem cofinalMap_iff_above {f b a : V} (ha : IsOrdinal a)
    (hf : IsFunctionFrom f b a) :
    IsCofinalMap f b a ↔ ∀ x, x ∈ˢ a → ∃ i, i ∈ˢ b ∧ x ∈ˢ value f i := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hf.1).mp (h.2.symm ▸ hx)
    exact ⟨i, hf.2.1 ▸ hi, hxi⟩
  · intro h
    refine ⟨hf, Subset.antisymm (ordinal_sup_of_function ha hf).2 ?_⟩
    intro x hx
    obtain ⟨i, hi, hxi⟩ := h x hx
    exact (mem_sequenceSup hf.1).mpr ⟨i, hf.2.1.symm ▸ hi, hxi⟩

/-- **Source:** Jech, Chapter 3, definition of bounded subsets, p. 32.
**Statement:** A noncofinal function into an ordinal has supremum strictly
below that ordinal. **Proof:** Its supremum is an ordinal contained in
the target; failure of equality makes the inclusion strict.
**Formalization:** The bound is the constructed internal range supremum. -/
theorem bounded_of_not_cofinal {f b a : V} (ha : IsOrdinal a)
    (hf : IsFunctionFrom f b a) (hn : ¬ IsCofinalMap f b a) :
    sequenceSup f ∈ˢ a := by
  have hs := ordinal_sup_of_function ha hf
  exact hs.1.mem_of_subset_of_ne ha hs.2 (fun he => hn ⟨hf, he⟩)

/-- **Source:** Jech, Chapter 3, existence of cofinal sequences, p. 31.
**Statement:** The identity enumeration of a nonzero limit ordinal is an
increasing cofinal sequence. **Proof:** Its range is the ordinal itself,
whose union equals itself; identity preserves membership.
**Formalization:** This supplies the witness needed for the least-length
definition without assuming a set of all possible lengths. -/
theorem identity_increasing_cofinal {a : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) : IsIncreasingCofinalSequence (identityOrderMap a) a a := by
  have hi := identityOrderMap_bijective a
  refine ⟨⟨hi.1, ?_⟩, ha, hne, ?_⟩
  · change sUnion (ran (identityOrderMap a)) = a
    rw [hi.2.2]
    exact ha.1.limit_iff_union_eq.mp ha
  · intro i hi j hj hij
    rw [value_identityOrderMap hi, value_identityOrderMap hj]
    exact hij

private def IsLeastIncreasingCofinalLength (a c : V) : Prop :=
  (∃ f, IsIncreasingCofinalSequence f c a) ∧
    ∀ b, (∃ f, IsIncreasingCofinalSequence f b a) → b = c ∨ c ∈ˢ b

private noncomputable def cofinalityBound (a : V) : V := by
  classical
  exact if IsOrdinal a then vsucc a else hartogs a

private noncomputable def cofinalityCandidates (a : V) : V :=
  sep (cofinalityBound a) (IsLeastIncreasingCofinalLength a)

/-- **Source:** Jech, Chapter 3, definition of cofinality, p. 31.
**Definition:** Take the union of the set of least lengths of strictly increasing cofinal sequences.
**Rationale:** The set is a singleton when a least length exists and is empty otherwise.
**Formalization:** Separation is bounded by the successor of an ordinal target or by the Hartogs
ordinal of an arbitrary set. Taking the union reads the sole candidate or returns zero. -/
noncomputable def cofinality (a : V) : V := sUnion (cofinalityCandidates a)

private theorem cofinalityCandidates_eq_sing {a c : V} (hc : c ∈ˢ cofinalityBound a)
    (hm : IsLeastIncreasingCofinalLength a c) : cofinalityCandidates a = sing c := by
  apply ext
  intro d
  constructor
  · intro hd
    have hd' := (mem_sep.mp hd).2
    rcases hm.2 d hd'.1 with he | hcd
    · exact mem_sing.mpr he
    · rcases hd'.2 c hm.1 with he | hdc
      · exact mem_sing.mpr he.symm
      · obtain ⟨f, hf⟩ := hd'.1
        exact ((hf.2.1.1).mem_asymm hcd hdc).elim
  · intro hd
    obtain rfl := mem_sing.mp hd
    exact mem_sep.mpr ⟨hc, hm⟩

/-- **Source:** Jech, Chapter 3, cofinality definition, p. 31.
**Statement:** A nonzero value of cofinality has an increasing cofinal sequence of exactly that length.
**Proof:** Its candidate set is nonempty. Any member of that set is the unique least length.
**Formalization:** The sequence is an internal graph and the least length is read by Union. -/
theorem cofinality_has_increasing_sequence {a : V} (hne : cofinality a ≠ empty) :
    ∃ f, IsIncreasingCofinalSequence f (cofinality a) a := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨c, hc, _⟩ := mem_sUnion.mp hx
  obtain ⟨hc', hc''⟩ := mem_sep.mp hc
  rw [cofinality, cofinalityCandidates_eq_sing hc' hc'', sUnion_sing]
  exact hc''.1

/-- **Source:** Jech, Chapter 3, cofinal sequences of ordinals, pp. 31–32.
**Statement:** An ordinal with a strictly increasing cofinal sequence is a positive limit ordinal.
**Proof:** The sequence has nonzero length, consists of ordinal members of the target,
and has supremum equal to the target.
**Formalization:** Nonzeroness and the limit condition refer to the actual ordinal target. -/
theorem increasingCofinalSequence_target_positiveLimit {a c f : V} (ha : IsOrdinal a)
    (hf : IsIncreasingCofinalSequence f c a) : IsLimitOrdinal a ∧ a ≠ empty := by
  have hlim := sequenceSup_limit_of_terms_below hf.1.1.1
    (fun i hi => ha.mem (function_value_mem hf.1.1 (hf.1.1.2.1 ▸ hi)))
    (fun i hi => hf.1.2.symm ▸ function_value_mem hf.1.1 (hf.1.1.2.1 ▸ hi))
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hf.2.2.1
  exact ⟨hf.1.2 ▸ hlim, ne_empty_of_mem (function_value_mem hf.1.1 hi)⟩

/-- **Source:** Jech, Chapter 3, cofinality definition, p. 31.
**Statement:** Any ordinal length satisfying the original least-length specification equals the bounded cofinality.
**Proof:** For ordinal targets the identity sequence gives a bound. For an arbitrary
set, the increasing sequence is injective and therefore bounded by Hartogs.
**Formalization:** This checks agreement with the least-length specification on all targets. -/
theorem cofinality_eq_of_least_increasing_length {a c : V} (hc : ∃ f, IsIncreasingCofinalSequence f c a)
    (hmin : ∀ b, (∃ f, IsIncreasingCofinalSequence f b a) → b = c ∨ c ∈ˢ b) : cofinality a = c := by
  classical
  obtain ⟨f, hf⟩ := hc
  have hcB : c ∈ˢ cofinalityBound a := by
    unfold cofinalityBound
    by_cases ha : IsOrdinal a
    · rw [ite_eq_left ha]
      obtain ⟨hlim, hne⟩ := increasingCofinalSequence_target_positiveLimit ha hf
      rcases hmin a ⟨identityOrderMap a, identity_increasing_cofinal hlim hne⟩ with he | hmem
      · exact mem_vsucc.mpr (Or.inr he.symm)
      · exact mem_vsucc.mpr (Or.inl hmem)
    · rw [ite_eq_right ha]
      apply mem_hartogs_iff.mpr
      have hco := hf.2.1.1
      refine ⟨hco, ⟨f, hf.1.1, ?_⟩⟩
      intro i j z hiz hjz
      have hi : i ∈ˢ c := hf.1.1.2.1 ▸ mem_dom.mpr ⟨z, hiz⟩
      have hj : j ∈ˢ c := hf.1.1.2.1 ▸ mem_dom.mpr ⟨z, hjz⟩
      have hv := (value_eq_of_pair hf.1.1.1 hiz).trans (value_eq_of_pair hf.1.1.1 hjz).symm
      rcases hco.wellOrder.trichotomy hi hj with hlt | he | hgt
      · have h := hf.2.2.2 i hi j hj hlt
        exact (not_mem_self _ (hv ▸ h)).elim
      · exact he
      · have h := hf.2.2.2 j hj i hi hgt
        exact (not_mem_self _ (hv ▸ h)).elim
  rw [cofinality, cofinalityCandidates_eq_sing hcB ⟨⟨f, hf⟩, hmin⟩, sUnion_sing]

/-- **Source:** Jech, Chapter 3, cofinality definition, p. 31.
**Statement:** The totalized cofinality is zero exactly when no strictly increasing cofinal sequence exists.
**Proof:** A sequence gives a nonempty class of possible ordinal lengths and hence a least one.
Its nonzero length is the cofinality. Conversely a nonzero cofinality supplies such a sequence.
**Formalization:** The fallback agrees with the original least-length convention. -/
theorem cofinality_eq_empty_iff_no_increasing_sequence {a : V} :
    cofinality a = empty ↔ ¬ ∃ c f, IsIncreasingCofinalSequence f c a := by
  constructor
  · intro he hex
    obtain ⟨c, hc, hleast⟩ := ordinal_class_least
      (fun b => ∃ f, IsIncreasingCofinalSequence f b a)
      (fun _ hb => by obtain ⟨f, hf⟩ := hb; exact hf.2.1.1) hex
    obtain ⟨f, hf⟩ := hc
    exact hf.2.2.1 ((cofinality_eq_of_least_increasing_length ⟨f, hf⟩ hleast).symm.trans he)
  · intro h
    apply Classical.byContradiction
    intro hne
    obtain ⟨f, hf⟩ := cofinality_has_increasing_sequence hne
    exact h ⟨cofinality a, f, hf⟩

/-- **Source:** Jech, Chapter 3, cofinality definition, p. 31.
**Statement:** A positive limit has an increasing cofinal sequence of
length equal to its cofinality, and no shorter such length exists.
**Proof:** Apply the ordinal class least-member theorem, using the identity
sequence for existence and the successor of the target for a bound.
**Formalization:** This is the exact source specification of the totalized cofinality operation. -/
theorem cofinality_spec {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    (∃ f, IsIncreasingCofinalSequence f (cofinality a) a) ∧
      ∀ b, (∃ f, IsIncreasingCofinalSequence f b a) →
        b = cofinality a ∨ cofinality a ∈ˢ b := by
  classical
  have hId := identity_increasing_cofinal ha hne
  obtain ⟨c, hc, hmin⟩ := ordinal_class_least
    (fun b => ∃ f, IsIncreasingCofinalSequence f b a)
    (fun _ hb => by obtain ⟨f, hf⟩ := hb; exact hf.2.1.1)
    ⟨a, identityOrderMap a, hId⟩
  have hcB : c ∈ˢ cofinalityBound a := by
    unfold cofinalityBound
    rw [ite_eq_left ha.1]
    rcases hmin a ⟨identityOrderMap a, hId⟩ with he | hm
    · exact mem_vsucc.mpr (Or.inr he.symm)
    · exact mem_vsucc.mpr (Or.inl hm)
  rw [cofinality, cofinalityCandidates_eq_sing hcB ⟨hc, hmin⟩, sUnion_sing]
  exact ⟨hc, hmin⟩

/-- **Source:** Jech, Chapter 3, observations after the cofinality definition,
p. 31. **Statement:** Cofinality is itself a nonzero limit ordinal.
**Proof:** Read the domain conditions of its witnessing cofinal sequence.
**Formalization:** The nonzero hypothesis on the original limit is explicit. -/
theorem cofinality_isLimit {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    IsLimitOrdinal (cofinality a) ∧ cofinality a ≠ empty := by
  obtain ⟨f, hf⟩ := (cofinality_spec ha hne).1
  exact ⟨hf.2.1, hf.2.2.1⟩

/-- **Source:** Jech, Chapter 3, leastness of cofinality, p. 31.
**Statement:** The cofinality is no greater than the length of any increasing
cofinal sequence. **Proof:** Turn leastness into ordinal inclusion.
**Formalization:** Both ordinals are obtained from the sequence specifications. -/
theorem cofinality_minimal {a b f : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) (hf : IsIncreasingCofinalSequence f b a) :
    cofinality a ⊆ˢ b := by
  rcases (cofinality_spec ha hne).2 b ⟨f, hf⟩ with he | h
  · exact he ▸ Subset.refl _
  · exact hf.2.1.1.subset_of_mem h

/-- **Source:** Jech, Chapter 3, the inequality after the definition, p. 31.
**Statement:** The cofinality of a positive limit is at most that limit.
**Proof:** Use its identity cofinal enumeration.
**Formalization:** The comparison is ordinal inclusion. -/
theorem cofinality_le {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    cofinality a ⊆ˢ a :=
  cofinality_minimal ha hne (identity_increasing_cofinal ha hne)

/-!
## Removing the increasingness restriction from length bounds

The definition uses increasing sequences, but a useful stronger fact is
that **any** cofinal map from an ordinal $\beta$ already implies
$\operatorname{cf}\alpha\leq\beta$. Repeated values and changes of
direction do not make a shorter cofinal enumeration possible.

We prove this fact explicitly. It is the substantial construction
behind the source's observation that a map onto a noncardinal ordinal
can be shortened to a cofinal sequence. The construction below uses a
least possible cofinal domain and transfinite recursion; it produces
the same length bound as extracting an increasing subsequence.

<details class="proof" markdown="1">
<summary>Proof of the unrestricted length bound</summary>

Among ordinal domains admitting a cofinal map, take the least one,
$\delta$, and fix such a map $f:\delta\to\alpha$. Every map from
a shorter ordinal into $\alpha$ is bounded: otherwise its domain
would contradict the choice of $\delta$.

Recursively choose $g(\xi)$ to be the least member of $\alpha$
strictly above $f(\xi)$ and all the earlier $g(\eta)$. At stage
$\xi<\delta$, the earlier graph has shorter domain, so its supremum
is below $\alpha$. The current value $f(\xi)$ is also below
$\alpha$. A nonzero limit ordinal contains a point strictly above
these two bounds. Thus the recursion always succeeds inside $\alpha$.

The result is strictly increasing and cofinal, since it lies above the
original cofinal map at every position. Its domain cannot be zero.
It cannot be a successor either: a last value would bound the whole
strictly increasing range, contrary to cofinality. Hence $\delta$ is
an allowed length in the original definition. Leastness gives
$\operatorname{cf}\alpha\leq\delta\leq\beta$.

</details>
-/

/-- **Source:** Jech, Chapter 3, cofinal sequences, pp. 31–32.
**Statement:** A strictly increasing cofinal map into a nonzero ordinal
has nonzero limit domain. **Proof:** The empty domain has no value above
zero; a successor domain would have a last value above all other values.
**Formalization:** This derives, rather than presumes, the source's length
conditions when converting an auxiliary map. -/
theorem strict_cofinalMap_domain_limit {f b a : V} (ha : IsOrdinal a)
    (hne : a ≠ empty) (hb : IsOrdinal b) (hf : IsCofinalMap f b a)
    (hs : ∀ i, i ∈ˢ b → ∀ j, j ∈ˢ b → i ∈ˢ j → value f i ∈ˢ value f j) :
    IsLimitOrdinal b ∧ b ≠ empty := by
  have habove := (cofinalMap_iff_above ha hf.1).mp hf
  have hn : b ≠ empty := by
    obtain ⟨i, hi, _⟩ := habove empty (ha.zero_mem_iff.mpr hne)
    exact ne_empty_of_mem hi
  refine ⟨⟨hb, ?_⟩, hn⟩
  intro c _ he
  have hcb : c ∈ˢ b := he.symm ▸ self_mem_vsucc c
  have hfc := function_value_mem hf.1 hcb
  obtain ⟨i, hi, hci⟩ := habove (value f c) hfc
  rcases mem_vsucc.mp (he ▸ hi) with hic | hic
  · exact (ha.mem hfc).mem_asymm (hs i hi c hcb hic) hci
  · subst i
    exact (ha.mem hfc).not_mem_self hci

private noncomputable def cofinalGrowthRule (a f : V) (s : V) : V :=
  ordinalLeast a (fun y => value f (dom s) ∈ˢ y ∧
    ∀ j, j ∈ˢ dom s → value s j ∈ˢ y)

/-- **Source:** Jech, Chapter 3, increasing-sequence extraction in the
proofs of Lemmas 3.7–3.8, p. 32.
**Statement:** A cofinal map on a least possible ordinal domain admits a
strictly increasing cofinal majorant on that same domain.
**Proof:** Recursively take the least point above the current value and
the entire earlier range. Minimality bounds every earlier history.
**Formalization:** The recursion theorem constructs an internal graph;
least selections are unique and need no set-theoretic Choice. -/
theorem minimal_cofinalMap_increasing {a c f : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) (hc : IsOrdinal c) (hf : IsCofinalMap f c a)
    (hmin : ∀ d, IsOrdinal d → ∀ g, IsCofinalMap g d a → c ⊆ˢ d) :
    ∃ g, IsIncreasingCofinalSequence g c a := by
  let G := cofinalGrowthRule a f
  let s := recursionSequence G hc
  have hs : IsFunction s := recursionSequence_isFunction G hc
  have hd : dom s = c := dom_recursionSequence G hc
  have hvalues : ∀ i, i ∈ˢ c → value s i ∈ˢ a ∧ value f i ∈ˢ value s i ∧
      ∀ j, j ∈ˢ i → value s j ∈ˢ value s i := by
    intro i hi
    apply hc.wellOrder.induction
      (fun i => value s i ∈ˢ a ∧ value f i ∈ˢ value s i ∧
        ∀ j, j ∈ˢ i → value s j ∈ˢ value s i) _ hi
    intro i hi ih
    have hsub : i ⊆ˢ dom s := hd.symm ▸ hc.subset_of_mem hi
    have hrd : dom (restrict s i) = i := dom_restrict_eq_of_subset hsub
    have hr : IsFunctionFrom (restrict s i) i a := by
      refine ⟨restrict_isFunction hs i, hrd, ?_⟩
      intro y hy
      obtain ⟨j, hj⟩ := mem_ran.mp hy
      obtain ⟨hj, hji⟩ := kpair_mem_restrict.mp hj
      rw [← value_eq_of_pair hs hj]
      exact (ih j (hc.transitive i j hi hji) hji).1
    have hnb : ¬ IsCofinalMap (restrict s i) i a := by
      intro h
      exact (hc.mem hi).not_mem_self (hmin i (hc.mem hi) _ h i hi)
    have hu := bounded_of_not_cofinal ha.1 hr hnb
    have hfi := function_value_mem hf.1 hi
    obtain ⟨y, hy, huy, hfiy⟩ := above_two ha hu hfi
    let P := fun y => value f i ∈ˢ y ∧
      ∀ j, j ∈ˢ i → value (restrict s i) j ∈ˢ y
    have hP : P y := by
      refine ⟨hfiy, ?_⟩
      intro j hj
      exact ordinal_le_lt (ha.1.mem (function_value_mem hr hj))
        (ha.1.mem hu) (ha.1.mem hy)
        (value_subset_sequenceSup hr.1 (hrd.symm ▸ hj)) huy
    have hchoice := ordinalLeast_spec ha.1 P ⟨y, hy, hP⟩
    have he : value s i = ordinalLeast a P := by
      have he := recursionSequence_equation G hc hi
      change value s i = cofinalGrowthRule a f (restrict s i) at he
      rw [cofinalGrowthRule, hrd] at he
      exact he
    refine ⟨he.symm ▸ hchoice.1, he.symm ▸ hchoice.2.1.1, ?_⟩
    intro j hj
    have h := hchoice.2.1.2 j hj
    rw [value_restrict hs (hsub j hj) hj, ← he] at h
    exact h
  have hsf : IsFunctionFrom s c a := by
    refine ⟨hs, hd, ?_⟩
    intro y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    rw [← value_eq_of_pair hs hi]
    exact (hvalues i (hd ▸ mem_dom.mpr ⟨y, hi⟩)).1
  have hsc : IsCofinalMap s c a := by
    apply (cofinalMap_iff_above ha.1 hsf).mpr
    intro x hx
    obtain ⟨i, hi, hxi⟩ := (cofinalMap_iff_above ha.1 hf.1).mp hf x hx
    exact ⟨i, hi, (ha.1.mem (hvalues i hi).1).transitive
      (value f i) x (hvalues i hi).2.1 hxi⟩
  have hstrict : ∀ i, i ∈ˢ c → ∀ j, j ∈ˢ c →
      i ∈ˢ j → value s i ∈ˢ value s j :=
    fun i _ j hj hij => (hvalues j hj).2.2 i hij
  have hlim := strict_cofinalMap_domain_limit ha.1 hne hc hsc hstrict
  exact ⟨s, hsc, hlim.1, hlim.2, hstrict⟩

/-- **Source:** Jech, Chapter 3, extraction in Lemmas 3.7–3.8, p. 32.
**Statement:** Every ordinal-domain cofinal map has an increasing cofinal
sequence whose length is no greater than that domain.
**Proof:** Take the least possible cofinal domain and apply the checked
recursive majorant construction there.
**Formalization:** The result is an actual sequence, not an assumption
that arbitrary cofinal enumerations can be sorted without a length cost. -/
theorem cofinalMap_increasing_refinement {a b f : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) (hb : IsOrdinal b) (hf : IsCofinalMap f b a) :
    ∃ c, c ⊆ˢ b ∧ ∃ g, IsIncreasingCofinalSequence g c a := by
  obtain ⟨c, ⟨hc, g, hg⟩, hleast⟩ := ordinal_class_least
    (fun c => IsOrdinal c ∧ ∃ g, IsCofinalMap g c a)
    (fun _ h => h.1) ⟨b, hb, f, hf⟩
  have hmin : ∀ d, IsOrdinal d → ∀ g, IsCofinalMap g d a → c ⊆ˢ d := by
    intro d hd g hg
    rcases hleast d ⟨hd, g, hg⟩ with he | h
    · exact he ▸ Subset.refl _
    · exact hd.subset_of_mem h
  exact ⟨c, hmin b hb f hf, minimal_cofinalMap_increasing ha hne hc hg hmin⟩

/-- **Source:** Jech, Chapter 3, Lemmas 3.7–3.9, p. 32.
**Statement:** Even without monotonicity, an ordinal-domain cofinal map
has length at least the cofinality of its target.
**Proof:** Refine it to an increasing cofinal sequence of no greater length
and apply the source definition's minimality.
**Formalization:** This strengthens the increasing-sequence minimum by a
proved internal construction. -/
theorem cofinality_le_of_cofinalMap {a b f : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) (hb : IsOrdinal b) (hf : IsCofinalMap f b a) :
    cofinality a ⊆ˢ b := by
  obtain ⟨c, hcb, g, hg⟩ := cofinalMap_increasing_refinement ha hne hb hf
  exact Subset.trans (cofinality_minimal ha hne hg) hcb

/-!
## Composing approaches to a limit

**Lemma 3.6.** $\operatorname{cf}(\operatorname{cf}\alpha)
=\operatorname{cf}\alpha$.

An increasing cofinal sequence approaches $\alpha$ through the positions
of its length. If we approach those positions through another cofinal
sequence, composing the two sequences still approaches $\alpha$.
There is therefore no further shortening after taking cofinality once.

<details class="proof" markdown="1">
<summary>Proof</summary>

Let $f:\beta\to\alpha$ and $g:\gamma\to\beta$ be increasing
and cofinal. Given $x<\alpha$, first choose $j<\beta$ with
$x<f(j)$, then choose $i<\gamma$ with $j<g(i)$. Increasingness
gives $x<f(g(i))$. The composite is also strictly increasing.

Apply this with $\beta=\operatorname{cf}\alpha$ and
$\gamma=\operatorname{cf}\beta$. The composite shows
$\beta\leq\gamma$, whereas the general cofinality bound gives
$\gamma\leq\beta$.

</details>
-/

/-- **Source:** Jech, Chapter 3, proofs of Lemmas 3.6–3.7, pp. 31–32.
**Statement:** Composing a nondecreasing cofinal map with a cofinal map
into its ordinal domain preserves cofinality.
**Proof:** Choose an outer value above the requested point, then an inner
value above that position; weak increase retains the comparison.
**Formalization:** The inner map need not itself be monotone. -/
theorem cofinalMap_comp_nondecreasing {a b c f g : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hf : IsCofinalMap f b a) (hg : IsCofinalMap g c b)
    (hm : ∀ i, i ∈ˢ b → ∀ j, j ∈ˢ b → i ∈ˢ j → value f i ⊆ˢ value f j) :
    IsCofinalMap (compose f g) c a := by
  have hfg := compose_isFunctionFrom hf.1 hg.1
  apply (cofinalMap_iff_above ha hfg).mpr
  intro x hx
  obtain ⟨j, hj, hxj⟩ := (cofinalMap_iff_above ha hf.1).mp hf x hx
  obtain ⟨i, hi, hji⟩ := (cofinalMap_iff_above hb hg.1).mp hg j hj
  refine ⟨i, hi, ?_⟩
  rw [value_compose_from hf.1 hg.1 hi]
  exact hm j hj (value g i) (function_value_mem hg.1 hi) hji x hxj

/-- **Source:** Jech, Chapter 3, Lemma 3.6, p. 31.
**Statement:** Composing two increasing cofinal sequences gives an
increasing cofinal sequence of the inner sequence's length.
**Proof:** Cofinality follows by two successive approximations, and strict
increase follows by applying each sequence's comparison property.
**Formalization:** The composite is the existing internal graph operation. -/
theorem increasing_cofinal_comp {a b c f g : V} (ha : IsOrdinal a)
    (hf : IsIncreasingCofinalSequence f b a)
    (hg : IsIncreasingCofinalSequence g c b) :
    IsIncreasingCofinalSequence (compose f g) c a := by
  have hm : ∀ i, i ∈ˢ b → ∀ j, j ∈ˢ b →
      i ∈ˢ j → value f i ⊆ˢ value f j := by
    intro i hi j hj hij
    exact (ha.mem (function_value_mem hf.1.1 hj)).subset_of_mem
      (hf.2.2.2 i hi j hj hij)
  refine ⟨cofinalMap_comp_nondecreasing ha hf.2.1.1 hf.1 hg.1 hm,
    hg.2.1, hg.2.2.1, ?_⟩
  intro i hi j hj hij
  rw [value_compose_from hf.1.1 hg.1.1 hi,
    value_compose_from hf.1.1 hg.1.1 hj]
  exact hf.2.2.2 _ (function_value_mem hg.1.1 hi)
    _ (function_value_mem hg.1.1 hj) (hg.2.2.2 i hi j hj hij)

/-- **Source:** Jech, Chapter 3, Lemma 3.6, p. 31.
**Statement:** Taking cofinality twice gives the same ordinal as taking
it once. **Proof:** Compose the two least-length cofinal sequences and
compare their lengths in both directions.
**Formalization:** The intermediate cofinality is proved a nonzero limit
before its own cofinality specification is used. -/
theorem cofinality_idempotent {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    cofinality (cofinality a) = cofinality a := by
  obtain ⟨hc, hcn⟩ := cofinality_isLimit ha hne
  obtain ⟨f, hf⟩ := (cofinality_spec ha hne).1
  obtain ⟨g, hg⟩ := (cofinality_spec hc hcn).1
  exact Subset.antisymm (cofinality_le hc hcn)
    (cofinality_minimal ha hne (increasing_cofinal_comp ha.1 hf hg))

/-!
## Cofinal subsets and nondecreasing sequences

**Lemma 3.7(i).** A cofinal subset of $\alpha$ has order type at
least $\operatorname{cf}\alpha$. Enumerate the subset in its inherited
ordinal order; the enumeration is an increasing cofinal sequence.

**Lemma 3.7(ii).** Suppose $\gamma>0$ is a limit and
$\langle\beta_\xi:\xi<\gamma\rangle$ is nondecreasing, every
$\beta_\xi<\alpha$, and its supremum is $\alpha$. Then
$\operatorname{cf}\gamma=\operatorname{cf}\alpha$.

<details class="proof" markdown="1">
<summary>Proof of the nondecreasing-sequence equality</summary>

Compose the given sequence with a cofinal sequence of length
$\operatorname{cf}\gamma$. The resulting map is cofinal in
$\alpha$, so the unrestricted length bound proves
$\operatorname{cf}\alpha\leq\operatorname{cf}\gamma$.

For the reverse comparison, let $t$ be increasing and cofinal in
$\alpha$ with length $\operatorname{cf}\alpha$. For each position
$\nu$, choose the least $j<\gamma$ such that
$t(\nu)<\beta_j$. Such a position exists by cofinality. These
positions are cofinal in $\gamma$: given $i<\gamma$, choose
$\nu$ with $\beta_i<t(\nu)$. Any qualifying position for
$t(\nu)$ must exceed $i$, because nondecreasingness rules out all
positions at most $i$. The unrestricted length bound now gives
$\operatorname{cf}\gamma\leq\operatorname{cf}\alpha$.

This last selector is a canonical cofinal map. The preceding refinement
theorem supplies a checked increasing-sequence replacement, so the
argument proves the same length comparison as the source's recursive
increasing selector.

</details>
-/

/-- **Source:** Jech, Chapter 3, Lemma 3.7(i), pp. 31–32.
**Statement:** A cofinal subset has an increasing cofinal enumeration on
its ordinal order type. **Proof:** Invert its order-type isomorphism;
its range is precisely the cofinal subset.
**Formalization:** Nonzero limit length is derived from strictness and
cofinality rather than silently assumed for the subset's order type. -/
theorem cofinalSubset_increasing_enumeration {C a : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) (hC : IsCofinalSubset C a) :
    ∃ f, IsIncreasingCofinalSequence f (orderType Mem C) a := by
  have hW := ha.1.wellOrder.mono hC.1
  have hT := orderType_isOrdinal hW
  have he := (orderTypeMap_isomorphism hW).inverse
  have hm : IsFunctionFrom (Jech.Chapter01.inverse (orderTypeMap Mem C))
      (orderType Mem C) a :=
    ⟨he.1.1.1, he.1.1.2.1, Subset.trans he.1.1.2.2 hC.1⟩
  have hc : IsCofinalMap (Jech.Chapter01.inverse (orderTypeMap Mem C))
      (orderType Mem C) a := by
    refine ⟨hm, ?_⟩
    change sUnion (ran (Jech.Chapter01.inverse (orderTypeMap Mem C))) = a
    rw [he.1.2.2]
    exact hC.2
  have hs := he.orderPreserving.2
  have hlim := strict_cofinalMap_domain_limit ha.1 hne hT hc hs
  exact ⟨_, hc, hlim.1, hlim.2, hs⟩

/-- **Source:** Jech, Chapter 3, Lemma 3.7(i), pp. 31–32.
**Statement:** The order type of a cofinal subset is at least the target's
cofinality. **Proof:** Its increasing enumeration is one of the sequences
over whose lengths cofinality is minimal.
**Formalization:** The order is inherited ordinal membership. -/
theorem cofinality_le_orderType {C a : V} (ha : IsLimitOrdinal a)
    (hne : a ≠ empty) (hC : IsCofinalSubset C a) :
    cofinality a ⊆ˢ orderType Mem C := by
  obtain ⟨f, hf⟩ := cofinalSubset_increasing_enumeration ha hne hC
  exact cofinality_minimal ha hne hf

/-- **Source:** Jech, Chapter 3, Lemma 3.7(ii), p. 32.
**Statement:** A nondecreasing cofinal sequence of values strictly below
a positive limit has domain and target of equal cofinality.
**Proof:** Compose cofinal approximations for one inequality; select the
least position above each value of a target approximation for the other.
**Formalization:** Both domain and target are explicitly nonzero limits,
and the auxiliary maps are converted by the proved unrestricted bound. -/
theorem cofinality_eq_of_nondecreasing {f b a : V}
    (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hb : IsLimitOrdinal b) (hbn : b ≠ empty) (hf : IsCofinalMap f b a)
    (hm : ∀ i, i ∈ˢ b → ∀ j, j ∈ˢ b → i ∈ˢ j → value f i ⊆ˢ value f j) :
    cofinality b = cofinality a := by
  obtain ⟨g, hg⟩ := (cofinality_spec hb hbn).1
  have hforward : cofinality a ⊆ˢ cofinality b :=
    cofinality_le_of_cofinalMap ha han hg.2.1.1
      (cofinalMap_comp_nondecreasing ha.1 hb.1 hf hg.1 hm)
  obtain ⟨t, ht⟩ := (cofinality_spec ha han).1
  let H := fun i => ordinalLeast b (fun j => value t i ∈ˢ value f j)
  have hH (i : V) (hi : i ∈ˢ cofinality a) :
      H i ∈ˢ b ∧ value t i ∈ˢ value f (H i) := by
    obtain ⟨j, hj, hij⟩ := (cofinalMap_iff_above ha.1 hf.1).mp hf
      (value t i) (function_value_mem ht.1.1 hi)
    exact (ordinalLeast_spec hb.1 _ ⟨j, hj, hij⟩).imp_right And.left
  have hs : IsFunctionFrom (graph (cofinality a) H) (cofinality a) b :=
    graph_isFunctionFrom (fun i hi => (hH i hi).1)
  have hc : IsCofinalMap (graph (cofinality a) H) (cofinality a) b := by
    apply (cofinalMap_iff_above hb.1 hs).mpr
    intro j hj
    obtain ⟨i, hi, hji⟩ := (cofinalMap_iff_above ha.1 ht.1.1).mp ht.1
      (value f j) (function_value_mem hf.1 hj)
    refine ⟨i, hi, ?_⟩
    rw [value_graph_on (cofinality a) H hi]
    have hHi := (hH i hi).1
    have hti := (hH i hi).2
    have htord := ha.1.mem (function_value_mem ht.1.1 hi)
    rcases (hb.1.mem hHi).trichotomy (hb.1.mem hj) with h | h | h
    · exact (htord.mem_asymm hji (hm (H i) hHi j hj h _ hti)).elim
    · exact (htord.mem_asymm hji (h ▸ hti)).elim
    · exact h
  exact Subset.antisymm
    (cofinality_le_of_cofinalMap hb hbn ht.2.1.1 hc) hforward

/-!
## Regular and singular cardinals

An infinite cardinal $\kappa$ is **regular** when
$\operatorname{cf}\kappa=\kappa$ and **singular** when
$\operatorname{cf}\kappa<\kappa$. These exhaust the possibilities:
an infinite cardinal is a nonzero limit ordinal, and cofinality never
exceeds its target. A regular cardinal cannot be approached by a
strictly shorter ordinal sequence.

**Lemma 3.8.** The cofinality of every positive limit ordinal is an
infinite regular cardinal.

<details class="proof" markdown="1">
<summary>Proof</summary>

Put $\delta=\operatorname{cf}\alpha$. Suppose $\delta$ were
equinumerous with some $\beta<\delta$. A bijection from $\beta$
onto $\delta$, followed by the cofinal sequence from $\delta$ to
$\alpha$, gives a cofinal map of length $\beta$. The unrestricted
length bound would imply $\delta\leq\beta$, a contradiction.
Thus $\delta$ is a cardinal. It is infinite because it is a nonzero
limit ordinal and hence contains $\omega$. Lemma 3.6 says precisely
that this cardinal is regular.

</details>
-/

/-- **Source:** Jech, Chapter 3, definition of regular cardinal, p. 32.
**Definition:** A regular cardinal is an infinite initial ordinal equal
to its cofinality. **Rationale:** Infinity is expressed by containing omega.
**Formalization:** The definition does not extend the terminology to finite
cardinals or to arbitrary non-well-orderable sizes. -/
def IsRegularCardinal (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ⊆ˢ k ∧ cofinality k = k

/-- **Source:** Jech, Chapter 3, definition of singular cardinal, p. 32.
**Definition:** A singular cardinal is an infinite initial ordinal whose
cofinality is strictly smaller. **Rationale:** A shorter cofinal sequence
witnesses failure of regularity.
**Formalization:** Strict ordinal comparison is internal membership. -/
def IsSingularCardinal (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ⊆ˢ k ∧ cofinality k ∈ˢ k

/-- **Source:** Jech, Chapter 3, Lemma 3.8, p. 32.
**Statement:** The cofinality of a positive limit ordinal is a cardinal.
**Proof:** A bijection with a smaller ordinal would transport the cofinal
sequence to a forbidden shorter cofinal domain.
**Formalization:** The transported map may be unordered; the proved
unrestricted length bound justifies its use. -/
theorem cofinality_isCardinal {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty) :
    IsCardinal (cofinality a) := by
  obtain ⟨hc, _⟩ := cofinality_isLimit ha han
  obtain ⟨f, hf⟩ := (cofinality_spec ha han).1
  refine ⟨hc.1, ?_⟩
  intro b hb he
  obtain ⟨q, hq⟩ := he
  have hi := inverse_isBijectionFrom hq
  have hqi : IsCofinalMap (Jech.Chapter01.inverse q) b (cofinality a) := by
    refine ⟨hi.1, ?_⟩
    change sUnion (ran (Jech.Chapter01.inverse q)) = cofinality a
    rw [hi.2.2]
    exact hc.1.limit_iff_union_eq.mp hc
  have hm : ∀ i, i ∈ˢ cofinality a → ∀ j, j ∈ˢ cofinality a →
      i ∈ˢ j → value f i ⊆ˢ value f j := by
    intro i hi j hj hij
    exact (ha.1.mem (function_value_mem hf.1.1 hj)).subset_of_mem
      (hf.2.2.2 i hi j hj hij)
  have hcomp := cofinalMap_comp_nondecreasing ha.1 hc.1 hf.1 hqi hm
  have hle := cofinality_le_of_cofinalMap ha han (hc.1.mem hb) hcomp
  exact (hc.1.mem hb).not_mem_self (hle b hb)

/-- **Source:** Jech, Chapter 3, Lemma 3.8, p. 32.
**Statement:** The cofinality of every nonzero limit ordinal is an infinite
regular cardinal. **Proof:** Combine cardinality, nonzero limit length,
and idempotence of cofinality.
**Formalization:** All three clauses of regularity are established explicitly. -/
theorem cofinality_regular {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty) :
    IsRegularCardinal (cofinality a) := by
  obtain ⟨hc, hcn⟩ := cofinality_isLimit ha han
  exact ⟨cofinality_isCardinal ha han, omega_subset_nonzero_limit hc hcn,
    cofinality_idempotent ha han⟩

/-- **Source:** Jech, Chapter 3, first cofinality examples, p. 31.
**Statement:** Omega has cofinality omega.
**Proof:** Cofinality is a nonzero limit and hence at least omega, while
the identity sequence gives the reverse comparison.
**Formalization:** This also verifies the smallest regular infinite cardinal. -/
theorem cofinality_omega : cofinality (omega : V) = omega := by
  obtain ⟨hc, hcn⟩ := cofinality_isLimit (limit_omega (V := V)) omega_ne_zero
  exact Subset.antisymm (cofinality_le limit_omega omega_ne_zero)
    (omega_subset_nonzero_limit hc hcn)

/-- **Source:** Jech, Chapter 3, regular and singular alternatives, p. 32.
**Statement:** Every infinite cardinal is either regular or singular.
**Proof:** Its cofinality is included in it; ordinal inclusion is equality
or strict membership. **Formalization:** The infinite-cardinal limit theorem
supplies the hypotheses of cofinality's specification. -/
theorem infinite_cardinal_regular_or_singular {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : IsRegularCardinal k ∨ IsSingularCardinal k := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  have hc := (cofinality_isLimit hl hn).1.1
  rcases (hc.subset_iff hk.1).mp (cofinality_le hl hn) with h | h
  · exact Or.inl ⟨hk, hω, h⟩
  · exact Or.inr ⟨hk, hω, h⟩

/-!
## Small subsets and short maps are bounded

A subset $X\subseteq\kappa$ is **bounded** when
$\sup X<\kappa$ and **unbounded** when $\sup X=\kappa$.

**Lemma 3.9.** For an infinite cardinal $\kappa$:

1. If $X\subseteq\kappa$ and $|X|<\operatorname{cf}\kappa$,
   then $X$ is bounded.
2. If $\lambda<\operatorname{cf}\kappa$ and
   $f:\lambda\to\kappa$, then the range of $f$ is bounded.

The proofs actually work for any positive limit target, so the formal
statements record that useful generality. In particular, every
unbounded subset of a regular cardinal has the full cardinality of
that cardinal.

<details class="proof" markdown="1">
<summary>Proof</summary>

An unbounded subset $X$ has an increasing enumeration of order type
at least $\operatorname{cf}\kappa$. Inclusion into that order type,
followed by the enumeration, injects $\operatorname{cf}\kappa$
into $X$. Together with a supposed strict smaller-cardinality
comparison, Cantor–Bernstein gives a contradiction.

A map on a domain below $\operatorname{cf}\kappa$ cannot be
cofinal, by the unrestricted length bound. Its range supremum is an
ordinal at most $\kappa$, so failure of equality makes it strictly
smaller. For a regular cardinal the cofinality equals the cardinal
itself; the injection just constructed and subset inclusion yield
equinumerosity for every unbounded subset.

</details>
-/

/-- **Source:** Jech, Chapter 3, boundedness definition before Lemma 3.9,
p. 32. **Definition:** A bounded subset has ordinal supremum strictly
below its target. **Rationale:** This distinguishes a strict bound from
merely being a subset. **Formalization:** The subset and supremum conditions
are both included. -/
def IsBoundedSubset (X a : V) : Prop := X ⊆ˢ a ∧ sUnion X ∈ˢ a

/-- **Source:** Jech, Chapter 3, Lemmas 3.7(i) and 3.9(i), p. 32.
**Statement:** The cofinality of a positive limit injects into every
cofinal subset. **Proof:** Inject into the subset's ordinal order type
and then use its increasing enumeration.
**Formalization:** This cardinal comparison does not assume an arbitrary
well-ordering of the subset; it inherits ordinal membership. -/
theorem cofinalSubset_cardinalLE {X a : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) (hX : IsCofinalSubset X a) :
    CardinalLE (cofinality a) X := by
  have hW := ha.1.wellOrder.mono hX.1
  have hi := (orderTypeMap_isomorphism hW).inverse
  exact (cardinalLE_of_subset (cofinality_le_orderType ha han hX)).trans
    (EquinumerousSets.cardinalLE ⟨_, hi.1⟩)

/-- **Source:** Jech, Chapter 3, Lemma 3.9(i), p. 32.
**Statement:** A subset with cardinality below the target's cofinality is
bounded. **Proof:** If cofinal, it would admit an injection from that
cofinality; Cantor–Bernstein contradicts strict cardinal comparison.
**Formalization:** Stated for every nonzero limit, which includes all the
source's infinite cardinals. -/
theorem small_subset_bounded {X a : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) (hX : X ⊆ˢ a) (hsmall : CardinalLT X (cofinality a)) :
    IsBoundedSubset X a := by
  have hs : IsOrdinal (sUnion X) := ordinal_union (fun x hx => ha.1.mem (hX x hx))
  have hsa : sUnion X ⊆ˢ a := union_subset_iff.mpr
    (fun x hx => ha.1.subset_of_mem (hX x hx))
  refine ⟨hX, hs.mem_of_subset_of_ne ha.1 hsa ?_⟩
  intro he
  exact hsmall.2 (cantor_bernstein hsmall.1 (cofinalSubset_cardinalLE ha han ⟨hX, he⟩))

/-- **Source:** Jech, Chapter 3, Lemma 3.9(ii), p. 32.
**Statement:** A function whose ordinal domain is below the target's
cofinality has bounded range. **Proof:** A cofinal range would violate
the proved least-domain comparison.
**Formalization:** No monotonicity or injectivity of the function is required. -/
theorem small_domain_bounded {f b a : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) (hb : b ∈ˢ cofinality a) (hf : IsFunctionFrom f b a) :
    IsBoundedSubset (ran f) a := by
  have hc := (cofinality_isLimit ha han).1.1
  refine ⟨hf.2.2, bounded_of_not_cofinal ha.1 hf ?_⟩
  intro h
  exact (hc.mem hb).not_mem_self (cofinality_le_of_cofinalMap ha han (hc.mem hb) h b hb)

/-- **Source:** Jech, Chapter 3, consequence of Lemma 3.9(i), p. 32.
**Statement:** Every unbounded subset of a regular cardinal is equinumerous
with that cardinal. **Proof:** Cofinality injects into the subset; regularity
identifies it with the cardinal, and inclusion supplies the reverse map.
**Formalization:** The result is a pair of internal injections combined by
the proved Cantor–Bernstein theorem. -/
theorem regular_unbounded_equinumerous {X k : V} (hk : IsRegularCardinal k)
    (hX : IsCofinalSubset X k) : EquinumerousSets X k := by
  have hl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.1).mpr hk.2.1)
  have hn : k ≠ empty := ne_empty_of_mem (hk.2.1 _ empty_mem_omega)
  have hi := cofinalSubset_cardinalLE hl hn hX
  rw [hk.2.2] at hi
  exact cantor_bernstein (cardinalLE_of_subset hX.1) hi

/-!
## Covering a singular cardinal by smaller sets

**Lemma 3.10.** An infinite cardinal $\kappa$ is singular exactly
when it is the union of a family
$\langle S_\xi:\xi<\lambda\rangle$ of subsets of $\kappa$,
where $\lambda<\kappa$ is a cardinal and $|S_\xi|<\kappa$
for every $\xi$. The least possible cardinal $\lambda$ is
$\operatorname{cf}\kappa$.

<details class="proof" markdown="1">
<summary>Proof using inherited order types and the boundedness lemma</summary>

A cofinal sequence of ordinals below $\kappa$ already gives such a
cover indexed by $\operatorname{cf}\kappa$: take its values as
the covering sets. Initiality makes each value smaller in cardinality.

Conversely, consider any such cover on an ordinal domain $\lambda$.
Give each $S_\xi$ its inherited membership order and let
$\beta_\xi$ be its order type. An increasing map into $\kappa$
cannot have domain greater than $\kappa$, so
$\beta_\xi\leq\kappa$. Equality would make $S_\xi$
equinumerous with $\kappa$; hence $\beta_\xi<\kappa$.

If $\lambda<\operatorname{cf}\kappa$, Lemma 3.9(ii) bounds
the supremum of these order types by some $\beta<\kappa$.
For $a<\kappa$, let $\xi$ be the first index with
$a\in S_\xi$, and let $\gamma$ be the position of $a$ in the
canonical increasing enumeration of $S_\xi$. Then

$$a\longmapsto(\xi,\gamma)\quad\hbox{maps }\kappa
\hbox{ injectively into }\lambda\times\beta.$$

Both factors are smaller ordinals than $\kappa$, so their product
cannot accommodate an injection of $\kappa$. To include the finite
boundary cases, replace their common ordinal bound by its cardinal
representative. If this representative is finite, its square is finite;
if it is infinite, Theorem 3.5 identifies its square with itself.
Either case contradicts initiality of $\kappa$.

Thus every cover has length at least $\operatorname{cf}\kappa$,
and the cofinal-sequence cover attains that length. The cardinal is
singular precisely when this minimum is below $\kappa$.

This proof uses the same least-index/order-position injection as the
book. Its order types are those of the individual covering sets;
Lemma 3.9 supplies their common bound under the contrary assumption.
The book instead uses order types of prefix unions and a minimal-cover
argument. These are different checked routes to the same stated
conclusion. Neither requires an arbitrary simultaneous choice of
bijections for the covering sets.

</details>
-/

/-- **Source:** Jech, Chapter 3, inherited order types in Lemma 3.10,
pp. 32–33. **Statement:** A subset of an ordinal has order type no greater
than that ordinal. **Proof:** Its increasing enumeration is an
order-preserving map into the ordinal; apply the ordinal length bound.
**Formalization:** The subset carries the inherited membership order. -/
theorem orderType_subset_ordinal_le {X a : V} (ha : IsOrdinal a)
    (hX : X ⊆ˢ a) : orderType Mem X ⊆ˢ a := by
  have hW := ha.wellOrder.mono hX
  have hi := (orderTypeMap_isomorphism hW).inverse
  apply ordinal_orderPreserving_bound (orderType_isOrdinal hW) ha
  exact ⟨⟨hi.1.1.1, hi.1.1.2.1, Subset.trans hi.1.1.2.2 hX⟩,
    hi.orderPreserving.2⟩

/-- **Source:** Jech, Chapter 3, order-type bounds in Lemma 3.10, p. 33.
**Statement:** A smaller-cardinality subset of a cardinal has inherited
order type strictly below the cardinal. **Proof:** Its order type is at
most the cardinal; equality would supply the forbidden bijection.
**Formalization:** This provides canonical bounds without choosing a
well-order independently for each covering set. -/
theorem small_subset_orderType_mem {X k : V} (hk : IsCardinal k)
    (hX : X ⊆ˢ k) (hsmall : CardinalLT X k) : orderType Mem X ∈ˢ k := by
  have hW := hk.1.wellOrder.mono hX
  apply (orderType_isOrdinal hW).mem_of_subset_of_ne hk.1
    (orderType_subset_ordinal_le hk.1 hX)
  intro he
  apply hsmall.2
  have hi := (orderTypeMap_isomorphism hW).1
  rw [he] at hi
  exact ⟨orderTypeMap Mem X, hi⟩

/-- **Source:** Jech, Chapter 3, product bound in Lemma 3.10, p. 33;
uses Theorem 3.5 and finite arithmetic.
**Statement:** An infinite cardinal does not inject into a product of
two smaller ordinals. **Proof:** Bound both factors by their ordinal
maximum, replace that bound by its smaller cardinal representative,
and use either finite multiplication or the infinite-square theorem.
**Formalization:** The finite case, including the target omega, is proved
separately rather than covered by an inapplicable infinite-square formula. -/
theorem no_injection_into_small_ordinal_product {k b c : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hb : b ∈ˢ k) (hc : c ∈ˢ k) :
    ¬ CardinalLE k (prod b c) := by
  classical
  intro hi
  let d := ordinalMax b c
  have hd : IsOrdinal d := ordinal_max (hk.1.mem hb) (hk.1.mem hc)
  have hdk : d ∈ˢ k := (ordinalMax_mem_iff (hk.1.mem hb) (hk.1.mem hc) hk.1).mpr ⟨hb, hc⟩
  have hp : prod b c ⊆ˢ prod d d := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact kpair_mem_prod.mpr
      ⟨mem_binUnion.mpr (Or.inl hx), mem_binUnion.mpr (Or.inr hy)⟩
  have hdC := HasOrdinalCardinality.of_ordinal hd
  let m := cardinalOf d hdC
  have hmC : IsCardinal m := cardinalOf_cardinal hdC
  have hmd : m ⊆ˢ d := cardinalOf_minimal hdC hd (EquinumerousSets.refl d)
  have hmk : m ∈ˢ k := ordinal_le_lt hmC.1 hd hk.1 hmd hdk
  have him : CardinalLE k (prod m m) :=
    (hi.trans (cardinalLE_of_subset hp)).trans
      (cardinalProduct_congr (cardinalOf_equinumerous hdC)
        (cardinalOf_equinumerous hdC)).cardinalLE
  by_cases hmω : m ∈ˢ (omega : V)
  · have he : EquinumerousSets (prod m m) (ordinalMul m m) :=
      ⟨ordinalProductMap m m, (ordinalProductMap_isomorphism hmC.1 hmC.1).1⟩
    exact hk.not_cardinalLE_smaller (hω _ (ordinalMul_mem_omega hmω hmω))
      (him.trans he.cardinalLE)
  · have hωm : (omega : V) ⊆ˢ m := by
      rcases hmC.1.trichotomy ordinal_omega with h | h | h
      · exact (hmω h).elim
      · exact h.symm ▸ Subset.refl _
      · exact hmC.1.subset_of_mem h
    exact hk.not_cardinalLE_smaller hmk
      (him.trans (infinite_cardinal_square hmC hωm).cardinalLE)

/-- **Source:** Jech, Chapter 3, the covering condition in Lemma 3.10,
pp. 32–33. **Definition:** A small cover is an internal indexed family
of subsets of the target, each of smaller cardinality, whose union is
the target. **Rationale:** Domain length is separate from the family values.
**Formalization:** The family is a graph into the internal power set. -/
def IsSmallCover (F l k : V) : Prop :=
  IsFunctionFrom F l (power k) ∧ sUnion (ran F) = k ∧
    ∀ i, i ∈ˢ l → CardinalLT (value F i) k

/-- **Source:** Jech, Chapter 3, explicit pair mapping in Lemma 3.10 and
Exercise 3.13, pp. 33, 35.
**Statement:** An ordinal covered by an ordinal-indexed family of subsets
injects into the product of the index ordinal with a common bound for
the subsets' inherited order types.
**Proof:** Pair the first membership index with the element's position in
that subset's canonical order-type map; equal pairs identify the element.
**Formalization:** This single internal graph makes every selection canonical
and can be reused even when the covering sets have no uniform enumeration. -/
theorem ordinal_cover_injection {F l k b : V} (hk : IsOrdinal k)
    (hl : IsOrdinal l) (hF : IsFunctionFrom F l (power k))
    (hcover : sUnion (ran F) = k)
    (hbound : ∀ i, i ∈ˢ l → orderType Mem (value F i) ⊆ˢ b) :
    CardinalLE k (prod l b) := by
  have hsub (i : V) (hi : i ∈ˢ l) : value F i ⊆ˢ k :=
    mem_power.mp (function_value_mem hF hi)
  have hW (i : V) (hi : i ∈ˢ l) := hk.wellOrder.mono (hsub i hi)
  let I := fun a => ordinalLeast l (fun i => a ∈ˢ value F i)
  have hI (a : V) (ha : a ∈ˢ k) : I a ∈ˢ l ∧ a ∈ˢ value F (I a) := by
    have hsup : a ∈ˢ sUnion (ran F) := hcover.symm ▸ ha
    obtain ⟨i, hi, hai⟩ := (mem_sequenceSup hF.1).mp hsup
    exact (ordinalLeast_spec hl _ ⟨i, hF.2.1 ▸ hi, hai⟩).imp_right And.left
  let J := fun a => kpair (I a) (value (orderTypeMap Mem (value F (I a))) a)
  refine ⟨graph k J, graph_isInjectionFrom ?_ ?_⟩
  · intro a ha
    have hia := hI a ha
    have hp := function_value_mem (orderTypeMap_isomorphism (hW (I a) hia.1)).1.1 hia.2
    exact kpair_mem_prod.mpr ⟨hia.1, hbound (I a) hia.1 _ hp⟩
  · intro a c ha hc he
    have hia := hI a ha
    have hic := hI c hc
    have hcoords := kpair_inj he
    have hiac : I a = I c := hcoords.1
    have hp := hcoords.2
    rw [hiac] at hp hia
    exact bijection_value_injective (orderTypeMap_isomorphism (hW (I c) hic.1)).1
      hia.2 hic.2 hp

/-- **Source:** Jech, Chapter 3, forward direction of Lemma 3.10, p. 32.
**Statement:** Every infinite cardinal has a small cover indexed by its
cofinality. **Proof:** Use the ordinal values of its increasing cofinal
sequence as covering sets; initiality makes each value smaller in size.
**Formalization:** This construction does not require singularity; singularity
is exactly what makes the resulting index cardinal smaller than the target. -/
theorem cofinality_small_cover {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : ∃ F, IsSmallCover F (cofinality k) k := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  obtain ⟨F, hF⟩ := (cofinality_spec hl hn).1
  refine ⟨F, ⟨hF.1.1.1, hF.1.1.2.1, ?_⟩, hF.1.2, ?_⟩
  · intro y hy
    exact mem_power.mpr (hk.1.subset_of_mem (hF.1.1.2.2 y hy))
  · intro i hi
    have hval := function_value_mem hF.1.1 hi
    exact ⟨cardinalLE_of_subset (hk.1.subset_of_mem hval),
      fun he => hk.2 (value F i) hval he.symm⟩

/-- **Source:** Jech, Chapter 3, reverse direction and minimum in Lemma 3.10,
p. 33. **Statement:** Every ordinal-indexed small cover of an infinite
cardinal has length at least the cardinal's cofinality.
**Proof:** If shorter, bound the covering sets' canonical order types by
Lemma 3.9(ii). First membership indices and canonical positions inject
the cardinal into a product of two smaller ordinals, a contradiction.
**Formalization:** This alternate proof retains the source's explicit
pair injection and avoids simultaneous arbitrary choices of bijections. -/
theorem cofinality_le_small_cover {F l k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hl : IsOrdinal l) (hF : IsSmallCover F l k) :
    cofinality k ⊆ˢ l := by
  classical
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  have hcf := (cofinality_isLimit hlim hn).1.1
  apply Classical.byContradiction
  intro hnot
  have hlcf : l ∈ˢ cofinality k := by
    rcases hl.trichotomy hcf with h | h | h
    · exact h
    · exact (hnot (h ▸ Subset.refl _)).elim
    · exact (hnot (hl.subset_of_mem h)).elim
  have hlk : l ∈ˢ k := cofinality_le hlim hn l hlcf
  have hsub (i : V) (hi : i ∈ˢ l) : value F i ⊆ˢ k :=
    mem_power.mp (function_value_mem hF.1 hi)
  let T := fun i => orderType Mem (value F i)
  have hT (i : V) (hi : i ∈ˢ l) : T i ∈ˢ k :=
    small_subset_orderType_mem hk (hsub i hi) (hF.2.2 i hi)
  have ht : IsFunctionFrom (graph l T) l k := graph_isFunctionFrom hT
  let b := sequenceSup (graph l T)
  have hbk : b ∈ˢ k := (small_domain_bounded hlim hn hlcf ht).2
  have hTb (i : V) (hi : i ∈ˢ l) : T i ⊆ˢ b := by
    have h := value_subset_sequenceSup ht.1 (ht.2.1.symm ▸ hi)
    rwa [value_graph_on l T hi] at h
  have hinj := ordinal_cover_injection hk.1 hl hF.1 hF.2.1 hTb
  exact no_injection_into_small_ordinal_product hk hω hlk hbk hinj

/-- **Source:** Jech, Chapter 3, Lemma 3.10, pp. 32–33.
**Statement:** An infinite cardinal is singular exactly when it is covered
by a smaller cardinal-indexed family of smaller-cardinality subsets.
**Proof:** A cofinal sequence gives a cover; conversely every cover length
is at least cofinality, so a length below the cardinal makes it singular.
**Formalization:** The family and all its members are internal sets, and
no set-theoretic Choice assumption is added. -/
theorem singular_iff_small_cover {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    IsSingularCardinal k ↔ ∃ l, IsCardinal l ∧ l ∈ˢ k ∧ ∃ F, IsSmallCover F l k := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  constructor
  · intro hs
    exact ⟨cofinality k, cofinality_isCardinal hl hn, hs.2.2, cofinality_small_cover hk hω⟩
  · rintro ⟨l, hlC, hlk, F, hF⟩
    exact ⟨hk, hω, ordinal_le_lt (cofinality_isLimit hl hn).1.1 hlC.1 hk.1
      (cofinality_le_small_cover hk hω hlC.1 hF) hlk⟩

/-- **Source:** Jech, Chapter 3, least-cardinal assertion of Lemma 3.10,
pp. 32–33. **Statement:** Cofinality is precisely the least cardinal
length admitting a cover by smaller-cardinality subsets.
**Proof:** It is a cardinal and the cofinal sequence supplies a cover;
the general cover-length bound proves minimality.
**Formalization:** This also records the minimum for regular targets,
where it equals the target rather than lying below it. -/
theorem cofinality_least_small_cover {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    IsCardinal (cofinality k) ∧ (∃ F, IsSmallCover F (cofinality k) k) ∧
      ∀ l, IsCardinal l → (∃ F, IsSmallCover F l k) → cofinality k ⊆ˢ l := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  refine ⟨cofinality_isCardinal hl hn, cofinality_small_cover hk hω, ?_⟩
  intro l hl ⟨F, hF⟩
  exact cofinality_le_small_cover hk hω hl.1 hF

/-!
## A sharper diagonal inequality

**Theorem 3.11.** Every infinite cardinal $\kappa$ satisfies

$$\kappa<\kappa^{\operatorname{cf}\kappa}.$$

The right-hand side counts functions from
$\operatorname{cf}\kappa$ to $\kappa$. It is not necessary to
assume that this function space can itself be well-ordered. The
inequality says that constant functions inject $\kappa$ into the
space, while no bijection between the two sets exists.

<details class="proof" markdown="1">
<summary>Proof by a cofinal diagonal</summary>

Suppose a proposed list has functions $F_\eta$ for $\eta<\kappa$.
Fix an increasing cofinal sequence
$\langle\alpha_\xi:\xi<\operatorname{cf}\kappa\rangle$.
At coordinate $\xi$, consider the values

$$\{F_\eta(\xi):\eta<\alpha_\xi\}.$$

They cannot fill $\kappa$. If they did, their ordinal-domain
enumeration would have a canonical first-preimage section, giving an
injection of $\kappa$ into $\alpha_\xi<\kappa$, contrary to
initiality. Let $d(\xi)$ be the least omitted ordinal. This is a
uniquely determined selection, so no choice of arbitrary fibre
representatives is involved.

For any listed index $\eta$, cofinality gives a coordinate $\xi$
with $\eta<\alpha_\xi$. The chosen value $d(\xi)$ differs
from $F_\eta(\xi)$, so $d$ is absent from the list. Replacement
collects its values into the required internal function.

</details>
-/

/-- **Source:** Jech, Chapter 3, proof of Theorem 3.11, p. 33.
**Statement:** A map from an ordinal below a cardinal omits some member
of that cardinal. **Proof:** Surjectivity would give a least-preimage
injection back into the smaller ordinal, contradicting initiality.
**Formalization:** The omitted witness is obtained without invoking Choice
for an arbitrary family of nonempty sets. -/
theorem small_ordinal_image_omits {f b k : V} (hk : IsCardinal k)
    (hb : b ∈ˢ k) (hf : IsFunctionFrom f b k) :
    ∃ y, y ∈ˢ k ∧ ¬ y ∈ˢ ran f := by
  classical
  apply Classical.byContradiction
  intro hn
  have he : ran f = k := by
    apply Subset.antisymm hf.2.2
    intro y hy
    exact Classical.byContradiction (fun h => hn ⟨y, hy, h⟩)
  exact hk.not_cardinalLE_smaller hb
    (cardinalLE_of_ordinal_surjection (hk.1.mem hb) ⟨hf, he⟩)

/-- **Source:** Jech, Chapter 3, diagonal construction in Theorem 3.11,
p. 33. **Statement:** Every cardinal-length list of functions from the
cardinal's cofinality into that cardinal misses another such function.
**Proof:** At each cofinal coordinate choose the least value omitted by
the shorter initial part of the list, and diagonalize.
**Formalization:** The conclusion supplies an internal function and proves
its disagreement with every listed member. -/
theorem cofinal_diagonal {k F : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k)
    (hF : IsFunctionFrom F k (functionSet (cofinality k) k)) :
    ∃ d, d ∈ˢ functionSet (cofinality k) k ∧
      ∀ a, a ∈ˢ k → d ≠ value F a := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  obtain ⟨s, hs⟩ := (cofinality_spec hl hn).1
  let B := fun i => graph (value s i) (fun a => value (value F a) i)
  have hB (i : V) (hi : i ∈ˢ cofinality k) :
      IsFunctionFrom (B i) (value s i) k := by
    apply graph_isFunctionFrom
    intro a ha
    have hak := hk.1.transitive (value s i) a (function_value_mem hs.1.1 hi) ha
    exact function_value_mem (mem_functionSet.mp (function_value_mem hF hak)) hi
  let D := fun i => ordinalLeast k (fun y => ¬ y ∈ˢ ran (B i))
  have hD (i : V) (hi : i ∈ˢ cofinality k) :
      D i ∈ˢ k ∧ ¬ D i ∈ˢ ran (B i) := by
    have hex := small_ordinal_image_omits hk (function_value_mem hs.1.1 hi) (hB i hi)
    exact (ordinalLeast_spec hk.1 _ hex).imp_right And.left
  have hd : IsFunctionFrom (graph (cofinality k) D) (cofinality k) k :=
    graph_isFunctionFrom (fun i hi => (hD i hi).1)
  refine ⟨graph (cofinality k) D, mem_functionSet.mpr hd, ?_⟩
  intro a ha he
  obtain ⟨i, hi, hai⟩ := (cofinalMap_iff_above hk.1 hs.1.1).mp hs.1 a ha
  have hev := congrArg (fun q => value q i) he
  rw [value_graph_on (cofinality k) D hi] at hev
  apply (hD i hi).2
  rw [hev]
  exact mem_ran.mpr ⟨a, kpair_mem_graph.mpr ⟨hai, rfl⟩⟩

/-- **Source:** Jech, Chapter 3, Theorem 3.11, p. 33.
**Statement:** Every infinite cardinal is strictly smaller than the set
of functions from its cofinality into itself.
**Proof:** Constant functions give an injection; the cofinal diagonal
construction rules out any surjective cardinal-length enumeration.
**Formalization:** The power is an actual function-space carrier, so its
well-orderability is not presumed. -/
theorem cardinal_lt_power_cofinality {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : CardinalLT k (cardinalPowerCarrier k (cofinality k)) := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  obtain ⟨hc, hcn⟩ := cofinality_isLimit hl hn
  have hz : (empty : V) ∈ˢ cofinality k := hc.1.zero_mem_iff.mpr hcn
  have hi : CardinalLE k (cardinalPowerCarrier k (cofinality k)) := by
    refine ⟨graph k (fun a => graph (cofinality k) (fun _ => a)),
      graph_isInjectionFrom ?_ ?_⟩
    · intro a ha
      exact mem_functionSet.mpr (graph_isFunctionFrom (fun _ _ => ha))
    · intro a b _ _ he
      have hv := congrArg (fun q => value q empty) he
      rwa [value_graph_on (cofinality k) (fun _ => a) hz,
        value_graph_on (cofinality k) (fun _ => b) hz] at hv
  refine ⟨hi, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨d, hd, hmiss⟩ := cofinal_diagonal hk hω hF.1
  change d ∈ˢ cardinalPowerCarrier k (cofinality k) at hd
  obtain ⟨a, ha⟩ := mem_ran.mp (hF.2.2.symm ▸ hd)
  exact hmiss a (hF.1.2.1 ▸ mem_dom.mpr ⟨d, ha⟩)
    (value_eq_of_pair hF.1.1 ha).symm

/-- **Source:** Jech, Chapter 3, consequence following Theorem 3.11, p. 33.
**Statement:** Exponentiating an infinite cardinal by any cardinality
at least its cofinality gives a strictly larger size.
**Proof:** Inject the cofinality function space into the larger-exponent
space; a bijection of the latter with the cardinal would contradict the
diagonal inequality by Cantor–Bernstein.
**Formalization:** The exponent comparison is an internal injection, which
also covers nonordinal exponent sets. -/
theorem cardinal_lt_power_of_cofinality_le {k B : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hB : CardinalLE (cofinality k) B) :
    CardinalLT k (cardinalPowerCarrier k B) := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.1).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  have hp := cardinalPower_mono_exponent (A := k) (cofinality_isLimit hl hn).2 hB
  have hsmall := cardinal_lt_power_cofinality hk hω
  refine ⟨hsmall.1.trans hp, ?_⟩
  intro he
  exact hsmall.2 (cantor_bernstein hsmall.1 (hp.trans he.symm.cardinalLE))

end Jech.Chapter03
