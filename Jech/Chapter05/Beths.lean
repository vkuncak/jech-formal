import Jech.Chapter05.ContinuumFunction

/-!
# The beth sequence

## Iterating power-set cardinality

The aleph sequence lists the infinite cardinals by repeatedly taking
the next cardinal. The **beth sequence** follows a different instruction:
start at $\aleph_0$, repeatedly take power-set cardinality, and take
suprema at limit stages. Thus

$$\beth_0=\aleph_0,\qquad
  \beth_{\alpha+1}=2^{\beth_\alpha},\qquad
  \beth_\lambda=\sup_{\alpha<\lambda}\beth_\alpha
  \quad(\lambda>0\text{ a limit}).$$

These are a definition by transfinite recursion, not an assertion
that the two sequences agree. Cantor's theorem makes each successor
step strictly increase. At a limit the supremum is still a cardinal,
by the cardinal-supremum theorem from Chapter 3. Hence beth is a normal
ordinal function whose values are infinite cardinals.

GCH is exactly the assertion that beth and aleph coincide at every
ordinal index. Without GCH, beth may skip cardinals: taking a power
set can move past the immediate successor. The comparison
$\aleph_\alpha\leq\beth_\alpha$ always holds.

<details class="proof" markdown="1">
<summary>Existence and uniqueness of the recursion</summary>

The recursion rule reads its entire earlier graph. An empty earlier
domain gives $\omega$; a successor domain identifies its preceding
index and takes continuum at that earlier value; a nonzero limit
domain gives the union of the earlier range. The proved ordinal
recursion theorem supplies a class assignment and a set graph on
every ordinal. Transfinite induction then verifies the three clauses,
cardinal-valuedness, and uniqueness. No new recursion axiom is used.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def bethRule (hAC : AxiomOfChoice V) (f : V) : V := by
  classical
  exact if dom f = empty then omega else
    if IsLimitOrdinal (dom f) then sUnion (ran f)
    else continuum hAC (value f (sUnion (dom f)))

/-- **Source:** Jech, Chapter 5, beth recursion, p.55.
**Definition:** Beth is the transfinite recursion starting at omega, taking continuum at successors, and taking suprema at nonzero limits.
**Rationale:** It records repeated power-set cardinality rather than repeated cardinal successor.
**Formalization:** Uses the existing ordinal recursion on the canonical internal set universe and keeps AC explicit. -/
noncomputable def beth (hAC : AxiomOfChoice V) (a : V) : V :=
  ordinalRecursion (bethRule hAC) a

/-- **Source:** Jech, Chapter 5, initial beth clause, p.55.
**Statement:** Beth at zero is omega.
**Proof:** The earlier recursion graph has empty domain.
**Formalization:** The initial cardinal is the existing internal omega. -/
theorem beth_zero (hAC : AxiomOfChoice V) : beth hAC empty = (omega : V) := by
  rw [beth, ordinalRecursion_equation _ ordinal_empty]
  unfold bethRule
  rw [dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 5, successor beth clause, p.55.
**Statement:** The next beth is continuum at the preceding beth.
**Proof:** Evaluate the successor branch of the recursion rule.
**Formalization:** The union of the successor domain recovers its predecessor index. -/
theorem beth_succ (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    beth hAC (vsucc a) = continuum hAC (beth hAC a) := by
  rw [beth, ordinalRecursion_equation _ ha.succ]
  unfold bethRule
  rw [dom_graph, ite_eq_right (vsucc_ne_empty a)]
  have hnlim : ¬ IsLimitOrdinal (vsucc a) := fun h => h.2 a ha rfl
  rw [ite_eq_right hnlim, ha.union_succ, value_graph_on _ _ (self_mem_vsucc a)]
  rfl

/-- **Source:** Jech, Chapter 5, limit beth clause, p.55.
**Statement:** At a nonzero limit, beth is the supremum of its earlier values.
**Proof:** Evaluate the limit branch and identify the graph range with its replacement image.
**Formalization:** The nonzero premise separates this clause from the initial value. -/
theorem beth_limit (hAC : AxiomOfChoice V) {a : V} (ha : IsLimitOrdinal a) (hne : a ≠ empty) :
    beth hAC a = sUnion (image (beth hAC) a) := by
  rw [beth, ordinalRecursion_equation _ ha.1]
  unfold bethRule
  rw [dom_graph, ite_eq_right hne, ite_eq_left ha, ran_graph_eq_image]
  rfl

/-- **Source:** Jech, Chapter 5, cardinal-valued beth recursion, p.55.
**Statement:** Each beth at an ordinal index is a cardinal.
**Proof:** Transfinite induction uses cardinal omega, cardinal continuum values, and cardinal suprema.
**Formalization:** The limit carrier is an actual union of a replacement image. -/
theorem beth_cardinal (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    IsCardinal (beth hAC a) := by
  apply transfinite_induction (fun a => IsCardinal (beth hAC a)) _ _ _ a ha
  · rw [beth_zero]
    exact omega_isCardinal
  · intro b hb _
    rw [beth_succ hAC hb]
    exact continuum_isCardinal hAC _
  · intro b hb hne ih
    rw [beth_limit hAC hb hne]
    apply cardinal_sup
    intro k hk
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hk
    exact ih c hc

/-- **Source:** Jech, Chapter 5, ordinal presentation of beths, p.55.
**Statement:** Every beth at an ordinal index is an ordinal.
**Proof:** It is a cardinal ordinal.
**Formalization:** This supplies the ordering needed by the normal-function interface. -/
theorem beth_ordinal (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    IsOrdinal (beth hAC a) := (beth_cardinal hAC ha).ordinal

/-- **Source:** Jech, Chapter 5, uniqueness of the beth recursion, p.55.
**Statement:** The initial, successor, and nonzero-limit clauses determine beth uniquely on ordinal inputs.
**Proof:** Transfinite induction compares the values and the earlier replacement images.
**Formalization:** No assertion is made about the arbitrary off-ordinal extension of a class assignment. -/
theorem beth_unique (hAC : AxiomOfChoice V) (F : V → V) (hzero : F empty = omega)
    (hsucc : ∀ a, IsOrdinal a → F (vsucc a) = continuum hAC (F a))
    (hlimit : ∀ a, IsLimitOrdinal a → a ≠ empty → F a = sUnion (image F a)) :
    ∀ a, IsOrdinal a → F a = beth hAC a := by
  apply transfinite_induction
  · rw [hzero, beth_zero]
  · intro a ha ih
    rw [hsucc a ha, beth_succ hAC ha, ih]
  · intro a ha hne ih
    rw [hlimit a ha hne, beth_limit hAC ha hne]
    exact congrArg sUnion (image_congr ih)

/-!
## Strict increase and comparison with aleph

At a successor index, strict increase is exactly Cantor's theorem.
At a limit index, every earlier stage has a successor still below
the limit. Its strictly larger beth is among the values being united.
This proves strict increase across all indices, including limits.

The comparison with aleph follows the same induction. At a successor,
the next cardinal after an earlier aleph is at most the next cardinal
after the corresponding beth, and that next cardinal is at most the
beth's continuum value. At a limit, inclusion is preserved by taking
the two suprema.

<details class="proof" markdown="1">
<summary>Normality, infinity, and the lower comparison</summary>

Strict increase together with the proved limit clause is precisely
normality. Normality implies $\alpha\leq\beth_\alpha$ and weak
monotonicity. Comparing index zero with any index gives
$\omega\leq\beth_\alpha$. For the aleph comparison, use
monotonicity of cardinal successor at successor stages and the least
cardinal bound $\mu^+\leq2^\mu$; the limit case follows by
unpacking membership in the two unions.

</details>
-/

/-- **Source:** Jech, Chapter 5, strict increase of the beth sequence, p.55.
**Statement:** Strictly ordered ordinal indices have strictly ordered beth values.
**Proof:** Transfinite induction uses Cantor at successors and a later successor below each limit.
**Formalization:** Both strict comparisons are internal ordinal membership. -/
theorem beth_strict (hAC : AxiomOfChoice V) {a b : V} (_ha : IsOrdinal a) (hb : IsOrdinal b)
    (hab : a ∈ˢ b) : beth hAC a ∈ˢ beth hAC b := by
  have main : ∀ b : V, IsOrdinal b → ∀ a, a ∈ˢ b → beth hAC a ∈ˢ beth hAC b := by
    apply transfinite_induction
    · intro a ha0
      exact False.elim (not_mem_empty a ha0)
    · intro b hb ih a hab
      rw [beth_succ hAC hb]
      rcases mem_vsucc.mp hab with hab | rfl
      · exact (continuum_isCardinal hAC (beth hAC b)).ordinal.transitive _ _
          (cardinal_lt_continuum hAC (beth_cardinal hAC hb)) (ih a hab)
      · exact cardinal_lt_continuum hAC (beth_cardinal hAC hb)
    · intro b hb hne _ a hab
      rw [beth_limit hAC hb hne]
      refine mem_sUnion.mpr ⟨beth hAC (vsucc a),
        mem_image.mpr ⟨vsucc a, hb.succ_mem hab, rfl⟩, ?_⟩
      rw [beth_succ hAC (hb.1.mem hab)]
      exact cardinal_lt_continuum hAC (beth_cardinal hAC (hb.1.mem hab))
  exact main b hb a hab

/-- **Source:** Jech, Chapter 5, continuous increasing beth sequence, p.55.
**Statement:** Beth is a normal ordinal function.
**Proof:** Assemble ordinal-valuedness, strict increase, and limit continuity.
**Formalization:** Reuses the Chapter 2 class-function notion with internal set graphs on ordinal domains. -/
theorem beth_normal (hAC : AxiomOfChoice V) : IsNormalOrdinalFunction (beth hAC : V → V) :=
  ⟨fun _ h => beth_ordinal hAC h, fun ha hb hab => beth_strict hAC ha hb hab,
    fun _ h hn => beth_limit hAC h hn⟩

/-- **Source:** Jech, Chapter 5, weak increase of beths, p.55.
**Statement:** Inclusion of ordinal indices gives inclusion of their beth values.
**Proof:** Apply normal-function monotonicity.
**Formalization:** Includes equality of the two indices. -/
theorem beth_mono (hAC : AxiomOfChoice V) {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hab : a ⊆ˢ b) : beth hAC a ⊆ˢ beth hAC b := (beth_normal hAC).monotone ha hb hab

/-- **Source:** Jech, Chapter 5, growth of the beth enumeration, p.55.
**Statement:** Each ordinal index is at most its beth value.
**Proof:** Every normal ordinal function is extensive.
**Formalization:** This is an ordinal comparison, not a claim that the index is itself a cardinal. -/
theorem beth_extensive (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) : a ⊆ˢ beth hAC a :=
  (beth_normal hAC).extensive ha

/-- **Source:** Jech, Chapter 5, beths are infinite cardinals, p.55.
**Statement:** Every beth at an ordinal index contains omega.
**Proof:** Compare with the zero-index value.
**Formalization:** Gives the explicit infinite-cardinal premise required by subsequent arithmetic. -/
theorem omega_subset_beth (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    (omega : V) ⊆ˢ beth hAC a := by
  have h := beth_mono hAC ordinal_empty ha (empty_subset a)
  rwa [beth_zero] at h

/-- **Source:** Jech, Chapter 5, comparison of beth and aleph, p.55.
**Statement:** The aleph at any ordinal index is at most the beth at that index.
**Proof:** Transfinite induction compares cardinal successors and continuum at successors, then takes unions at limits.
**Formalization:** Uses Cantor's proved successor lower bound rather than GCH. -/
theorem aleph_subset_beth (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    aleph a ⊆ˢ beth hAC a := by
  apply transfinite_induction (fun a => aleph a ⊆ˢ beth hAC a) _ _ _ a ha
  · rw [aleph_zero, beth_zero]
    exact Subset.refl _
  · intro b hb ih
    rw [aleph_succ hb, beth_succ hAC hb]
    exact Subset.trans (cardinalSuccessor_mono ih)
      (cardinalSuccessor_le_continuum hAC (beth_cardinal hAC hb))
  · intro b hb hne ih
    rw [aleph_limit hb hne, beth_limit hAC hb hne]
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hk
    exact mem_sUnion.mpr ⟨beth hAC c, mem_image.mpr ⟨c, hc, rfl⟩, ih c hc x hxk⟩

/-- **Source:** Jech, Chapter 5, GCH and the beth sequence, p.55.
**Statement:** Under GCH, every beth equals the aleph with the same index.
**Proof:** Induct through the initial, successor, and limit recursion clauses.
**Formalization:** GCH is applied to each known infinite cardinal aleph. -/
theorem beth_eq_aleph_of_gch (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {a : V} (ha : IsOrdinal a) :
    beth hAC a = aleph a := by
  apply transfinite_induction (fun a => beth hAC a = aleph a) _ _ _ a ha
  · rw [beth_zero, aleph_zero]
  · intro b hb ih
    rw [beth_succ hAC hb, ih, aleph_succ hb]
    exact hGCH _ (aleph_cardinal hb) (omega_subset_aleph hb)
  · intro b hb hne ih
    rw [beth_limit hAC hb hne, aleph_limit hb hne]
    exact congrArg sUnion (image_congr ih)

/-- **Source:** Jech, Chapter 5, equivalence between GCH and equality of beths and alephs, p.55.
**Statement:** GCH holds exactly when beth and aleph agree at all ordinal indices.
**Proof:** One direction is the recursion induction; in the other, compare the two successor clauses.
**Formalization:** Gives both implications of the source's equivalence, using actual recursively constructed beth values. -/
theorem gch_iff_beth_eq_aleph (hAC : AxiomOfChoice V) :
    GeneralizedContinuumHypothesis hAC ↔ ∀ a, IsOrdinal a → beth hAC a = aleph a := by
  constructor
  · intro h a ha
    exact beth_eq_aleph_of_gch hAC h ha
  · intro h
    apply (gch_iff_aleph hAC).mpr
    intro a ha
    rw [← h a ha, ← beth_succ hAC ha, h (vsucc a) ha.succ]

end Jech.Chapter05
