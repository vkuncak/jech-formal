import Jech.Chapter04.OrderedFieldUniqueness
import Jech.Chapter04.ContinuumCardinals
import Jech.Chapter04.BackAndForth
import Jech.Chapter03.FiniteSequenceOrders
import Jech.Chapter04.IntegerPolynomialGraphs
import Jech.Chapter04.RationalOrdinalPrincipalProducts
import Jech.Chapter04.RealOrdinalNaturalGraphs

/-!
# Algebraic and transcendental real numbers

## Finite algebraic descriptions

A real number is **algebraic** when it satisfies a nonzero polynomial
equation with integer coefficients. The word **nonzero** is essential:
the polynomial whose coefficients are all zero vanishes at every real
number. We make this implicit restriction in the book explicit.

An integer polynomial is represented here by an actual finite sequence
of internal integers. The first entry is the constant coefficient, the
next is the coefficient of the variable, and so on. Extra zero entries
at the end are harmless: a real may have several descriptions, and the
counting argument needs no preferred description. We only exclude a
sequence whose every entry is zero.

Horner evaluation traverses the internal coefficient graph in reverse.
The earlier list interface agrees with this evaluation on integer
coefficient graphs and real inputs. The polynomial carrier and each
root set are internal sets.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

private def polynomialListEval {K : Type u} [Lean.Grind.Field K] : List K → K → K
  | [], _ => 0
  | a :: p, x => a + x * polynomialListEval p x

private def polynomialListQuotient {K : Type u} [Lean.Grind.Field K] : List K → K → List K
  | [], _ => []
  | _ :: [], _ => []
  | _ :: b :: p, r => polynomialListEval (b :: p) r :: polynomialListQuotient (b :: p) r

private theorem polynomialList_factor {K : Type u} [Lean.Grind.Field K]
    (p : List K) (r x : K) :
    polynomialListEval p x = polynomialListEval p r +
      (x - r) * polynomialListEval (polynomialListQuotient p r) x := by
  induction p with
  | nil => simp only [polynomialListEval, polynomialListQuotient]; grind
  | cons a p ih =>
    cases p with
    | nil => simp only [polynomialListEval, polynomialListQuotient]; grind
    | cons b p =>
      simp only [polynomialListQuotient, polynomialListEval] at ih ⊢
      grind

private theorem polynomialListQuotient_length {K : Type u} [Lean.Grind.Field K]
    {p : List K} (hp : p ≠ []) (r : K) :
    (polynomialListQuotient p r).length + 1 = p.length := by
  induction p with
  | nil => exact False.elim (hp rfl)
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      have h := ih (by simp) 
      simpa only [polynomialListQuotient, List.length_cons] using congrArg Nat.succ h

private theorem polynomialList_zero_of_quotient_zero {K : Type u} [Lean.Grind.Field K]
    (p : List K) (r : K) (hr : polynomialListEval p r = 0)
    (hq : ∀ a, a ∈ polynomialListQuotient p r → a = 0) :
    ∀ a, a ∈ p → a = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil =>
      intro b hb
      have hb' : b = a := by simpa using hb
      subst b
      simp only [polynomialListEval] at hr
      grind
    | cons b p =>
      have htail : polynomialListEval (b :: p) r = 0 :=
        hq _ (by simp only [polynomialListQuotient]; exact List.mem_cons_self)
      have hqtail : ∀ c, c ∈ polynomialListQuotient (b :: p) r → c = 0 := by
        intro c hc
        exact hq c (by simp only [polynomialListQuotient]; exact List.mem_cons_of_mem _ hc)
      have hall := ih htail hqtail
      intro c hc
      rcases List.mem_cons.mp hc with he | hc
      · subst c
        change a + r * polynomialListEval (b :: p) r = 0 at hr
        rw [htail] at hr
        grind
      · exact hall c hc

private theorem polynomialListQuotient_nonzero {K : Type u} [Lean.Grind.Field K]
    {p : List K} (hp : ∃ a, a ∈ p ∧ a ≠ 0) {r : K}
    (hr : polynomialListEval p r = 0) :
    ∃ a, a ∈ polynomialListQuotient p r ∧ a ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hq : ∀ a, a ∈ polynomialListQuotient p r → a = 0 := by
    intro a ha
    apply Classical.byContradiction
    intro hne
    exact hn ⟨a, ha, hne⟩
  obtain ⟨a, ha, hne⟩ := hp
  exact hne (polynomialList_zero_of_quotient_zero p r hr hq a ha)

private theorem polynomialList_root_bound {K : Type u} [Lean.Grind.Field K]
    {p roots : List K} (hp : ∃ a, a ∈ p ∧ a ≠ 0) (hd : roots.Nodup)
    (hr : ∀ x, x ∈ roots → polynomialListEval p x = 0) :
    roots.length < p.length := by
  have hmain : ∀ n (p : List K), p.length = n →
      (∃ a, a ∈ p ∧ a ≠ 0) → ∀ roots : List K, roots.Nodup →
      (∀ x, x ∈ roots → polynomialListEval p x = 0) → roots.length < p.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hpn hp roots hd hr
      have hpne : p ≠ [] := by
        intro he
        obtain ⟨a, ha, _⟩ := hp
        simp only [he, List.not_mem_nil] at ha
      cases roots with
      | nil =>
        obtain ⟨a, ha, _⟩ := hp
        exact List.length_pos_of_mem ha
      | cons r roots =>
        obtain ⟨hrnot, hdroots⟩ := List.nodup_cons.mp hd
        have hpr := hr r List.mem_cons_self
        have hqn := polynomialListQuotient_length hpne r
        have hqlt : (polynomialListQuotient p r).length < n := by omega
        have hqroots : ∀ x, x ∈ roots →
            polynomialListEval (polynomialListQuotient p r) x = 0 := by
          intro x hx
          have hpx := hr x (List.mem_cons_of_mem _ hx)
          have hf := polynomialList_factor p r x
          have hz : (x - r) * polynomialListEval (polynomialListQuotient p r) x = 0 := by
            rw [hpx, hpr] at hf
            grind
          rcases Lean.Grind.Field.of_mul_eq_zero hz with he | he
          · have hxr : x = r := by grind
            exact False.elim (hrnot (hxr ▸ hx))
          · exact he
        have hbound := ih _ hqlt _ rfl
          (polynomialListQuotient_nonzero hp hpr) roots hdroots hqroots
        simp only [List.length_cons]
        omega
  exact hmain p.length p rfl hp roots hd hr

/-- **Source:** Jech, Chapter 4, finite coefficient sequences in Exercise 4.3, p.44.
**Definition:** The graph of a finite list has its exact natural length as
domain and the listed set at each position.
**Rationale:** This supplies the inverse of the previously verified list decoder.
**Formalization:** The output is an internal function graph; the default is outside its domain. -/
noncomputable def finiteSequenceOfList (l : List V) : V :=
  graph (vnat l.length) (fun n => (l[naturalValue n]?).getD empty)

/-- **Source:** Jech, Chapter 4, finite coefficient representation, p.44.
**Statement:** The graph built from a list is an internal finite sequence.
**Proof:** Its domain is the numeral for the list length and every graph is functional.
**Formalization:** Uses the existing definition of a set-coded finite sequence. -/
theorem finiteSequenceOfList_isSequence (l : List V) :
    IsFiniteSequence (finiteSequenceOfList l) :=
  ⟨vnat l.length, vnat_mem_omega l.length, ordinal_natural (vnat_mem_omega l.length),
    graph_isFunction _ _, dom_graph _ _⟩

/-- **Source:** Jech, Chapter 4, faithful finite coefficient bridge, p.44.
**Statement:** Decoding the graph built from a list returns exactly that list.
**Proof:** The graph value at each bounded natural position is the corresponding entry.
**Formalization:** This is one direction of the exact graph/list correspondence. -/
theorem finiteSequenceList_ofList (l : List V) :
    finiteSequenceList (finiteSequenceOfList l) = l := by
  have hd : dom (finiteSequenceOfList l) = vnat l.length := dom_graph _ _
  rw [finiteSequenceList_of_domain hd]
  have hv : (fun i : Fin l.length => value (finiteSequenceOfList l) (vnat i.val)) =
      (fun i : Fin l.length => l[i.val]) := by
    funext i
    rw [finiteSequenceOfList, value_graph_on _ _ (finiteOrdinal_mem_iff.mpr i.isLt),
      naturalValue_vnat]
    exact (List.getElem_eq_getD empty).symm
  rw [hv, List.ofFn_getElem]

/-- **Source:** Jech, Chapter 4, faithful finite coefficient bridge, p.44.
**Statement:** Rebuilding the decoded list of an internal finite sequence
returns its original graph.
**Proof:** The two finite sequences have the same decoded list.
**Formalization:** Establishes the reverse direction of the correspondence. -/
theorem finiteSequenceOfList_list {f : V} (hf : IsFiniteSequence f) :
    finiteSequenceOfList (finiteSequenceList f) = f :=
  finiteSequenceList_injective (finiteSequenceOfList_isSequence _) hf
    (finiteSequenceList_ofList _)

/-- **Source:** Jech, Chapter 4, internal coefficient carrier, p.44.
**Statement:** A list graph is a sequence in a set exactly when every listed
entry belongs to that set.
**Proof:** Apply the verified list membership characterization and round trip.
**Formalization:** The codomain condition is checked on the exact internal graph. -/
theorem finiteSequenceOfList_mem_iff {l : List V} {X : V} :
    finiteSequenceOfList l ∈ˢ finiteSequences X ↔ ∀ x, x ∈ l → x ∈ˢ X := by
  rw [finiteSequence_mem_iff_list (finiteSequenceOfList_isSequence l),
    finiteSequenceList_ofList]

/-- **Source:** Jech, Chapter 4, algebraic numbers and Exercise 4.3, p.44.
**Definition:** An integer polynomial is a finite internal integer sequence
with at least one nonzero coefficient.
**Rationale:** Zero polynomials must be excluded from the definition of algebraicity.
**Formalization:** This is a Separation subset of the actual finite-sequence carrier. -/
noncomputable def integerPolynomialSet : V :=
  sep (finiteSequences integerSet) (fun p => ∃ c, c ∈ˢ ran p ∧ c ≠ sumLeft empty)

/-- **Source:** Jech, Chapter 4, polynomial carrier in Exercise 4.3, p.44.
**Statement:** Membership records the exact integer-sequence and nonzero-coefficient conditions.
**Proof:** Unfold Separation.
**Formalization:** The nonzero test concerns a member of the internal range. -/
theorem mem_integerPolynomialSet {p : V} :
    p ∈ˢ integerPolynomialSet ↔ p ∈ˢ finiteSequences integerSet ∧
      ∃ c, c ∈ˢ ran p ∧ c ≠ integerZero := mem_sep

/-- **Source:** Jech, Chapter 4, polynomial carrier in Exercise 4.3, p.44.
**Statement:** A polynomial is an integer sequence with a coefficient
different from the first-tag empty ordinal.
**Proof:** Unfold the defining Separation.
**Formalization:** The zero code is expressed with the internal empty ordinal. -/
theorem mem_integerPolynomialSet_ordinal {p : V} :
    p ∈ˢ integerPolynomialSet ↔ p ∈ˢ finiteSequences integerSet ∧
      ∃ a, a ∈ˢ ran p ∧ a ≠ sumLeft empty := mem_sep

private noncomputable def integerHorner : List V → V → V
  | [], _ => realZero
  | c :: p, x => realAdd (realOfRat (integerValue c : Rat)) (realMul x (integerHorner p x))

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p.44.
**Definition:** Evaluate the decoded coefficient list using cut arithmetic.
**Rationale:** This keeps the original interface for concrete list examples.
**Formalization:** The graph evaluation is proved to agree with this interface on its domain. -/
noncomputable def integerPolynomialEval (p x : V) : V :=
  integerHorner (finiteSequenceList p) x

private theorem integerHorner_mem (l : List V) {x : V} (hx : x ∈ˢ realSet) :
    integerHorner l x ∈ˢ realSet := by
  induction l with
  | nil => exact realOfRat_mem 0
  | cons c l ih =>
    exact realAdd_mem_realSet (realOfRat_mem _) (realMul_mem_realSet hx ih)

/-- **Source:** Jech, Chapter 4, polynomial evaluation, p.44.
**Statement:** Evaluating an integer coefficient graph at a real argument gives a real.
**Proof:** Finite Horner recursion uses closure under multiplication and addition.
**Formalization:** No separate polynomial or real universe is assumed. -/
theorem integerPolynomialEval_mem {p x : V} (hx : x ∈ˢ realSet) :
    integerPolynomialEval p x ∈ˢ realSet := integerHorner_mem _ hx

private theorem finiteSequenceOfList_value (l : List V) {i : Nat} (hi : i < l.length) :
    value (finiteSequenceOfList l) (vnat i) = l[i] := by
  rw [finiteSequenceOfList, value_graph_on _ _ (finiteOrdinal_mem_iff.mpr hi), naturalValue_vnat]
  exact (List.getElem_eq_getD empty).symm

private theorem integerPolynomialGraphEval_list (l : List V) {x : V} (hx : x ∈ˢ realSet)
    (hl : ∀ a, a ∈ l → a ∈ˢ integerSet) :
    integerPolynomialGraphEval (finiteSequenceOfList l) x = integerHorner l x := by
  induction l with
  | nil =>
    exact integerPolynomialGraphEval_zero_length (finiteSequenceOfList_mem_iff.mpr hl) hx (dom_graph _ _)
  | cons a l ih =>
    let p := finiteSequenceOfList (a :: l)
    let q := finiteSequenceOfList l
    have hq : q ∈ˢ finiteSequences integerSet := finiteSequenceOfList_mem_iff.mpr
      (fun c hc => hl c (List.mem_cons_of_mem a hc))
    have hp : p ∈ˢ finiteSequences integerSet := finiteSequenceOfList_mem_iff.mpr hl
    have hpn : dom p = vnat (l.length + 1) := dom_graph _ _
    have hqn : dom q = vnat l.length := dom_graph _ _
    have hd : dom p = vsucc (dom q) := hpn.trans (congrArg vsucc hqn.symm)
    have htail : ∀ i, i ∈ˢ dom q → value p (vsucc i) = value q i := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_finiteOrdinal_iff.mp (hqn ▸ hi)
      exact (finiteSequenceOfList_value (a :: l) (i := j + 1) (by simpa using hj)).trans
        (finiteSequenceOfList_value l hj).symm
    have hhead : value p empty = a := finiteSequenceOfList_value (a :: l) (i := 0) (Nat.zero_lt_succ _)
    have ha : a ∈ˢ integerSet := hl a List.mem_cons_self
    change integerPolynomialGraphEval p x = realAdd (realOfRat (integerValue a : Rat))
      (realMul x (integerHorner l x))
    rw [integerPolynomialGraphEval_cons hp hq hx hd htail, hhead, integerRealGraph_value ha,
      ih (fun c hc => hl c (List.mem_cons_of_mem a hc))]
    rfl

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p.44.
**Statement:** Internal Horner evaluation agrees with the earlier coefficient-list evaluation.
**Proof:** On a list graph, compare the initial value and the Horner step.
Every integer coefficient graph is exactly the graph of its decoded list.
**Formalization:** The list arises only in comparing the two interfaces. -/
theorem integerPolynomialGraphEval_eq {p x : V} (hp : p ∈ˢ finiteSequences integerSet)
    (hx : x ∈ˢ realSet) : integerPolynomialGraphEval p x = integerPolynomialEval p x := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hp
  have hs : IsFiniteSequence p := ⟨n, hn, ordinal_natural hn, hf.1, hf.2.1⟩
  have h := integerPolynomialGraphEval_list (finiteSequenceList p) hx (fun _ ha => finiteSequenceList_mem hp ha)
  rw [finiteSequenceOfList_list hs] at h
  exact h

private theorem polynomialListEval_value (l : List V) (x : RealFieldPoint V) :
    (polynomialListEval (l.map (fun c => (integerValue c : RealFieldPoint V))) x).val =
      integerHorner l x.val := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change realAdd (integerValue c : RealFieldPoint V).val
      (realMul x.val (polynomialListEval (l.map _) x).val) =
      realAdd (realOfRat (integerValue c : Rat)) (realMul x.val (integerHorner l x.val))
    rw [realFieldPoint_int, ih]

/-- **Source:** Jech, Chapter 4, internal polynomial evaluation graph, p.44.
**Definition:** The evaluation graph takes a pair consisting of a nonzero
integer polynomial and a real argument to the polynomial's value.
**Rationale:** Evaluation is itself represented by a set function.
**Formalization:** Replacement supplies the graph on the internal product carrier. -/
noncomputable def integerPolynomialEvaluation : V :=
  graph (prod integerPolynomialSet realOrdinalSet)
    (fun p => integerPolynomialGraphEval (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 4, polynomial evaluation as an internal operation, p.44.
**Statement:** Evaluation is a function from the polynomial-real product to the reals.
**Proof:** Every pair has a real second coordinate and Horner evaluation is closed.
**Formalization:** Provides the exact domain and a verified internal codomain. -/
theorem integerPolynomialEvaluation_isFunction_ordinal :
    IsFunctionFrom (integerPolynomialEvaluation : V)
      (prod integerPolynomialSet realOrdinalSet) realOrdinalSet := by
  apply graph_isFunctionFrom
  intro p hp
  obtain ⟨f, hf, x, hx, rfl⟩ := mem_prod.mp hp
  simp only [pairFirst_kpair, pairSecond_kpair]
  exact integerPolynomialGraphEval_mem_ordinal (mem_integerPolynomialSet_ordinal.mp hf).1 hx

/-- **Source:** Jech, Chapter 4, polynomial evaluation as an internal operation, p.44.
**Statement:** The evaluation graph is a function into the original real carrier.
**Proof:** The two cut carriers are equal.
**Formalization:** This compatibility statement identifies its exact domain and codomain. -/
theorem integerPolynomialEvaluation_isFunction :
    IsFunctionFrom (integerPolynomialEvaluation : V)
      (prod integerPolynomialSet realSet) realSet :=
  (realOrdinalSet_eq_realSet (V := V)) ▸ integerPolynomialEvaluation_isFunction_ordinal

/-- **Source:** Jech, Chapter 4, concrete integer coefficient descriptions, p.44.
**Definition:** Encode a finite list of integer coefficients as its internal graph.
**Rationale:** A concrete polynomial expression can be passed through this verified bridge.
**Formalization:** Each coefficient is the previously constructed internal integer code. -/
noncomputable def integerPolynomialCode (coefficients : List Int) : V :=
  finiteSequenceOfList (coefficients.map integerCode)

/-- **Source:** Jech, Chapter 4, faithful polynomial representation, p.44.
**Statement:** A coded integer list belongs to the polynomial carrier exactly
when at least one of its coefficients is nonzero.
**Proof:** The list/graph bridge identifies range membership, and integer coding is injective.
**Formalization:** Both the carrier and the exclusion of the zero polynomial are verified. -/
theorem integerPolynomialCode_mem_iff {coefficients : List Int} :
    (integerPolynomialCode coefficients : V) ∈ˢ integerPolynomialSet ↔
      ∃ a, a ∈ coefficients ∧ a ≠ 0 := by
  have hs : (integerPolynomialCode coefficients : V) ∈ˢ finiteSequences integerSet := by
    apply finiteSequenceOfList_mem_iff.mpr
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact integerCode_mem a
  have hseq := finiteSequenceOfList_isSequence (coefficients.map (integerCode (V := V)))
  constructor
  · intro hp
    obtain ⟨c, hc, hne⟩ := (mem_integerPolynomialSet.mp hp).2
    have hcl := (mem_finiteSequenceList_iff hseq).mpr hc
    rw [finiteSequenceList_ofList] at hcl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcl
    refine ⟨a, ha, ?_⟩
    intro he
    exact hne (congrArg integerCode he)
  · rintro ⟨a, ha, hne⟩
    apply mem_integerPolynomialSet.mpr
    refine ⟨hs, integerCode a, ?_, ?_⟩
    · apply (mem_finiteSequenceList_iff hseq).mp
      rw [finiteSequenceList_ofList]
      exact List.mem_map_of_mem ha
    · intro he
      exact hne (integerCode_injective he)

/-- **Source:** Jech, Chapter 4, exact polynomial evaluation, p.44.
**Statement:** The empty coefficient list evaluates to zero.
**Proof:** This is the base case of Horner recursion.
**Formalization:** The empty code is useful for recursion but is not a nonzero polynomial. -/
theorem integerPolynomialEval_nil (x : V) :
    integerPolynomialEval (integerPolynomialCode []) x = realZero := by
  rw [integerPolynomialEval, integerPolynomialCode, finiteSequenceList_ofList]
  rfl

/-- **Source:** Jech, Chapter 4, exact polynomial evaluation, p.44.
**Statement:** A coefficient followed by a list evaluates as that coefficient
plus the argument times the evaluation of the remaining list.
**Proof:** Decode the list graph and unfold one Horner step.
**Formalization:** This equation fixes the degree convention without an external polynomial assumption. -/
theorem integerPolynomialEval_cons (a : Int) (coefficients : List Int) (x : V) :
    integerPolynomialEval (integerPolynomialCode (a :: coefficients)) x =
      realAdd (realOfRat (a : Rat))
        (realMul x (integerPolynomialEval (integerPolynomialCode coefficients) x)) := by
  simp only [integerPolynomialEval, integerPolynomialCode, finiteSequenceList_ofList,
    List.map_cons, integerHorner, integerValue_code]

/-!
## Why one nonzero polynomial has only finitely many roots

The algebraic fact behind the counting argument is quantitative. A
nonzero polynomial has at most as many roots as its degree. A
coefficient graph can have extra zero coefficients at the end.
Dropping those zeroes gives the degree while preserving every value.

<details class="proof" markdown="1">
<summary>Proof by division by a linear factor</summary>

First map the integer coefficients injectively into the real field.
At a root $r$, divide the normalized coefficient graph by $X-r$.
The remainder is zero, and the quotient is nonzero because the original
polynomial is nonzero. Every other root is a root of the quotient, since
a field has no zero divisors. Induction on the coefficient domain bounds
the number of roots by the degree. The quotient, its domain, and the
bounded root set are all internal sets.

</details>
-/

/-- **Source:** Jech, Chapter 4, finite-root argument for Exercise 4.3, p.44.
**Definition:** The roots of a coefficient graph are the real arguments at which its value is zero.
**Rationale:** Separation makes the roots an actual set before their size is proved.
**Formalization:** Both evaluation and zero are the established real-cut operations. -/
noncomputable def integerPolynomialRoots (p : V) : V :=
  sep realOrdinalSet (fun x => integerPolynomialGraphEval p x = realOrdinalZero)

/-- **Source:** Jech, Chapter 4, polynomial roots, p.44.
**Statement:** Root membership is real membership together with vanishing evaluation.
**Proof:** Unfold Separation.
**Formalization:** This applies to every coefficient graph; finiteness will require nonzero membership. -/
theorem mem_integerPolynomialRoots_ordinal {p x : V} :
    x ∈ˢ integerPolynomialRoots p ↔ x ∈ˢ realOrdinalSet ∧
      integerPolynomialGraphEval p x = realOrdinalZero := mem_sep

/-- **Source:** Jech, Chapter 4, polynomial roots, p.44.
**Statement:** Root membership is membership in the original real carrier
together with vanishing at the original real zero.
**Proof:** Use equality of the cut carriers and of their zero cuts.
**Formalization:** This is a compatibility statement for the original real notation. -/
theorem mem_integerPolynomialRoots {p x : V} :
    x ∈ˢ integerPolynomialRoots p ↔ x ∈ˢ realSet ∧ integerPolynomialGraphEval p x = realZero := by
  rw [mem_integerPolynomialRoots_ordinal, realOrdinalSet_eq_realSet, realOrdinalZero_eq]

/-- **Source:** Jech, Chapter 4, polynomial roots, p.44.
**Statement:** For an integer coefficient graph, root membership is equivalent
to being a real at which the earlier coefficient-list evaluation vanishes.
**Proof:** The graph and list evaluations agree at real arguments.
**Formalization:** This compatibility statement is confined to the coefficient carrier. -/
theorem mem_integerPolynomialRoots_legacy {p x : V} (hp : p ∈ˢ finiteSequences integerSet) :
    x ∈ˢ integerPolynomialRoots p ↔ x ∈ˢ realSet ∧ integerPolynomialEval p x = realZero := by
  rw [mem_integerPolynomialRoots]
  exact ⟨fun ⟨hx, he⟩ => ⟨hx, (integerPolynomialGraphEval_eq hp hx).symm.trans he⟩,
    fun ⟨hx, he⟩ => ⟨hx, (integerPolynomialGraphEval_eq hp hx).trans he⟩⟩

private theorem integerPolynomial_coefficients_nonzero {p : V}
    (hp : p ∈ˢ integerPolynomialSet) :
    ∃ a, a ∈ (finiteSequenceList p).map (fun c => (integerValue c : RealFieldPoint V)) ∧
      a ≠ 0 := by
  obtain ⟨hseq, c, hc, hne⟩ := mem_integerPolynomialSet.mp hp
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hseq
  have hfinite : IsFiniteSequence p := ⟨n, hn, ordinal_natural hn, hfn.1, hfn.2.1⟩
  have hcl := (mem_finiteSequenceList_iff hfinite).mpr hc
  have hci := finiteSequenceList_mem hseq hcl
  refine ⟨(integerValue c : RealFieldPoint V), List.mem_map_of_mem hcl, ?_⟩
  intro he
  have hv := congrArg OrderedFieldPoint.val he
  rw [realFieldPoint_int] at hv
  change realOfRat (integerValue c : Rat) = (realOfRat 0 : V) at hv
  have hz : integerValue c = 0 := Rat.intCast_inj.mp (realOfRat_injective hv)
  apply hne
  rw [← integerCode_value hci, hz]
  rfl

private noncomputable def realPointOrZero (x : V) : RealFieldPoint V := by
  classical
  exact if h : x ∈ˢ realSet then ⟨x, h⟩ else 0

private theorem realPointOrZero_value {x : V} (hx : x ∈ˢ realSet) :
    (realPointOrZero x).val = x := by
  classical
  rw [realPointOrZero, dite_eq_left hx]

/-- **Source:** Jech, Chapter 4, finite-root prerequisite to Exercise 4.3, p.44.
**Statement:** A list of distinct roots of a nonzero integer polynomial is
shorter than its coefficient list.
**Proof:** Transfer the exact Horner evaluation to the verified field view,
apply the synthetic-division induction, and project the resulting finite bound.
**Formalization:** Every listed root and every coefficient is tied to the original internal carriers. -/
theorem integerPolynomial_distinctRoots_bound {p : V} {roots : List V}
    (hp : p ∈ˢ integerPolynomialSet) (hd : roots.Nodup)
    (hr : ∀ x, x ∈ roots → x ∈ˢ integerPolynomialRoots p) :
    roots.length < (finiteSequenceList p).length := by
  have hdmap : (roots.map realPointOrZero).Nodup := by
    apply List.pairwise_map.mpr
    apply hd.imp_of_mem
    intro x y hx hy hne he
    apply hne
    have hv := congrArg OrderedFieldPoint.val he
    rw [realPointOrZero_value (mem_integerPolynomialRoots.mp (hr x hx)).1,
      realPointOrZero_value (mem_integerPolynomialRoots.mp (hr y hy)).1] at hv
    exact hv
  have hroots : ∀ x, x ∈ roots.map realPointOrZero →
      polynomialListEval ((finiteSequenceList p).map
        (fun c => (integerValue c : RealFieldPoint V))) x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hyR, hyzero⟩ := mem_integerPolynomialRoots.mp (hr y hy)
    apply OrderedFieldPoint.ext real_orderedField
    rw [polynomialListEval_value, realPointOrZero_value hyR]
    change integerPolynomialEval p y = realZero
    exact (integerPolynomialGraphEval_eq (mem_integerPolynomialSet.mp hp).1 hyR).symm.trans hyzero
  have hb := polynomialList_root_bound
    (integerPolynomial_coefficients_nonzero hp) hdmap hroots
  simpa only [List.length_map] using hb

/-- **Source:** Jech, Chapter 4, finite-root prerequisite to Exercise 4.3, p.44.
**Statement:** The root set of every nonzero integer polynomial is finite.
**Proof:** Map the integer coefficients injectively into the real field.
Remove trailing zeroes and apply the finite-root theorem for graph polynomials.
**Formalization:** Both the coefficient conversion and the bound concern internal sets. -/
theorem integerPolynomialRoots_finite {p : V} (hp : p ∈ˢ integerPolynomialSet) :
    FiniteSet (integerPolynomialRoots p) :=
  integerPolynomialGraphRoots_finite_ordinal (mem_integerPolynomialSet_ordinal.mp hp).1
    (mem_integerPolynomialSet_ordinal.mp hp).2

/-!
## Exercise 4.3 — counting the algebraic real numbers

**Statement.** Prove that the set of all algebraic real numbers is
countable. Here an algebraic real is a root of a **nonzero** polynomial
with integer coefficients, and “countable” means equinumerous with
the natural numbers.

### Counting descriptions and ranking their roots

There are at most countably many integer coefficient sequences, since
the integers are countable and finite sequences from a countable set
are countable. For each nonzero polynomial we have just proved that
its set of real roots is finite.

It is tempting at this point simply to choose an enumeration for each
root set. There is a more definite construction. The ordinary real
order already orders each finite root set. List the roots increasingly
and label each root by the number of smaller roots of the same
polynomial. This label is an internal natural ordinal and distinguishes
the roots of that polynomial. The canonical order-type map from
Chapter 2 implements these labels uniformly.

The pair consisting of a polynomial and one of its roots therefore
has a unique code consisting of the same polynomial and a natural
root rank. All such pairs form an at most countable set. Projecting a
pair onto its root covers every algebraic real, so algebraic reals are
at most countable as well.

<details class="proof" markdown="1">
<summary>Solution</summary>

The finite-root theorem and the canonical increasing ranks give an
injection from polynomial-root incidences into the product of the
integer-polynomial carrier and $\omega$. Both factors are at most
countable, so their product is at most countable. Projection onto the
root coordinate covers the algebraic reals and preserves this upper
bound on size.

To see that the algebraic carrier is infinite, every rational $a/b$
with $b\ne0$ is a root of the nonzero integer polynomial $bX-a$.
Thus it contains the countable rational image in the real line.
Combining the two injections with Cantor–Bernstein gives a bijection
with $\omega$. All root ranks were specified by the real order, so
the argument needs no simultaneous choice of finite enumerations.

</details>
-/

/-- **Source:** Jech, Chapter 4, canonical counting argument for Exercise 4.3, p.44.
**Statement:** The real order well-orders the finite root set of a nonzero integer polynomial.
**Proof:** Every nonempty subset of that finite linearly ordered set has a least member.
**Formalization:** The order is inherited from the already constructed real order. -/
theorem integerPolynomialRoots_wellOrder {p : V} (hp : p ∈ˢ integerPolynomialSet) :
    IsWellOrderOn RealLT (integerPolynomialRoots p) where
  toLinearOrderOn := realOrdinalSet_complete.toIsLinearOrderOn.mono
    (fun _ hx => (mem_integerPolynomialRoots_ordinal.mp hx).1)
  least _B hB hne := finite_subset_least realOrdinalSet_complete.toIsLinearOrderOn
    (finiteSet_subset (integerPolynomialRoots_finite hp) hB)
    (fun x hx => (mem_integerPolynomialRoots_ordinal.mp (hB x hx)).1) hne

/-- **Source:** Jech, Chapter 4, uniform finite root labels for Exercise 4.3, p.44.
**Definition:** A root's rank is its value under the canonical order-type map of its polynomial's roots.
**Rationale:** The rank counts the strictly smaller roots and requires no separate enumeration choice.
**Formalization:** The labeling map is the actual internal graph constructed in Chapter 2. -/
noncomputable def integerPolynomialRootRank (p x : V) : V :=
  value (orderTypeMap RealLT (integerPolynomialRoots p)) x

/-- **Source:** Jech, Chapter 4, root-rank counting argument, p.44.
**Statement:** Every root rank of a nonzero integer polynomial belongs to omega.
**Proof:** Its root order has finite order type, hence that type is a natural ordinal;
the rank belongs to that type and therefore to omega.
**Formalization:** This is an internal natural label, not an external counting assumption. -/
theorem integerPolynomialRootRank_mem_omega {p x : V}
    (hp : p ∈ˢ integerPolynomialSet) (hx : x ∈ˢ integerPolynomialRoots p) :
    integerPolynomialRootRank p x ∈ˢ (omega : V) := by
  have hwo := integerPolynomialRoots_wellOrder hp
  have hbij := (orderTypeMap_isomorphism hwo).1
  have hfinite : FiniteSet (orderType RealLT (integerPolynomialRoots p)) := by
    apply finiteSet_of_cover (integerPolynomialRoots_finite hp)
      (value (orderTypeMap RealLT (integerPolynomialRoots p)))
    intro y hy
    exact surjection_value_surjective ⟨hbij.1, hbij.2.2⟩ hy
  have ht := (finite_ordinal_iff_mem_omega (orderType_isOrdinal hwo)).mp hfinite
  exact omega_transitive _ _ ht (function_value_mem hbij.1 hx)

/-- **Source:** Jech, Chapter 4, root-rank counting argument, p.44.
**Statement:** Equal root ranks for one nonzero polynomial identify the roots.
**Proof:** The canonical order-type map is a bijection on its root carrier.
**Formalization:** The hypotheses restrict the total rank operation to actual roots. -/
theorem integerPolynomialRootRank_injective {p x y : V}
    (hp : p ∈ˢ integerPolynomialSet) (hx : x ∈ˢ integerPolynomialRoots p)
    (hy : y ∈ˢ integerPolynomialRoots p)
    (he : integerPolynomialRootRank p x = integerPolynomialRootRank p y) : x = y :=
  bijection_value_injective (orderTypeMap_isomorphism (integerPolynomialRoots_wellOrder hp)).1
    hx hy he

/-- **Source:** Jech, Chapter 4, integer polynomial counting, p.44.
**Statement:** The carrier of nonzero integer polynomials is at most countable.
**Proof:** It is a subset of the countable carrier of finite integer sequences.
**Formalization:** Uses the Chapter 3 finite-sequence theorem with the verified integer counting. -/
theorem integerPolynomials_atMostCountable : AtMostCountable (integerPolynomialSet : V) :=
  atMostCountable_subset (Or.inr (finiteSequences_countable integer_countable))
    (fun _ hp => (mem_integerPolynomialSet_ordinal.mp hp).1)

/-- **Source:** Jech, Chapter 4, root incidence construction for Exercise 4.3, p.44.
**Definition:** The incidence carrier contains the pairs of a nonzero integer
polynomial and one of its real roots.
**Rationale:** Remembering the polynomial permits a uniform finite-rank label.
**Formalization:** This is bounded Separation from an internal Cartesian product. -/
noncomputable def integerPolynomialRootPairs : V :=
  sep (prod integerPolynomialSet realOrdinalSet)
    (fun p => pairSecond p ∈ˢ integerPolynomialRoots (pairFirst p))

/-- **Source:** Jech, Chapter 4, root incidence construction, p.44.
**Statement:** A pair belongs to the incidence carrier exactly when its first
coordinate is a nonzero integer polynomial and its second is a root.
**Proof:** Unpack product and Separation membership.
**Formalization:** The coordinates are the standard internal pair projections. -/
theorem kpair_mem_integerPolynomialRootPairs {p x : V} :
    kpair p x ∈ˢ integerPolynomialRootPairs ↔
      p ∈ˢ integerPolynomialSet ∧ x ∈ˢ integerPolynomialRoots p := by
  change kpair p x ∈ˢ sep _ _ ↔ _
  rw [mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, (mem_integerPolynomialRoots_ordinal.mp h.2).1⟩, h.2⟩⟩

/-- **Source:** Jech, Chapter 4, uniform root counting in Exercise 4.3, p.44.
**Statement:** Polynomial-root incidences form an at most countable set.
**Proof:** Map an incidence to the pair of its polynomial and canonical natural root rank.
The map is injective and its target is an at most countable product.
**Formalization:** Exhibits one internal injection; no family of chosen enumerations is used. -/
theorem integerPolynomialRootPairs_atMostCountable :
    AtMostCountable (integerPolynomialRootPairs : V) := by
  have htarget := atMostCountable_prod (integerPolynomials_atMostCountable (V := V))
    (Or.inr (omega_countable (V := V)))
  apply atMostCountable_iff_cardinalLE_omega.mpr
  apply CardinalLE.trans (B := prod integerPolynomialSet omega) _ htarget.cardinalLE
  refine ⟨graph integerPolynomialRootPairs
    (fun z => kpair (pairFirst z) (integerPolynomialRootRank (pairFirst z) (pairSecond z))),
    graph_isInjectionFrom ?_ ?_⟩
  · intro z hz
    have hzprod := (mem_sep.mp hz).1
    obtain ⟨p, _, x, _, rfl⟩ := mem_prod.mp hzprod
    obtain ⟨hp, hx⟩ := kpair_mem_integerPolynomialRootPairs.mp hz
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨hp, integerPolynomialRootRank_mem_omega hp hx⟩
  · intro z w hz hw he
    obtain ⟨p, _, x, _, rfl⟩ := mem_prod.mp (mem_sep.mp hz).1
    obtain ⟨q, _, y, _, rfl⟩ := mem_prod.mp (mem_sep.mp hw).1
    obtain ⟨hp, hx⟩ := kpair_mem_integerPolynomialRootPairs.mp hz
    obtain ⟨_, hy⟩ := kpair_mem_integerPolynomialRootPairs.mp hw
    simp only [pairFirst_kpair, pairSecond_kpair] at he
    obtain ⟨hpq, hxy⟩ := kpair_inj he
    subst q
    rw [integerPolynomialRootRank_injective hp hx hy hxy]

/-- **Source:** Jech, Chapter 4, algebraic real numbers, p.44.
**Definition:** The algebraic carrier consists of the reals that are roots
of some nonzero integer polynomial.
**Rationale:** A finite integer equation is an algebraic description of the real.
**Formalization:** All quantifiers over polynomials and roots refer to their internal carriers. -/
noncomputable def algebraicSet : V :=
  sep realOrdinalSet (fun x => ∃ p, p ∈ˢ integerPolynomialSet ∧ x ∈ˢ integerPolynomialRoots p)

/-- **Source:** Jech, Chapter 4, algebraicity criterion, p.44.
**Statement:** A real is algebraic exactly when some nonzero integer polynomial vanishes there.
**Proof:** Unpack the carrier definitions; root membership already supplies real membership.
**Formalization:** Makes the nonzero-polynomial restriction explicit. -/
theorem mem_algebraicSet {x : V} :
    x ∈ˢ algebraicSet ↔ ∃ p, p ∈ˢ integerPolynomialSet ∧ x ∈ˢ integerPolynomialRoots p := by
  constructor
  · exact fun hx => (mem_sep.mp hx).2
  · rintro ⟨p, hp, hx⟩
    exact mem_sep.mpr ⟨(mem_integerPolynomialRoots_ordinal.mp hx).1, p, hp, hx⟩

/-- **Source:** Jech, Chapter 4, algebraic real carrier, p.44.
**Statement:** Every algebraic number belongs to the constructed real carrier.
**Proof:** The algebraic carrier was formed by Separation from that carrier.
**Formalization:** Retains the exact relative-carrier relation needed for complements. -/
theorem algebraicSet_subset_realSet : (algebraicSet : V) ⊆ˢ realSet :=
  fun _ hx => (realOrdinalSet_eq_realSet (V := V)) ▸ (mem_sep.mp hx).1

/-- **Source:** Jech, Chapter 4, upper bound in Exercise 4.3, p.44.
**Statement:** Algebraic real numbers form an at most countable set.
**Proof:** Project the at most countable incidence carrier onto its root coordinate.
**Formalization:** Coverage is witnessed by each root's own polynomial; no extra selection is needed. -/
theorem algebraic_atMostCountable : AtMostCountable (algebraicSet : V) := by
  apply atMostCountable_of_cover integerPolynomialRootPairs_atMostCountable pairSecond
  · intro z hz
    obtain ⟨p, _, x, _, rfl⟩ := mem_prod.mp (mem_sep.mp hz).1
    obtain ⟨hp, hx⟩ := kpair_mem_integerPolynomialRootPairs.mp hz
    rw [pairSecond_kpair]
    exact mem_algebraicSet.mpr ⟨p, hp, hx⟩
  · intro x hx
    obtain ⟨p, hp, hroot⟩ := mem_algebraicSet.mp hx
    exact ⟨kpair p x, kpair_mem_integerPolynomialRootPairs.mpr ⟨hp, hroot⟩, pairSecond_kpair p x⟩

/-- **Source:** Jech, Chapter 4, infinitude in Exercise 4.3, p.44.
**Statement:** Every ordinal rational principal cut is algebraic.
**Proof:** If the rational is a reduced pair with numerator a and denominator b,
the linear graph has constant coefficient negative a and coefficient of the
variable b. Multiplication of principal cuts verifies the equation.
**Formalization:** Both coefficients are read or constructed from the actual fraction code. -/
theorem rationalOrdinalReal_mem_algebraicSet {q : V} (hq : q ∈ˢ rationalOrdinalSet) :
    rationalOrdinalReal q ∈ˢ algebraicSet := by
  obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hq).1
  obtain ⟨ha, hb, hbne, _⟩ := kpair_mem_rationalOrdinalSet.mp hq
  have hab := integerOrdinalNeg_mem ha
  have hbi : sumLeft b ∈ˢ integerSet := sumLeft_mem hb
  obtain ⟨p, hp, hbRange, heval⟩ := exists_integerPolynomialGraph_linear hab hbi
  have hpoly : p ∈ˢ integerPolynomialSet := mem_integerPolynomialSet_ordinal.mpr
    ⟨hp, sumLeft b, hbRange, fun e => hbne (kpair_inj e).2⟩
  have hreal := rationalOrdinalReal_mem hq
  apply mem_algebraicSet.mpr
  refine ⟨p, hpoly, mem_integerPolynomialRoots_ordinal.mpr ⟨hreal, ?_⟩⟩
  rw [heval _ hreal]
  change realOrdinalAdd (value integerOrdinalRealGraph (integerOrdinalNeg a))
    (realOrdinalMul (rationalOrdinalReal (kpair a b)) (value integerOrdinalRealGraph (sumLeft b))) =
    realOrdinalZero
  have hm := rationalOrdinalReal_mul_denominator hq
  rw [pairFirst_kpair, pairSecond_kpair] at hm
  rw [hm, integerOrdinalRealGraph_neg ha,
    realOrdinalNeg_add_cancel (function_value_mem integerOrdinalRealGraph_isInjectionFrom.1 ha)]

/-- **Source:** Jech, Chapter 4, infinitude in Exercise 4.3, p.44.
**Statement:** Every rational real is algebraic.
**Proof:** Apply the ordinal rational linear equation and identify its principal cut.
**Formalization:** The typed rational enters only at the representation comparison. -/
theorem realOfRat_mem_algebraicSet (q : Rat) : (realOfRat q : V) ∈ˢ algebraicSet := by
  have hq : (rationalCode q : V) ∈ˢ rationalOrdinalSet :=
    (rationalOrdinalSet_eq_rationalSet (V := V)).symm ▸ rationalCode_mem q
  change rationalReal (rationalCode q : V) ∈ˢ algebraicSet
  rw [← rationalOrdinalReal_eq_rationalReal (rationalCode_mem (V := V) q)]
  exact rationalOrdinalReal_mem_algebraicSet hq

/-- **Source:** Jech, Chapter 4, rational numbers among algebraic numbers, p.44.
**Statement:** The embedded rational carrier is a subset of the algebraic real carrier.
**Proof:** Every member is the real image of a rational code, and its linear
integer equation has just been checked.
**Formalization:** Uses the exact image of the canonical rational embedding. -/
theorem rationalRealImage_subset_algebraicSet : (rationalRealImage : V) ⊆ˢ algebraicSet := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp hq
  exact realOfRat_mem_algebraicSet a

/-- **Source:** Jech, Chapter 4, Exercise 4.3, p.44.
**Statement:** Algebraic real numbers are countably infinite.
**Proof:** Root ranks give an injection into omega. The principal cuts
of the natural numerals give the reverse injection. Apply Cantor–Bernstein.
**Formalization:** The conclusion is an actual internal bijection with omega. -/
theorem algebraic_countable : CountableSet (algebraicSet : V) := by
  apply cantor_bernstein algebraic_atMostCountable.cardinalLE
  refine ⟨realOrdinalNatGraph, graph_isInjectionFrom ?_ ?_⟩
  · exact fun _ hn => rationalOrdinalReal_mem_algebraicSet (rationalOrdinalNat_mem hn)
  · exact fun _ _ hn hm => realOrdinalNat_injective hn hm

/-- **Source:** Jech, Chapter 4, Exercise 4.3, p.44.
**Statement:** The set of all algebraic reals is countable.
**Proof:** Apply the proved countability theorem for the internal algebraic carrier.
**Formalization:** The nonzero-polynomial correction and exact infinite countability are included. -/
theorem exercise_4_3 : CountableSet (algebraicSet : V) := algebraic_countable

/-!
## Exercise 4.5 — irrational and transcendental numbers

**Statement.** Prove both of the following cardinal equalities:

1. The set of all irrational real numbers has cardinality $\mathfrak c$.
2. The set of all transcendental real numbers has cardinality $\mathfrak c$.

The irrational reals are the reals outside the rational image. The
**transcendental** reals are those outside the algebraic carrier:
no nonzero polynomial with integer coefficients vanishes there.
These are different exclusions, since some irrational numbers are
algebraic. Both excluded sets, however, are countable.

<details class="proof" markdown="1">
<summary>Solution</summary>

Exercise 4.4 established that removing an at most countable subset
from the real line leaves a set equinumerous with the whole real line.
For part (i), remove the countable image of the rationals. For part
(ii), remove the algebraic carrier, whose countability is Exercise
4.3. Each resulting complement therefore has cardinality
$\mathfrak c=|\mathbb R|$.

</details>
-/

/-- **Source:** Jech, Chapter 4, transcendental real numbers and Exercise 4.5(ii), pp.44–45.
**Definition:** Transcendental reals are the real numbers outside the algebraic carrier.
**Rationale:** They satisfy no nonzero integer polynomial equation.
**Formalization:** This is a relative complement inside the actual real-cut carrier. -/
noncomputable def transcendentalSet : V := diff realSet algebraicSet

/-- **Source:** Jech, Chapter 4, transcendence criterion, pp.44–45.
**Statement:** A transcendental real is a real at which every nonzero integer
polynomial has a nonzero value, and conversely.
**Proof:** Unpack the relative complement and the algebraicity witness.
**Formalization:** The polynomial quantifier is bounded by the internal nonzero carrier. -/
theorem mem_transcendentalSet {x : V} :
    x ∈ˢ transcendentalSet ↔ x ∈ˢ realSet ∧
      ∀ p, p ∈ˢ integerPolynomialSet → integerPolynomialEval p x ≠ realZero := by
  constructor
  · intro hx
    obtain ⟨hxR, hxa⟩ := mem_diff.mp hx
    refine ⟨hxR, ?_⟩
    intro p hp he
    exact hxa (mem_algebraicSet.mpr ⟨p, hp, mem_integerPolynomialRoots.mpr
      ⟨hxR, (integerPolynomialGraphEval_eq (mem_integerPolynomialSet.mp hp).1 hxR).trans he⟩⟩)
  · rintro ⟨hxR, hnone⟩
    apply mem_diff.mpr
    refine ⟨hxR, ?_⟩
    intro hxa
    obtain ⟨p, hp, hx⟩ := mem_algebraicSet.mp hxa
    exact hnone p hp ((integerPolynomialGraphEval_eq (mem_integerPolynomialSet.mp hp).1 hxR).symm.trans
      (mem_integerPolynomialRoots.mp hx).2)

/-- **Source:** Jech, Chapter 4, Exercise 4.5(ii), p.45.
**Statement:** The transcendental reals have continuum cardinality.
**Proof:** Remove the countable algebraic carrier using Exercise 4.4.
**Formalization:** Gives an internal bijection with the established real carrier. -/
theorem transcendental_equinumerous_reals :
    EquinumerousSets (transcendentalSet : V) realSet :=
  exercise_4_4 algebraicSet_subset_realSet algebraic_atMostCountable

/-- **Source:** Jech, Chapter 4, Exercise 4.5(i)–(ii), p.45.
**Statement:** Both irrational and transcendental real numbers have cardinality continuum.
**Proof:** Apply countable-complement preservation to the rational and algebraic carriers.
**Formalization:** Each equality is expressed by an actual internal bijection to the real carrier. -/
theorem exercise_4_5 :
    EquinumerousSets (irrationalSet : V) realSet ∧
      EquinumerousSets (transcendentalSet : V) realSet :=
  ⟨irrational_equinumerous_reals, transcendental_equinumerous_reals⟩

end Jech.Chapter04
