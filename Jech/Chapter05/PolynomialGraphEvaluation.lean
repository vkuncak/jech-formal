import Jech.Chapter02.FiniteOrdinalReversal
import Jech.Chapter02.FiniteSequenceFolds
import Jech.Chapter05.FieldGraphs
import Jech.Chapter05.PolynomialGraphs

/-!
# Evaluating a polynomial graph

Let $e$ be a graph mapping coefficients into a field $G$, and let
$x\in G$. To evaluate a coefficient graph $p$, start at zero in $G$
and read the graph in decreasing order of indices. At a coefficient
$a$, replace the current value $y$ by $e(a)+xy$. The evaluation history
is itself a finite graph. Both the multiplication by $x$ and the
addition of the next coefficient are applications of the field's
operation graphs.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def hornerUpdate (G e x p i y : V) : V :=
  FieldGraph.add G (value e (value p (value (finiteOrdinalReversal (dom p)) i)))
    (FieldGraph.mul G x y)

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Definition:** The Horner step maps an index and a partial value
to the next value. **Rationale:** Reversing the index visits the leading
coefficient first. **Formalization:** Separation forms the step graph
inside the product of the step domain and the target field. -/
noncomputable def polynomialGraphHornerStep (G e x p : V) : V :=
  boundedGraph (prod (dom p) (FieldGraph.carrier G)) (FieldGraph.carrier G)
    (fun s => hornerUpdate G e x p (pairFirst s) (pairSecond s))

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** The Horner step is a function on index-value
pairs. **Proof:** The coefficient map and field operations preserve
their declared carriers. **Formalization:** Only functionality of the
coefficient map is needed for the range assertion. -/
theorem polynomialGraphHornerStep_isFunctionFrom {G e x p K : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K) :
    IsFunctionFrom (polynomialGraphHornerStep G e x p)
      (prod (dom p) (FieldGraph.carrier G)) (FieldGraph.carrier G) := by
  apply boundedGraph_isFunctionFrom
  intro s hs
  obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod.mp hs
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hG.add_closed
    (function_value_mem he (function_value_mem hp (finiteOrdinalReversal_value hn hi).1))
    (hG.mul_closed hx hy)

private theorem polynomialGraphHornerStep_value {G e x p K i y : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K)
    (hi : i ∈ˢ dom p) (hy : y ∈ˢ FieldGraph.carrier G) :
    value (polynomialGraphHornerStep G e x p) (kpair i y) = hornerUpdate G e x p i y := by
  unfold polynomialGraphHornerStep
  have hu : hornerUpdate G e x p i y ∈ˢ FieldGraph.carrier G :=
    hG.add_closed
      (function_value_mem he (function_value_mem hp (finiteOrdinalReversal_value hn hi).1))
      (hG.mul_closed hx hy)
  have h := value_boundedGraph (F := fun s => hornerUpdate G e x p (pairFirst s) (pairSecond s))
    (kpair_mem_prod.mpr ⟨hi, hy⟩) (by rwa [pairFirst_kpair, pairSecond_kpair])
  simpa only [pairFirst_kpair, pairSecond_kpair] using h

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Definition:** Record the initial zero and every successive
Horner value. **Rationale:** The final stage is the polynomial's value.
**Formalization:** The history has the successor of the coefficient
length as its domain. -/
noncomputable def polynomialGraphHornerHistory (G e x p : V) : V :=
  finiteRecursionGraph (FieldGraph.carrier G) (polynomialGraphHornerStep G e x p)
    (FieldGraph.zero G) (dom p)

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** The evaluation history is a function from the
successor of the coefficient length into the field. **Proof:** Apply
finite recursion with the Horner step graph. **Formalization:** The
history and its range are internal sets. -/
theorem polynomialGraphHornerHistory_isFunctionFrom {G e x p K : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K) :
    IsFunctionFrom (polynomialGraphHornerHistory G e x p) (vsucc (dom p))
      (FieldGraph.carrier G) :=
  finiteRecursionGraph_isFunctionFrom hn hG.zero_mem
    (polynomialGraphHornerStep_isFunctionFrom hG hx he hn hp)

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** The Horner history starts at the field's zero.
**Proof:** Use the initial equation of finite recursion.
**Formalization:** The initial index is the empty ordinal. -/
theorem polynomialGraphHornerHistory_zero {G e x p K : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K) :
    value (polynomialGraphHornerHistory G e x p) empty = FieldGraph.zero G :=
  value_finiteRecursionGraph_zero hn hG.zero_mem
    (polynomialGraphHornerStep_isFunctionFrom hG hx he hn hp)

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** Each new value is the mapped coefficient plus the
point times the previous value. **Proof:** Evaluate the finite recursion
equation at an index within the domain of the step. **Formalization:**
The coefficient index is the value of the reversal graph. -/
theorem polynomialGraphHornerHistory_succ {G e x p K i : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K) (hi : i ∈ˢ dom p) :
    value (polynomialGraphHornerHistory G e x p) (vsucc i) =
      FieldGraph.add G (value e (value p (value (finiteOrdinalReversal (dom p)) i)))
        (FieldGraph.mul G x (value (polynomialGraphHornerHistory G e x p) i)) := by
  have hstep := polynomialGraphHornerStep_isFunctionFrom hG hx he hn hp
  have hf := polynomialGraphHornerHistory_isFunctionFrom hG hx he hn hp
  have hy := function_value_mem hf (mem_vsucc.mpr (Or.inl hi))
  change value (polynomialGraphHornerHistory G e x p) (vsucc i) =
    hornerUpdate G e x p i (value (polynomialGraphHornerHistory G e x p) i)
  exact (value_finiteRecursionGraph_succ hn hG.zero_mem hstep hi).trans
    (polynomialGraphHornerStep_value hG hx he hn hp hi hy)

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Definition:** Read the last value of the finite Horner history.
**Rationale:** The last stage has processed every coefficient.
**Formalization:** Evaluation uses the exact length of the given
coefficient graph. -/
noncomputable def polynomialGraphEvaluate (G e x p : V) : V :=
  value (polynomialGraphHornerHistory G e x p) (dom p)

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** The value of evaluation lies in the target field.
**Proof:** The final index belongs to the history's domain.
**Formalization:** The value is a carrier member in the set universe. -/
theorem polynomialGraphEvaluate_mem {G e x p K : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K) :
    polynomialGraphEvaluate G e x p ∈ˢ FieldGraph.carrier G :=
  function_value_mem (polynomialGraphHornerHistory_isFunctionFrom hG hx he hn hp)
    (self_mem_vsucc _)

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** Evaluation of a zero-length coefficient graph is
the field's zero. **Proof:** Its last stage is its first stage.
**Formalization:** The assertion applies in particular to the empty
polynomial graph. -/
theorem polynomialGraphEvaluate_zero_length {G e x p K : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G)) (hp : IsFunctionFrom p (dom p) K)
    (hdom : dom p = empty) : polynomialGraphEvaluate G e x p = FieldGraph.zero G := by
  unfold polynomialGraphEvaluate
  rw [hdom]
  exact polynomialGraphHornerHistory_zero hG hx he (hdom.symm ▸ empty_mem_omega) hp

/-- **Source:** Jech, Chapter 5, polynomial evaluation in root adjunction,
p. 50. **Statement:** If a coefficient graph starts with one coefficient
followed by a shorter graph, its value is the mapped first coefficient
plus the point times the shorter value. **Proof:** In decreasing order,
both evaluations perform the shorter graph's updates first. The longer
graph then processes its first coefficient. **Formalization:** The
length condition and the entry condition express the tail relation
entirely with finite ordinals and graph values. -/
theorem polynomialGraphEvaluate_cons {G e x p q K : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hqn : dom q ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K)
    (hq : IsFunctionFrom q (dom q) K) (hdom : dom p = vsucc (dom q))
    (htail : ∀ i, i ∈ˢ dom q → value p (vsucc i) = value q i) :
    polynomialGraphEvaluate G e x p = FieldGraph.add G (value e (value p empty))
      (FieldGraph.mul G x (polynomialGraphEvaluate G e x q)) := by
  have hpn := hdom.symm ▸ vsucc_mem_omega hqn
  have hpstep := polynomialGraphHornerStep_isFunctionFrom hG hx he hpn hp
  have hqstep := polynomialGraphHornerStep_isFunctionFrom hG hx he hqn hq
  have hlast : dom q ∈ˢ dom p := hdom.symm ▸ self_mem_vsucc (dom q)
  have hqval := polynomialGraphEvaluate_mem hG hx he hqn hq
  have hagree : ∀ i, i ∈ˢ dom q → ∀ y, y ∈ˢ FieldGraph.carrier G →
      value (polynomialGraphHornerStep G e x q) (kpair i y) =
        value (polynomialGraphHornerStep G e x p) (kpair i y) := by
    intro i hi y hy
    have hip : i ∈ˢ dom p := hdom.symm ▸ mem_vsucc.mpr (Or.inl hi)
    rw [polynomialGraphHornerStep_value hG hx he hqn hq hi hy,
      polynomialGraphHornerStep_value hG hx he hpn hp hip hy]
    unfold hornerUpdate
    rw [hdom, finiteOrdinalReversal_extend hqn hi,
      htail _ (finiteOrdinalReversal_value hqn hi).1]
  calc
    polynomialGraphEvaluate G e x p =
        finiteFold (FieldGraph.carrier G) (polynomialGraphHornerStep G e x p)
          (FieldGraph.zero G) (vsucc (dom q)) := by
      rw [← hdom]
      rfl
    _ = value (polynomialGraphHornerStep G e x p)
        (kpair (dom q) (polynomialGraphEvaluate G e x q)) :=
      finiteFold_succ hqn hG.zero_mem hqstep (hdom ▸ hpstep) hagree
    _ = _ := by
      rw [polynomialGraphHornerStep_value hG hx he hpn hp hlast hqval]
      unfold hornerUpdate
      rw [hdom, finiteOrdinalReversal_last hqn]

end Jech.Chapter05
