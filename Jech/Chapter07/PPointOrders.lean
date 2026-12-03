import Jech.Chapter07.Pseudointersections
import Jech.Chapter07.FinitePredecessorOrders

/-!
# A monotone large set in a countable linear order

## Exercise 7.8 — Order type omega or its reverse

**Statement.** Let $(P,<)$ be a countable linear order, and let $D$ be
a p-point on $P$. Prove that some $X\in D$ has order type $\omega$ or
$\omega^*$. In the reverse case, $X$ has an enumeration
$x_0>x_1>x_2>\cdots$; in the first case the enumeration is increasing.

The conclusion requires the chosen set to belong to the given ultrafilter.
An arbitrary infinite monotone subset would not suffice. The p-point
property handles this by giving one large set that respects countably
many ultrafilter decisions up to finite error.

At each point $p$, ask whether its predecessor segment is large. The
ultrafilter selects that segment or its complement. Enumerate these
decisions by a countable listing of $P$, and take a large
pseudointersection. In the resulting set $X$, each point of the ambient
order has either finitely many predecessors in $X$ or finitely many
successors in $X$.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.8</summary>

For each $p\in P$, put $L_p=\{x\in P:x<p\}$. Select $L_p$ if it belongs
to $D$, and select $P\setminus L_p$ otherwise. This is an explicit rule,
so the countable list of selected large sets is an actual function graph.
The p-point pseudointersection theorem yields $X\in D$ almost contained
in every selected set.

If $L_p$ was selected, the members of $X$ strictly above $p$ belong to
the finite exceptional difference. If its complement was selected, the
members of $X$ below $p$ belong to the finite exceptional difference.
Thus the asserted finite-side alternative holds for every $p$.

Let $Y$ be the points of $X$ having only finitely many predecessors in
$X$. If $Y\in D$, its inherited order has finite predecessors at every
point. Otherwise $X\setminus Y\in D$, and the finite-side alternative
gives finite successors at every point of that set. Every member of a
nonprincipal ultrafilter is infinite. The preceding order-type criterion,
applied directly or to the reversed relation, now gives the required
actual enumeration. No additional Choice hypothesis is used.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, simultaneous order-cut decisions in Exercise 7.8, p.86.
**Statement:** A p-point on a countable linear order has a large set for which every ambient point has a finite side.
**Proof:** Enumerate the chosen predecessor segments or complements and apply the p-point sequence-pseudointersection theorem.
**Formalization:** The countable list is an internal graph obtained by an explicit case distinction; no set-theoretic Choice is added. -/
theorem IsPPointOn.order_finite_side {r : V → V → Prop} {D P : V}
    (hD : IsPPointOn D P) (hP : IsLinearOrderOn r P) (hc : AtMostCountable P) :
    ∃ X, X ∈ˢ D ∧ ∀ p, p ∈ˢ P →
      FiniteSet (initialSegment r X p) ∨ FiniteSet (initialSegment (fun x y => r y x) X p) := by
  classical
  have hInf := hD.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hD.nonprincipal
  have hcount : CountableSet P := hc.resolve_left (hInf P hD.whole_mem)
  obtain ⟨E,hE⟩ := hcount.symm
  let L := fun p => initialSegment r P p
  let C := fun p => if L p ∈ˢ D then L p else diff P (L p)
  have hC : ∀ p, p ∈ˢ P → C p ∈ˢ D := by
    intro p _hp
    unfold C
    split
    · assumption
    · exact (hD.toIsUltrafilterOn.not_mem_iff_complement (initialSegment_subset r P p)).mp (by assumption)
  let f := graph omega (fun n => C (value E n))
  have hf : IsFunctionFrom f omega D :=
    graph_isFunctionFrom (fun n hn => hC _ (function_value_mem hE.1 hn))
  obtain ⟨X,hX,hbelow⟩ := hD.sequence_pseudointersection hf
  refine ⟨X,hX,?_⟩
  intro p hp
  obtain ⟨n,hn,he⟩ := surjection_value_surjective ⟨hE.1,hE.2.2⟩ hp
  have hb := hbelow n hn
  have hv : value f n = C p := by
    change value (graph omega (fun n => C (value E n))) n = C p
    rw [value_graph_on _ _ hn,he]
  rw [hv] at hb
  by_cases hL : L p ∈ˢ D
  · have hh : AlmostSubset X (L p) := by simpa only [C,ite_eq_left hL] using hb
    refine Or.inr (finiteSet_subset hh ?_)
    intro x hx
    have hx' := mem_initialSegment.mp hx
    refine mem_diff.mpr ⟨hx'.1,?_⟩
    intro hxl
    exact hP.asymm hp (hD.mem_subset hX x hx'.1) hx'.2 (mem_initialSegment.mp hxl).2
  · have hh : AlmostSubset X (diff P (L p)) := by simpa only [C,ite_eq_right hL] using hb
    refine Or.inl (finiteSet_subset hh ?_)
    intro x hx
    have hx' := mem_initialSegment.mp hx
    refine mem_diff.mpr ⟨hx'.1,?_⟩
    intro hxd
    exact (mem_diff.mp hxd).2 (mem_initialSegment.mpr ⟨hD.mem_subset hX x hx'.1,hx'.2⟩)

private theorem reverse_linear {r : V → V → Prop} {P : V}
    (hP : IsLinearOrderOn r P) : IsLinearOrderOn (fun x y => r y x) P := by
  refine ⟨⟨hP.irrefl,?_⟩,?_⟩
  · intro x y z hx hy hz hyx hzy
    exact hP.trans hz hy hx hzy hyx
  · intro x y hx hy
    rcases hP.trichotomy hy hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)

/-- **Source:** Jech, Chapter 7, Exercise 7.8, p.86.
**Statement:** A p-point on a countable linear order has a member of order type omega or reverse omega.
**Proof:** Split a large finite-side set according to finite predecessors, use the ultrafilter decision, and apply the exact order-type criterion in the selected orientation.
**Formalization:** Each alternative supplies an actual bijective order-enumeration graph from internal omega; finite countable carriers are excluded by the p-point's nonprincipality, not by an extra assumption. -/
theorem exercise_7_8 {r : V → V → Prop} {D P : V}
    (hP : IsLinearOrderOn r P) (hc : AtMostCountable P) (hD : IsPPointOn D P) :
    ∃ X, X ∈ˢ D ∧ (OrderIsomorphic Mem r (omega : V) X ∨
      OrderIsomorphic Mem (fun x y => r y x) (omega : V) X) := by
  classical
  obtain ⟨X,hX,hside⟩ := hD.order_finite_side hP hc
  let Y := sep X (fun p => FiniteSet (initialSegment r X p))
  have hYP : Y ⊆ˢ P := Subset.trans sep_subset (hD.mem_subset hX)
  have hInf := hD.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hD.nonprincipal
  by_cases hY : Y ∈ˢ D
  · refine ⟨Y,hY,Or.inl (omega_type_of_finite_predecessors (hP.mono hYP) (hInf Y hY) ?_)⟩
    intro p hp
    refine finiteSet_subset (mem_sep.mp hp).2 ?_
    intro x hx
    have hh := mem_initialSegment.mp hx
    exact mem_initialSegment.mpr ⟨(mem_sep.mp hh.1).1,hh.2⟩
  · let Z := inter X (diff P Y)
    have hZ : Z ∈ˢ D := hD.inter_mem hX ((hD.toIsUltrafilterOn.not_mem_iff_complement hYP).mp hY)
    have hZP : Z ⊆ˢ P := hD.mem_subset hZ
    refine ⟨Z,hZ,Or.inr (omega_type_of_finite_predecessors ((reverse_linear hP).mono hZP) (hInf Z hZ) ?_)⟩
    intro p hp
    have hpX := (mem_inter.mp hp).1
    have hpnot := (mem_diff.mp (mem_inter.mp hp).2).2
    have hright : FiniteSet (initialSegment (fun x y => r y x) X p) := by
      rcases hside p (hZP p hp) with hl | hr
      · exact (hpnot (mem_sep.mpr ⟨hpX,hl⟩)).elim
      · exact hr
    refine finiteSet_subset hright ?_
    intro x hx
    have hh := mem_initialSegment.mp hx
    exact mem_initialSegment.mpr ⟨(mem_inter.mp hh.1).1,hh.2⟩

end Jech.Chapter07
