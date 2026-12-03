import Jech.Chapter04.ClosedIntervals
import Jech.Chapter04.MetricConstructions

/-!
# Compactness of closed real intervals

## From a supremum to a finite subcover

The nested-interval theorem already used order completeness to produce
a point in a decreasing sequence of closed intervals. For measure
theory we need the open-cover form of compactness: **every open cover
of a closed bounded interval has a finite subcover**. The cover may
be an arbitrary set of open sets; it need not have an enumeration.

The idea is to ask how far a finite subcover can reach from the left
endpoint. Collect all endpoints $x$ for which $[a,x]$ has a finite
subcover, and let $c$ be their supremum. A covering neighborhood of
$c$ extends on both sides of $c$. Its left side overlaps an interval
already covered finitely, and its right side therefore lets us extend
that finite cover. Unless the right endpoint $b$ has been reached,
this contradicts the definition of the supremum.

The proof uses neither countable Choice nor a sequence of successively
chosen covers. One finite-cover witness and one neighborhood suffice
at the decisive supremum. This distinction matters later: Choice in
the outer-measure construction enters when selecting countably many
near-optimal covers, not when extracting a finite subcover of one
closed interval.

<details class="proof" markdown="1">
<summary>Proof of compactness</summary>

Let $\mathcal C$ cover $[a,b]$, with $a\le b$. Let $S$ consist
of the $x\in[a,b]$ for which $[a,x]$ is covered by a finite
subfamily of $\mathcal C$. The point $a$ belongs to $S$, since
one member of the cover contains it. Also $b$ bounds $S$. Thus
$c=\sup S$ exists and lies in $[a,b]$.

Choose $U\in\mathcal C$ containing $c$ and an interval
$(l,r)$ with $c\in(l,r)\subseteq U$. Some $x\in S$ satisfies
$l<x$: otherwise $l$ would be an upper bound smaller than $c$.
Take a finite cover of $[a,x]$ and adjoin $U$. The enlarged finite
family covers $[a,y]$ whenever $a\le y\le b$ and $y<r$.
Indeed, points at most $x$ are covered already, and the remaining
points lie between $l$ and $r$.

If $b<r$, this is a finite cover of the whole interval. Otherwise
$r\le b$, and density gives $c<y<r\le b$. Then $y\in S$,
contradicting that $c$ bounds $S$. The case $a=b$ is included.
If the endpoints are reversed, the interval is empty and has the
empty finite subcover.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, closed-interval compactness used in the
Lebesgue-measure construction, p. 42; completeness in Theorem 4.1.
**Statement:** A closed interval in a complete dense order without endpoints
is compact for its interval topology.
**Proof:** Take the supremum of endpoints reached by finite subcovers;
a neighborhood of that supremum either finishes the cover or extends it
past its own supremum, a contradiction.
**Formalization:** Open covers and finite subcovers are internal sets.
**Axiom note:** No form of set-theoretic Choice is required. -/
theorem closedOrderInterval_compact {r : V → V → Prop} {P a b : V}
    (hP : IsCompleteOrderOn r P) (hd : IsDenseOrderOn r P)
    (hno : HasNoEndpoints r P) (ha : a ∈ˢ P) (hb : b ∈ˢ P) :
    IsCompactSet (orderTopology r P) P (closedOrderInterval r P a b) := by
  classical
  refine ⟨fun x hx => (mem_closedOrderInterval.mp hx).1, ?_⟩
  intro C hC hcover
  by_cases hab : OrderLE r a b
  · let Covered := fun x => ∃ D, FiniteSet D ∧ D ⊆ˢ C ∧
        closedOrderInterval r P a x ⊆ˢ sUnion D
    let S := sep (closedOrderInterval r P a b) Covered
    have hSP : S ⊆ˢ P := fun x hx =>
      (mem_closedOrderInterval.mp (mem_sep.mp hx).1).1
    have haS : a ∈ˢ S := by
      obtain ⟨U, hUC, haU⟩ := mem_sUnion.mp
        (hcover a (closedOrderInterval_left ha hab))
      refine mem_sep.mpr ⟨closedOrderInterval_left ha hab,
        sing U, finiteSet_singleton U, ?_, ?_⟩
      · intro W hW
        exact (mem_sing.mp hW).symm ▸ hUC
      · intro z hz
        obtain ⟨hzP, haz, hza⟩ := mem_closedOrderInterval.mp hz
        have he := hP.toIsStrictOrderOn.le_antisymm ha hzP haz hza
        exact mem_sUnion.mpr ⟨U, mem_sing.mpr rfl, he ▸ haU⟩
    have hbS : IsUpperBoundOf r P S b := by
      refine ⟨hb, ?_⟩
      intro x hx
      exact (mem_closedOrderInterval.mp (mem_sep.mp hx).1).2.2.elim Or.inr Or.inl
    obtain ⟨c, hc⟩ := hP.supremum S hSP ⟨a, haS⟩ ⟨b, hbS⟩
    have hcP := hc.1.1
    have hac : OrderLE r a c := (hc.1.2 a haS).elim Or.inr Or.inl
    have hcb : OrderLE r c b := (hc.2 b hbS).elim Or.inr Or.inl
    obtain ⟨U, hUC, hcU⟩ := mem_sUnion.mp
      (hcover c (mem_closedOrderInterval.mpr ⟨hcP, hac, hcb⟩))
    obtain ⟨I, hI, hcI, hIU⟩ :=
      (intervals_basis_orderTopology hd hno).2.2 U (hC U hUC) c hcU
    obtain ⟨l, hl, q, hq, rfl⟩ := mem_intervalBasis.mp hI
    obtain ⟨_, hlc, hcq⟩ := mem_orderInterval.mp hcI
    have hxexists : ∃ x, x ∈ˢ S ∧ r l x := by
      apply Classical.byContradiction
      intro hn
      have hlS : IsUpperBoundOf r P S l := by
        refine ⟨hl, ?_⟩
        intro x hx
        rcases hP.trichotomy (hSP x hx) hl with hxl | he | hlx
        · exact Or.inr hxl
        · exact Or.inl he
        · exact (hn ⟨x, hx, hlx⟩).elim
      rcases hc.2 l hlS with he | hcl
      · exact hP.irrefl hcP (he.symm ▸ hlc)
      · exact hP.toIsStrictOrderOn.asymm hl hcP hlc hcl
    obtain ⟨x, hxS, hlx⟩ := hxexists
    have hxP := hSP x hxS
    obtain ⟨D, hD, hDC, hDx⟩ := (mem_sep.mp hxS).2
    let E := binUnion D (sing U)
    have hE : FiniteSet E := finiteSet_binUnion hD (finiteSet_singleton U)
    have hEC : E ⊆ˢ C := by
      intro W hW
      rcases mem_binUnion.mp hW with hW | hW
      · exact hDC W hW
      · exact (mem_sing.mp hW).symm ▸ hUC
    have hEy : ∀ y, y ∈ˢ P → r y q →
        closedOrderInterval r P a y ⊆ˢ sUnion E := by
      intro y hy hyq z hz
      obtain ⟨hzP, haz, hzy⟩ := mem_closedOrderInterval.mp hz
      by_cases hzx : OrderLE r z x
      · obtain ⟨W, hWD, hzW⟩ := mem_sUnion.mp
          (hDx z (mem_closedOrderInterval.mpr ⟨hzP, haz, hzx⟩))
        exact mem_sUnion.mpr ⟨W, mem_binUnion.mpr (Or.inl hWD), hzW⟩
      · have hxz : r x z := by
          rcases hP.trichotomy hxP hzP with hxz | he | hzx'
          · exact hxz
          · exact (hzx (Or.inr he.symm)).elim
          · exact (hzx (Or.inl hzx')).elim
        have hzq : r z q := by
          rcases hzy with hzy | he
          · exact hP.trans hzP hy hq hzy hyq
          · exact he.symm ▸ hyq
        exact mem_sUnion.mpr ⟨U, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)),
          hIU z (mem_orderInterval.mpr ⟨hzP, hP.trans hl hxP hzP hlx hxz, hzq⟩)⟩
    by_cases hbq : r b q
    · exact ⟨E, hE, hEC, hEy b hb hbq⟩
    · have hqb : OrderLE r q b := by
        rcases hP.trichotomy hq hb with hqb | he | hbq'
        · exact Or.inl hqb
        · exact Or.inr he
        · exact (hbq hbq').elim
      obtain ⟨y, hy, hcy, hyq⟩ := hd.between hcP hq hcq
      have hay := hP.toIsStrictOrderOn.le_trans ha hcP hy hac (Or.inl hcy)
      have hyb := hP.toIsStrictOrderOn.le_trans hy hq hb (Or.inl hyq) hqb
      have hyS : y ∈ˢ S := mem_sep.mpr
        ⟨mem_closedOrderInterval.mpr ⟨hy, hay, hyb⟩, E, hE, hEC, hEy y hy hyq⟩
      rcases hc.1.2 y hyS with he | hyc
      · exact (hP.irrefl hcP (he ▸ hcy)).elim
      · exact (hP.toIsStrictOrderOn.asymm hcP hy hcy hyc).elim
  · refine ⟨empty, empty_finiteSet, empty_subset _, ?_⟩
    intro x hx
    obtain ⟨hxP, hax, hxb⟩ := mem_closedOrderInterval.mp hx
    exact (hab (hP.toIsStrictOrderOn.le_trans ha hxP hb hax hxb)).elim

/-- **Source:** Jech, Chapter 4, compact closed real intervals used in
Lebesgue measure, p. 42.
**Statement:** Every closed real interval is compact in the real topology.
**Proof:** Apply the complete dense order theorem to the rational-cut reals.
**Formalization:** Includes singleton and reversed-endpoint empty intervals;
the interval is the existing internal closedOrderInterval carrier. -/
theorem real_closedInterval_compact {a b : V}
    (ha : a ∈ˢ (realSet : V)) (hb : b ∈ˢ (realSet : V)) :
    IsCompactSet realTopology realSet (closedOrderInterval RealLT realSet a b) :=
  closedOrderInterval_compact real_complete real_dense real_noEndpoints ha hb

end Jech.Chapter04
