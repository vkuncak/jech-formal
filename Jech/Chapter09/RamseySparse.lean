import Jech.Chapter02.OmegaParity
import Jech.Chapter09.CountableNodeRecursion
import Jech.Chapter09.UltrafilterColorings
import Jech.Chapter04.CompactCovers

/-!
# Sparse large sets in a Ramsey ultrafilter

## Separating points by prescribed finite bounds

The diagonal argument needs a large set whose successive points are
sufficiently far apart. A Ramsey ultrafilter supplies exactly this kind
of thinning.

**Proposition.** Let $D$ be a Ramsey ultrafilter on $\omega$, and let
$g:\omega\to\omega$. There is $H\in D$ such that whenever
$x<y$ belong to $H$, we have $g(x)<y$.

The bound $g(x)$ can depend on the earlier point. This is stronger than
requiring a fixed minimum gap and is the useful form for ignoring the
finitely many exceptions to each requirement of a pseudointersection.

<details class="proof" markdown="1">
<summary>Proof by finite intervals</summary>

Construct increasing natural cutpoints $c_0=0<c_1<c_2<\cdots$ so that

$$x<c_n\quad\Longrightarrow\quad g(x)<c_{n+1}.$$

At each step only finitely many values of $g$ need bounding; choose the
least possible next cutpoint. The cutpoints are unbounded because
$n\le c_n$. Label each natural number by the unique interval
$[c_n,c_{n+1})$ containing it. Every label fibre is finite.

Selectivity gives a large set on which the labeling is constant or
one-to-one. The constant case would make a finite set large, so the
labels are distinct. Partition this large set according to the parity
of its labels and retain a large parity class. Two points in the
retained class lie in intervals whose indices differ by at least two.
If $x\in[c_i,c_{i+1})$ and $y\in[c_j,c_{j+1})$ with $i+2\le j$, then

$$g(x)<c_{i+2}\le c_j\le y.$$

Every selection made in defining cutpoints and labels is a least natural
number. The only large-set selections are applications of the given
Ramsey-ultrafilter property and finite-union primeness. The cut sequence
and the alternating colors are defined by internal omega recursion.
The interval labels and the retained sets are obtained by leastness and
Separation.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def gapStep (G : V → V) (t : V) : V :=
  ordinalLeast omega (fun b => t ∈ˢ b ∧ ∀ x, x ∈ˢ t → G x ∈ˢ b)

private theorem gapStep_spec {G : V → V} (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega)
    {t : V} (ht : t ∈ˢ (omega : V)) :
    gapStep G t ∈ˢ (omega : V) ∧ t ∈ˢ gapStep G t ∧ ∀ x, x ∈ˢ t → G x ∈ˢ gapStep G t := by
  let F := binUnion (sing t) (image G t)
  have hfin : FiniteSet F := finiteSet_binUnion (finiteSet_singleton t)
    (finiteSet_image (natural_finiteSet ht) G)
  have hF : F ⊆ˢ (omega : V) := by
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact (mem_sing.mp hx).symm ▸ ht
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact hG y (ordinal_omega.transitive t y ht hy)
  obtain ⟨b, hb, hFb⟩ := finite_naturals_bounded hfin hF
  have hex : ∃ b, b ∈ˢ (omega : V) ∧ t ∈ˢ b ∧ ∀ x, x ∈ˢ t → G x ∈ˢ b :=
    ⟨b, hb, hFb t (mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))),
      fun x hx => hFb (G x) (mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨x, hx, rfl⟩)))⟩
  exact (ordinalLeast_spec ordinal_omega _ hex).imp_right And.left

private noncomputable def gapStepGraph (G : V → V) : V :=
  boundedGraph omega omega (gapStep G)

/-- **Source:** Jech, Chapter 9, finite-interval thinning used in the proof of (9.2), pp.108–109.
**Definition:** The natural gap sequence is the internal iteration of the least-cutpoint function from zero.
**Rationale:** Finite intervals between these cutpoints allow selective thinning with controlled gaps.
**Formalization:** The rule graph is bounded by the product of omega with itself, and the sequence is defined by internal omega recursion. -/
noncomputable def naturalGapSequence (G : V → V) : V :=
  omegaIteration (value (gapStepGraph G)) empty

private noncomputable def gapCut (G : V → V) (n : V) : V := value (naturalGapSequence G) n

private theorem gapCut_zero (G : V → V) : gapCut G empty = empty :=
  omegaIteration_zero _ _

private theorem gapCut_mem {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {n : V} (hn : n ∈ˢ (omega : V)) :
    gapCut G n ∈ˢ (omega : V) := by
  have hstep : IsFunctionFrom (gapStepGraph G) omega omega :=
    boundedGraph_isFunctionFrom (fun _ hx => (gapStep_spec hG hx).1)
  exact omegaIteration_mem_carrier (value (gapStepGraph G)) empty_mem_omega
    (fun _ hx => function_value_mem hstep hx) hn

private theorem gapCut_step {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {n : V} (hn : n ∈ˢ (omega : V)) :
    gapCut G n ∈ˢ gapCut G (vsucc n) ∧
      ∀ x, x ∈ˢ gapCut G n → G x ∈ˢ gapCut G (vsucc n) := by
  have h := gapStep_spec hG (gapCut_mem hG hn)
  have hnext : gapCut G (vsucc n) = gapStep G (gapCut G n) :=
    (omegaIteration_succ _ _ hn).trans (value_boundedGraph (gapCut_mem hG hn) h.1)
  rw [hnext]
  exact h.2

private theorem gapCut_mono {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {n m : V}
    (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) (hnm : n ⊆ˢ m) :
    gapCut G n ⊆ˢ gapCut G m :=
  omegaSequence_rel_of_succ Subset.refl Subset.trans
    (fun _ h => (ordinal_natural (gapCut_mem hG (vsucc_mem_omega h))).subset_of_mem
      (gapCut_step hG h).1) hn hm hnm

private theorem gapCut_extensive {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {n : V} (hn : n ∈ˢ (omega : V)) :
    n ⊆ˢ gapCut G n := by
  refine natural_induction (fun n => n ⊆ˢ gapCut G n) (empty_subset _) ?_ hn
  intro m hm ih
  have hM := ordinal_natural (gapCut_mem hG (vsucc_mem_omega hm))
  apply hM.succ_subset_iff.mpr
  rcases ((ordinal_natural hm).subset_iff (ordinal_natural (gapCut_mem hG hm))).mp ih with he | h
  · have hstep := (gapCut_step hG hm).1
    rwa [← he] at hstep
  · exact hM.transitive _ _ (gapCut_step hG hm).1 h

/-- **Source:** Jech, Chapter 9, finite-interval construction preceding (9.2), pp.108–109.
**Statement:** The gap sequence is an internal omega-to-omega function whenever G sends naturals to naturals.
**Proof:** Every recursive value is a natural, and omega iteration supplies the exact domain.
**Formalization:** The sequence is a set function obtained from the internal least-cutpoint graph. -/
theorem naturalGapSequence_function {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) :
    IsFunctionFrom (naturalGapSequence G) omega omega := by
  have hseq := omegaIteration_sequence (value (gapStepGraph G)) (empty : V)
  refine ⟨hseq.2.1, hseq.2.2, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_ran.mp hx
  rw [← value_eq_of_pair hseq.2.1 hn]
  exact gapCut_mem hG (hseq.2.2 ▸ mem_dom.mpr ⟨x, hn⟩)

/-- **Source:** Jech, Chapter 9, cutpoint inequalities in the proof of (9.2), pp.108–109.
**Statement:** Consecutive cutpoints strictly increase, and the next one bounds every G-value below the earlier cutpoint.
**Proof:** The successor equation evaluates the least-next-cutpoint graph.
**Formalization:** The indices and inequalities are given by the internal natural ordinals. -/
theorem naturalGapSequence_step_internal {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (naturalGapSequence G) n ∈ˢ value (naturalGapSequence G) (vsucc n) ∧
      ∀ x, x ∈ˢ value (naturalGapSequence G) n →
        G x ∈ˢ value (naturalGapSequence G) (vsucc n) :=
  gapCut_step hG hn

/-- **Source:** Jech, Chapter 9, cutpoint inequalities in the proof of (9.2), pp.108–109.
**Statement:** The cutpoint inequalities also hold at indices supplied by numerals.
**Proof:** Apply the internal successor law to the given numeral.
**Formalization:** This numeral formulation is a compatibility corollary. -/
theorem naturalGapSequence_step {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) (n : Nat) :
    value (naturalGapSequence G) (vnat n) ∈ˢ value (naturalGapSequence G) (vnat (n + 1)) ∧
      ∀ x, x ∈ˢ value (naturalGapSequence G) (vnat n) →
        G x ∈ˢ value (naturalGapSequence G) (vnat (n + 1)) :=
  naturalGapSequence_step_internal hG (vnat_mem_omega n)

private noncomputable def gapLabel (G : V → V) (x : V) : V :=
  ordinalLeast omega (fun n => x ∈ˢ gapCut G (vsucc n))

private theorem gapLabel_spec {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {x : V} (hx : x ∈ˢ (omega : V)) :
    gapLabel G x ∈ˢ (omega : V) ∧ x ∈ˢ gapCut G (vsucc (gapLabel G x)) := by
  have hex : ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ gapCut G (vsucc n) :=
    ⟨x, hx, gapCut_extensive hG (vsucc_mem_omega hx) x (self_mem_vsucc x)⟩
  exact (ordinalLeast_spec ordinal_omega _ hex).imp_right And.left

private theorem gapLabel_lower {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {x : V} (hx : x ∈ˢ (omega : V)) :
    gapCut G (gapLabel G x) ⊆ˢ x := by
  classical
  have hL := gapLabel_spec hG hx
  have hnot : ¬ x ∈ˢ gapCut G (gapLabel G x) := by
    intro hbad
    by_cases hzero : gapLabel G x = empty
    · rw [hzero, gapCut_zero] at hbad
      exact not_mem_empty x hbad
    · obtain ⟨n, hn, he⟩ := natural_is_successor hL.1 hzero
      have hbound : gapLabel G x ⊆ˢ n := ordinalLeast_subset ordinal_omega _ hn (he ▸ hbad)
      exact (ordinal_natural hn).not_mem_self (hbound n (he.symm ▸ self_mem_vsucc n))
  rcases (ordinal_natural hx).trichotomy (ordinal_natural (gapCut_mem hG hL.1)) with hm | he | hm
  · exact (hnot hm).elim
  · exact he ▸ Subset.refl x
  · exact (ordinal_natural hx).subset_of_mem hm

private theorem gapLabel_mono {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {x y : V}
    (hy : y ∈ˢ (omega : V)) (hxy : x ∈ˢ y) : gapLabel G x ⊆ˢ gapLabel G y := by
  have hyL := gapLabel_spec hG hy
  apply ordinalLeast_subset ordinal_omega _ hyL.1
  exact (ordinal_natural (gapCut_mem hG (vsucc_mem_omega hyL.1))).transitive y x hyL.2 hxy

/-- **Source:** Jech, Chapter 9, the thinning mechanism in the proof of (9.2), pp.108–109.
**Statement:** A Ramsey ultrafilter has a large subset whose every later point exceeds any prescribed natural bound assigned to an earlier point.
**Proof:** Select injectively among finite cutpoint intervals, then retain a large parity class of interval labels so two occupied intervals are separated by a full gap.
**Formalization:** The labeling and parity maps are actual graphs, all output sets are internal, and the bound assignment is represented by its bounded graph when used.
**Axiom note:** Canonical least cutpoints and least labels avoid any additional countable Choice assumption. -/
theorem ramsey_sparse_set {D : V} (hD : IsRamseyUltrafilterOn D omega)
    (G : V → V) (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) :
    ∃ H, H ∈ˢ D ∧ ∀ x, x ∈ˢ H → ∀ y, y ∈ˢ H → x ∈ˢ y → G x ∈ˢ y := by
  classical
  let L := gapLabel G
  let f := boundedGraph omega omega L
  have hLmem (x : V) (hx : x ∈ˢ (omega : V)) : L x ∈ˢ (omega : V) :=
    (gapLabel_spec hG hx).1
  have hf : IsFunctionFrom f omega omega := boundedGraph_isFunctionFrom hLmem
  have hv (x : V) (hx : x ∈ˢ (omega : V)) : value f x = L x :=
    value_boundedGraph hx (hLmem x hx)
  obtain ⟨Z, hZ, hc⟩ := hD.selective_functions f hf
  have hinj : ∀ x y, x ∈ˢ Z → y ∈ˢ Z → L x = L y → x = y := by
    rcases hc with ⟨a, hc⟩ | hi
    · obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr (hD.member_ne_empty hZ)
      have ha : a ∈ˢ (omega : V) := hc z hz ▸ function_value_mem hf (hD.mem_subset hZ z hz)
      have hsmall : Z ⊆ˢ gapCut G (vsucc a) := by
        intro x hx
        have he := hc x hx
        rw [hv x (hD.mem_subset hZ x hx)] at he
        have hb := (gapLabel_spec hG (hD.mem_subset hZ x hx)).2
        change x ∈ˢ gapCut G (vsucc (L x)) at hb
        exact he ▸ hb
      exact ((hD.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hD.nonprincipal) Z hZ
        (finiteSet_subset (natural_finiteSet (gapCut_mem hG (vsucc_mem_omega ha))) hsmall)).elim
    · intro x y hx hy he
      apply hi x y hx hy
      rw [hv x (hD.mem_subset hZ x hx), hv y (hD.mem_subset hZ y hy), he]
  let colors := vsucc (vsucc (empty : V))
  let p := boundedGraph Z colors (fun x => value omegaParity (L x))
  have hPmem (x : V) (hx : x ∈ˢ Z) : value omegaParity (L x) ∈ˢ colors :=
    function_value_mem omegaParity_isFunctionFrom (hLmem x (hD.mem_subset hZ x hx))
  have hp : IsFunctionFrom p Z colors := boundedGraph_isFunctionFrom hPmem
  have hpv (x : V) (hx : x ∈ˢ Z) : value p x = value omegaParity (L x) :=
    value_boundedGraph hx (hPmem x hx)
  obtain ⟨c, _hc, hHD⟩ := ultrafilter_finite_fibre hD.toIsUltrafilterOn hZ hp
    (natural_finiteSet (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))
  let H := sep Z (fun x => value p x = c)
  refine ⟨H, hHD, ?_⟩
  intro x hx y hy hxy
  have hxZ := (mem_sep.mp hx).1
  have hyZ := (mem_sep.mp hy).1
  have hxω := hD.mem_subset hZ x hxZ
  have hyω := hD.mem_subset hZ y hyZ
  have hLx := gapLabel_spec hG hxω
  have hLy := gapLabel_spec hG hyω
  have hLne : L x ≠ L y := by
    intro he
    exact (ordinal_natural hyω).not_mem_self ((hinj x y hxZ hyZ he) ▸ hxy)
  have hLlt : L x ∈ˢ L y := (ordinal_natural hLx.1).mem_of_subset_of_ne
    (ordinal_natural hLy.1) (gapLabel_mono hG hyω hxy) hLne
  have hpar : value omegaParity (L x) = value omegaParity (L y) :=
    (hpv x hxZ).symm.trans ((mem_sep.mp hx).2.trans ((mem_sep.mp hy).2.symm.trans (hpv y hyZ)))
  have hgap := omegaParity_same_separated hLx.1 hLy.1 hLlt hpar
  have hi := vsucc_mem_omega hLx.1
  have hGx := (gapCut_step hG hi).2 x hLx.2
  exact gapLabel_lower hG hyω (G x) (gapCut_mono hG (vsucc_mem_omega hi) hLy.1 hgap (G x) hGx)

end Jech.Chapter09
