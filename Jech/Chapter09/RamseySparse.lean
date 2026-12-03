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
Ramsey-ultrafilter property and finite-union primeness. No countable
Choice principle is used. Natural-number indices below merely name the
canonical finite ordinals; the cut sequence, label function, and retained
sets have actual internal graph or Separation representations.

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

private noncomputable def gapCut (G : V → V) : Nat → V
  | 0 => empty
  | n + 1 => gapStep G (gapCut G n)

private theorem gapCut_mem {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) (n : Nat) :
    gapCut G n ∈ˢ (omega : V) := by
  induction n with
  | zero => exact empty_mem_omega
  | succ n ih => exact (gapStep_spec hG ih).1

private theorem gapCut_step {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) (n : Nat) :
    gapCut G n ∈ˢ gapCut G (n + 1) ∧
      ∀ x, x ∈ˢ gapCut G n → G x ∈ˢ gapCut G (n + 1) :=
  (gapStep_spec hG (gapCut_mem hG n)).2

private theorem gapCut_mono {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {n m : Nat} (hnm : n ≤ m) :
    gapCut G n ⊆ˢ gapCut G m := by
  induction m generalizing n with
  | zero =>
    have he : n = 0 := by omega
    subst n
    exact Subset.refl _
  | succ m ih =>
    by_cases he : n = m + 1
    · exact he ▸ Subset.refl _
    · have hnm' : n ≤ m := by omega
      exact Subset.trans (ih hnm')
        ((ordinal_natural (gapCut_mem hG (m + 1))).subset_of_mem (gapCut_step hG m).1)

private theorem gapCut_extensive {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) (n : Nat) :
    (vnat n : V) ⊆ˢ gapCut G n := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    apply (ordinal_natural (gapCut_mem hG (n + 1))).succ_subset_iff.mpr
    rcases ((ordinal_natural (vnat_mem_omega n)).subset_iff
      (ordinal_natural (gapCut_mem hG n))).mp ih with he | hm
    · exact he.symm ▸ (gapCut_step hG n).1
    · exact (ordinal_natural (gapCut_mem hG (n + 1))).transitive _ _ (gapCut_step hG n).1 hm

/-- **Source:** Jech, Chapter 9, finite-interval thinning used in the proof of (9.2), pp.108–109.
**Definition:** The natural gap sequence is the internal graph of recursively chosen least cutpoints bounding the earlier finite values of G.
**Rationale:** Finite intervals between these cutpoints allow an exact selective thinning with controlled gaps.
**Formalization:** Natural index decoding only names the unique finite ordinal; Replacement produces the actual omega-domain graph. -/
noncomputable def naturalGapSequence (G : V → V) : V :=
  graph omega (fun n => gapCut G (naturalValue n))

/-- **Source:** Jech, Chapter 9, finite-interval construction preceding (9.2), pp.108–109.
**Statement:** The gap sequence is an internal omega-to-omega function whenever G sends naturals to naturals.
**Proof:** Natural induction verifies each least-cutpoint specification, then graph typing supplies the exact domain.
**Formalization:** No external sequence is substituted for the internal set function. -/
theorem naturalGapSequence_function {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) :
    IsFunctionFrom (naturalGapSequence G) omega omega :=
  graph_isFunctionFrom (fun n _ => gapCut_mem hG (naturalValue n))

/-- **Source:** Jech, Chapter 9, cutpoint inequalities in the proof of (9.2), pp.108–109.
**Statement:** Consecutive cutpoints strictly increase, and the next one bounds every G-value below the earlier cutpoint.
**Proof:** Evaluate the two graph positions and use the least-next-cutpoint specification.
**Formalization:** The displayed numeral indices are actual members of omega and the inequalities are internal membership. -/
theorem naturalGapSequence_step {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) (n : Nat) :
    value (naturalGapSequence G) (vnat n) ∈ˢ value (naturalGapSequence G) (vnat (n + 1)) ∧
      ∀ x, x ∈ˢ value (naturalGapSequence G) (vnat n) →
        G x ∈ˢ value (naturalGapSequence G) (vnat (n + 1)) := by
  unfold naturalGapSequence
  rw [value_graph_on _ _ (vnat_mem_omega n), value_graph_on _ _ (vnat_mem_omega (n + 1)),
    naturalValue_vnat, naturalValue_vnat]
  exact gapCut_step hG n

private noncomputable def gapLabel (G : V → V) (x : V) : V :=
  ordinalLeast omega (fun n => x ∈ˢ gapCut G (naturalValue n + 1))

private theorem gapLabel_spec {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {x : V} (hx : x ∈ˢ (omega : V)) :
    gapLabel G x ∈ˢ (omega : V) ∧ x ∈ˢ gapCut G (naturalValue (gapLabel G x) + 1) := by
  have hex : ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ gapCut G (naturalValue n + 1) := by
    refine ⟨vnat (naturalValue x), vnat_mem_omega _, ?_⟩
    rw [naturalValue_vnat]
    apply gapCut_extensive hG (naturalValue x + 1) x
    rw [← vnat_naturalValue hx]
    rw [naturalValue_vnat]
    exact vnat_mem_vnat_of_lt (Nat.lt_succ_self _)
  exact (ordinalLeast_spec ordinal_omega _ hex).imp_right And.left

private theorem gapLabel_lower {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {x : V} (hx : x ∈ˢ (omega : V)) :
    gapCut G (naturalValue (gapLabel G x)) ⊆ˢ x := by
  have hL := gapLabel_spec hG hx
  have hnot : ¬ x ∈ˢ gapCut G (naturalValue (gapLabel G x)) := by
    intro hbad
    cases hn : naturalValue (gapLabel G x) with
    | zero =>
      rw [hn] at hbad
      exact not_mem_empty x hbad
    | succ n =>
      have hbound : gapLabel G x ⊆ˢ (vnat n : V) := by
        apply ordinalLeast_subset ordinal_omega _ (vnat_mem_omega n)
        simpa only [naturalValue_vnat, hn] using hbad
      have hdecode := vnat_naturalValue hL.1
      rw [hn] at hdecode
      have hm : (vnat n : V) ∈ˢ gapLabel G x :=
        hdecode ▸ vnat_mem_vnat_of_lt (Nat.lt_succ_self n)
      exact (ordinal_natural (vnat_mem_omega n)).not_mem_self (hbound _ hm)
  rcases (ordinal_natural hx).trichotomy
    (ordinal_natural (gapCut_mem hG (naturalValue (gapLabel G x)))) with hm | he | hm
  · exact (hnot hm).elim
  · exact he ▸ Subset.refl x
  · exact (ordinal_natural hx).subset_of_mem hm

private theorem gapLabel_mono {G : V → V}
    (hG : ∀ x, x ∈ˢ (omega : V) → G x ∈ˢ omega) {x y : V}
    (hy : y ∈ˢ (omega : V)) (hxy : x ∈ˢ y) : gapLabel G x ⊆ˢ gapLabel G y := by
  have hyL := gapLabel_spec hG hy
  apply ordinalLeast_subset ordinal_omega _ hyL.1
  exact (ordinal_natural (gapCut_mem hG (naturalValue (gapLabel G y) + 1))).transitive
    y x hyL.2 hxy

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
  let f := graph omega L
  have hf : IsFunctionFrom f omega omega := graph_isFunctionFrom (fun x hx => (gapLabel_spec hG hx).1)
  have hv (x : V) (hx : x ∈ˢ (omega : V)) : value f x = L x := value_graph_on _ _ hx
  obtain ⟨Z, hZ, hc⟩ := hD.selective_functions f hf
  have hinj : ∀ x y, x ∈ˢ Z → y ∈ˢ Z → L x = L y → x = y := by
    rcases hc with ⟨a, hc⟩ | hi
    · have hsmall : Z ⊆ˢ gapCut G (naturalValue a + 1) := by
        intro x hx
        have he := hc x hx
        rw [hv x (hD.mem_subset hZ x hx)] at he
        have hb := (gapLabel_spec hG (hD.mem_subset hZ x hx)).2
        change x ∈ˢ gapCut G (naturalValue (L x) + 1) at hb
        exact he ▸ hb
      exact ((hD.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hD.nonprincipal) Z hZ
        (finiteSet_subset (natural_finiteSet (gapCut_mem hG (naturalValue a + 1))) hsmall)).elim
    · intro x y hx hy he
      apply hi x y hx hy
      rw [hv x (hD.mem_subset hZ x hx), hv y (hD.mem_subset hZ y hy), he]
  let p := graph Z (fun x => (vnat (naturalValue (L x) % 2) : V))
  have hp : IsFunctionFrom p Z (vnat 2) := graph_isFunctionFrom
    (fun _ _ => vnat_mem_vnat_of_lt (Nat.mod_lt _ (by decide)))
  obtain ⟨c, _hc, hHD⟩ := ultrafilter_finite_fibre hD.toIsUltrafilterOn hZ hp
    (natural_finiteSet (vnat_mem_omega 2))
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
  have hidx : naturalValue (L x) < naturalValue (L y) := by
    apply (finiteOrdinal_mem_iff (V := V)).mp
    rwa [vnat_naturalValue hLx.1, vnat_naturalValue hLy.1]
  have hpar : naturalValue (L x) % 2 = naturalValue (L y) % 2 := by
    have he := (mem_sep.mp hx).2.trans (mem_sep.mp hy).2.symm
    change value (graph Z _) x = value (graph Z _) y at he
    rw [value_graph_on _ _ hxZ, value_graph_on _ _ hyZ] at he
    exact finiteOrdinal_eq_iff.mp he
  have hgap : naturalValue (L x) + 2 ≤ naturalValue (L y) := by omega
  have hGx := (gapCut_step hG (naturalValue (L x) + 1)).2 x hLx.2
  exact gapLabel_lower hG hyω (G x) (gapCut_mono hG hgap (G x) hGx)

end Jech.Chapter09
