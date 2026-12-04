import Jech.Chapter09.RamseyDiagonal

/-!
# The partition characterization of Ramsey ultrafilters

## Lemma 9.2: the full equivalence

**Statement.** Let $D$ be a nonprincipal ultrafilter on $\omega$.
Then $D$ is Ramsey if and only if, for every $n,k\in\omega$, every
coloring $f:[\omega]^n\to k$ has a homogeneous member of $D$.

The pair case explains the terminology: a Ramsey ultrafilter can make
every finite coloring of pairs homogeneous while keeping the point set
large. The theorem says that the same definition automatically handles
all finite arities and all finite numbers of colors.

<details class="proof" markdown="1">
<summary>Proof of the Ramsey-to-partition implication</summary>

Induct on the arity. The zero case is automatic because the only
zero-element configuration is the empty set.

Suppose the result holds at arity $n$ and consider an $(n+1)$-coloring.
For each $a\in\omega$, color $n$-sets by adjoining $a$. On sets already
containing $a$, use an arbitrary fixed color to make this a total
$n$-coloring. The induction hypothesis gives a large homogeneous set.
Remove its finitely many points at or below $a$; it remains large, and
now adjoining $a$ always gives a genuine $(n+1)$-set. Thus we obtain
$H_a\in D$ and a color $c_a$ such that

$$X\in[H_a]^n\quad\Longrightarrow\quad f(X\cup\{a\})=c_a.$$

Choose the $H_a$ simultaneously from the bounded carrier
$\mathcal P(\omega)$, using the explicitly stated Choice principle.
Choose each $c_a$ canonically as the least suitable color. A finite fibre
argument gives a large set $A$ on which all the $c_a$ equal one color $c$.

Apply the pairwise diagonal property to the sequence $A\cap H_a$.
It gives $H\in D$, with $H\subseteq A$, such that $a<b$ in $H$ implies
$b\in H_a$. For an $(n+1)$-subset $X$ of $H$, let $a$ be its least
point. The remaining $n$ points lie in $H_a$, so $f(X)=c_a=c$.

The stronger diagonal form avoids writing the intermediate finite
intersections $A\cap H_0\cap\cdots\cap H_n$ used in the book; it proves
the same tail containment directly. The reverse implication was already
proved from the binary pair case and the exact-transversal characterization.

</details>

The finite-arity induction here explicitly consumes AC for simultaneous
homogeneous-set selection. The diagonal construction and the reverse
implication have already been proved without adding that hypothesis.
We do not claim that full AC is necessary for this equivalence.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem deleted_point_adjoin {X a : V} (ha : a ∈ˢ X) :
    binUnion (diff X (sing a)) (sing a) = X := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact (mem_diff.mp hx).1
    · exact (mem_sing.mp hx).symm ▸ ha
  · intro hx
    by_cases hxa : x = a
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr hxa))
    · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, fun hs => hxa (mem_sing.mp hs)⟩))

private theorem ultrafilter_arity_successor (hAC : AxiomOfChoice V) {D n k : V}
    (hD : IsRamseyUltrafilterOn D omega) (hn : n ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V))
    (ih : ∀ g, IsColoring g omega n k → ∃ H, H ∈ˢ D ∧ IsHomogeneousOn g H n)
    (f : V) (hf : IsColoring f omega (vsucc n) k) :
    ∃ H, H ∈ˢ D ∧ IsHomogeneousOn f H (vsucc n) := by
  classical
  obtain ⟨X₀, hX₀⟩ := subsetsOfSize_nonempty_of_infinite (omega_infiniteSet (V := V)) (vsucc_mem_omega hn)
  let c₀ := value f X₀
  have hc₀ : c₀ ∈ˢ k := function_value_mem hf hX₀
  let R : V → V → Prop := fun a H => H ∈ˢ D ∧
    ∃ c, c ∈ˢ k ∧ ∀ X, X ∈ˢ subsetsOfSize H n → value f (binUnion X (sing a)) = c
  have hpossible : ∀ a, a ∈ˢ (omega : V) → ∃ H, H ∈ˢ power omega ∧ R a H := by
    intro a ha
    let F : V → V := fun X => if a ∈ˢ X then c₀ else value f (binUnion X (sing a))
    let g := graph (subsetsOfSize omega n) F
    have hg : IsColoring g omega n k := by
      apply graph_isFunctionFrom
      intro X hX
      by_cases haX : a ∈ˢ X
      · exact (show F X = c₀ from ite_eq_left haX) ▸ hc₀
      · change (if a ∈ˢ X then c₀ else value f (binUnion X (sing a))) ∈ˢ k
        rw [ite_eq_right haX]
        apply function_value_mem hf
        obtain ⟨hXω, hsize⟩ := mem_subsetsOfSize.mp hX
        refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hsize hn haX⟩
        intro x hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact hXω x hx
        · exact (mem_sing.mp hx).symm ▸ ha
    obtain ⟨K, hK, hKhom⟩ := ih g hg
    let H := diff K (vsucc a)
    have hHD : H ∈ˢ D := hD.toIsUltrafilterOn.finite_removal_mem hD.nonprincipal hK
      (natural_finiteSet (vsucc_mem_omega ha))
    have hHK : H ⊆ˢ K := fun _ hx => (mem_diff.mp hx).1
    have hHω := hD.mem_subset hHD
    have hHinf := (hD.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hD.nonprincipal) H hHD
    obtain ⟨c, hck, hc⟩ := (homogeneous_iff_monochromatic hg hHω
      (subsetsOfSize_nonempty_of_infinite hHinf hn)).mp (hKhom.mono hHK)
    refine ⟨H, mem_power.mpr hHω, hHD, c, hck, ?_⟩
    intro X hX
    have haX : ¬ a ∈ˢ X := fun h => (mem_diff.mp ((mem_subsetsOfSize.mp hX).1 a h)).2
      (self_mem_vsucc a)
    have h := hc X hX
    change value (graph (subsetsOfSize omega n) F) X = c at h
    rw [value_graph_on _ _ (subsetsOfSize_mono hHω X hX)] at h
    change (if a ∈ˢ X then c₀ else value f (binUnion X (sing a))) = c at h
    rwa [ite_eq_right haX] at h
  obtain ⟨choice, _hchoiceF, hchoice⟩ := hAC.select omega (power omega) R hpossible
  let C : V → V := fun a => ordinalLeast k
    (fun c => ∀ X, X ∈ˢ subsetsOfSize (value choice a) n → value f (binUnion X (sing a)) = c)
  have hC (a : V) (ha : a ∈ˢ (omega : V)) : C a ∈ˢ k ∧
      ∀ X, X ∈ˢ subsetsOfSize (value choice a) n → value f (binUnion X (sing a)) = C a :=
    (ordinalLeast_spec (ordinal_natural hk) _ (hchoice a ha).2).imp_right And.left
  let c := graph omega C
  have hc : IsFunctionFrom c omega k := graph_isFunctionFrom (fun a ha => (hC a ha).1)
  obtain ⟨r, _hr, hAD⟩ := ultrafilter_finite_fibre hD.toIsUltrafilterOn hD.whole_mem hc
    (natural_finiteSet hk)
  let A := sep omega (fun a => value c a = r)
  let t := graph omega (fun a => inter A (value choice a))
  have ht : IsFunctionFrom t omega D := graph_isFunctionFrom
    (fun a ha => hD.inter_mem hAD (hchoice a ha).1)
  obtain ⟨H, hHD, hH0, hdiag⟩ := ramsey_diagonal_subset hD ht
  have hHω := hD.mem_subset hHD
  have hHA : H ⊆ˢ A := by
    intro x hx
    have hx0 := hH0 x hx
    change x ∈ˢ value (graph omega _) empty at hx0
    rw [value_graph_on _ _ empty_mem_omega] at hx0
    exact (mem_inter.mp hx0).1
  have htail {a b : V} (ha : a ∈ˢ H) (hb : b ∈ˢ H) (hab : a ∈ˢ b) :
      b ∈ˢ value choice a := by
    have h := hdiag a ha b hb hab
    change b ∈ˢ value (graph omega _) a at h
    rw [value_graph_on _ _ (hHω a ha)] at h
    exact (mem_inter.mp h).2
  refine ⟨H, hHD, IsMonochromaticOn.homogeneous (i := r) ?_⟩
  intro X hX
  obtain ⟨a, haX, hsize, hmin⟩ := successor_subset_minimum hHω hn hX
  have haH := (mem_subsetsOfSize.mp hX).1 a haX
  have haω := hHω a haH
  have hrest : diff X (sing a) ⊆ˢ value choice a := by
    intro b hb
    exact htail haH ((mem_subsetsOfSize.mp hX).1 b (mem_diff.mp hb).1) (hmin b hb)
  have hvalue := (hC a haω).2 _ (mem_subsetsOfSize.mpr ⟨hrest, hsize⟩)
  rw [deleted_point_adjoin haX] at hvalue
  have hcolor := (mem_sep.mp (hHA a haH)).2
  change value (graph omega C) a = r at hcolor
  rw [value_graph_on _ _ haω] at hcolor
  exact hvalue.trans hcolor

/-- **Source:** Jech, Chapter 9, forward implication of Lemma 9.2, pp.108–109.
**Statement:** A Ramsey ultrafilter has homogeneous members for every finite arity and finite number of colors.
**Proof:** Induct on the arity using bounded homogeneous-set selection, a common-color fibre, and the large diagonal subset theorem.
**Formalization:** Every selected family, coloring, and diagonal sequence is an internal graph; zero arity and an empty possible color carrier are handled by the exact function hypotheses.
**Axiom note:** The explicit Choice argument is consumed for simultaneous selection from the single bound power omega, not for the canonical diagonal construction. -/
theorem ramsey_ultrafilter_partition (hAC : AxiomOfChoice V) {D : V}
    (hD : IsRamseyUltrafilterOn D omega) : HasUltrafilterPartitionProperty D := by
  intro n hn k hk
  apply natural_induction (fun n => ∀ f, IsColoring f omega n k →
    ∃ H, H ∈ˢ D ∧ IsHomogeneousOn f H n) ?_ ?_ hn
  · intro f _
    exact ⟨omega, hD.whole_mem, homogeneous_zero f omega⟩
  · intro m hm ih
    exact ultrafilter_arity_successor hAC hD hm hk ih

/-- **Source:** Jech, Chapter 9, Lemma 9.2, pp.108–109.
**Statement:** For a nonprincipal ultrafilter on omega, the original exact-selector Ramsey property is equivalent to the full finite-color finite-arity homogeneous-member property.
**Proof:** Combine the diagonal arity induction with the same-fibre pair-coloring converse and exact transversal completion.
**Formalization:** Both sides refer to actual internal partitions or coloring graphs; this is the full source equivalence rather than only the pair case. -/
theorem ramsey_ultrafilter_iff_partition (hAC : AxiomOfChoice V) {D : V}
    (hD : IsUltrafilterOn D omega) (hnon : ¬ IsPrincipalFilterOn D omega) :
    IsRamseyUltrafilterOn D omega ↔ HasUltrafilterPartitionProperty D :=
  ⟨ramsey_ultrafilter_partition hAC, ultrafilter_partition_implies_ramsey hD hnon⟩

/-- **Source:** Jech, Chapter 9, binary pair specialization of Lemma 9.2, pp.108–109.
**Statement:** The binary pair homogeneous-member property already characterizes a nonprincipal Ramsey ultrafilter.
**Proof:** Specialize the full forward theorem, and use the proved pair converse in the other direction.
**Formalization:** The actual two-element natural ordinal is both the arity and the color carrier. -/
theorem ramsey_ultrafilter_iff_homogeneous_pairs (hAC : AxiomOfChoice V) {D : V}
    (hD : IsUltrafilterOn D omega) (hnon : ¬ IsPrincipalFilterOn D omega) :
    IsRamseyUltrafilterOn D omega ↔
      ∀ f, IsColoring f omega (vsucc (vsucc empty)) (vsucc (vsucc empty)) →
        ∃ H, H ∈ˢ D ∧ IsHomogeneousOn f H (vsucc (vsucc empty)) :=
  ⟨fun h => ramsey_ultrafilter_partition hAC h (vsucc (vsucc empty)) (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))
    (vsucc (vsucc empty)) (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)), ramsey_of_homogeneous_pairs hD hnon⟩

end Jech.Chapter09
