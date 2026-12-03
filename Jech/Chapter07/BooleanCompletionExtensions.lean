import Jech.Chapter07.RegularBooleanEmbeddings
import Jech.Chapter07.BooleanSikorski

/-!
# Extending regular inclusions to completions

## Exercise 7.31

**Statement.** If $A$ is a regular subalgebra of a Boolean
algebra $B$, then the inclusion of $A$ into $B$ extends
uniquely to a complete embedding of the completion of $A$
into the completion of $B$.

The statement is independent of how the two completions
are presented. We therefore use arbitrary completion
graphs $f:A\to C$ and $g:B\to D$, and require the extension
$H:C\to D$ to satisfy

$$H(f(a))=g(a)\qquad(a\in A).$$

Existence of an ordinary homomorphism extension follows from
Sikorski's theorem. To apply it literally, first identify $A$
with the actual subalgebra $\operatorname{ran}f$ of $C$.
The graph $g\circ f^{-1}$, restricted through the old
inclusion, is the homomorphism on that subalgebra. The target
$D$ is complete, as Sikorski requires.

There are two further obligations. The extension must be
injective, and it must preserve all suprema and infima.
Density of the old algebra proves the first. Regularity,
through the preceding partition criterion, proves the second.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.31: existence and completeness</summary>

It is useful to prove a slightly more general fact. Suppose
$f:A\to C$ is a completion and $q:A\to D$ is a complete
embedding into a complete algebra. Sikorski extends the
homomorphism $q\circ f^{-1}$ on the range of $f$ to a
homomorphism $H:C\to D$.

A positive $c\in C$ has a positive old refinement $f(a)$.
If $H(c)=0$, monotonicity forces $H(f(a))=q(a)=0$,
contradicting injectivity of $q$. Thus only zero maps to
zero, and the directed-difference test proves injectivity
of the whole graph.

For completeness, take a family $X\subseteq C$ with
$\sup X=1$. The old elements whose images refine a member
of $X$ form a dense family $U$ in $A$. To see this, start
with a positive old element, refine its image by a positive
element below some member of $X$, then refine once more by
a positive old image. Both refinements are individual
existential witnesses; they require no new choice function.

The dense family $U$ has supremum one in $A$. Completeness
of $q$ makes the image of $U$ have supremum one in $D$.
Any upper bound for $H[X]$ bounds $q[U]$ as well, because
$H$ extends $q$ on old elements. Therefore $H[X]$ has
supremum one. The unit-supremum criterion proves that $H$
is complete.

For the exercise, take $q$ to be the old inclusion followed
by $g$. The regular inclusion is complete by the partition
criterion, and the completion embedding $g$ preserves all
old bounds by density. Their composite is thus the required
complete embedding.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {A B b0 b1 C c0 c1 D d0 d1 : V}
variable {bj bm cj cm dj dm : V → V → V} {bn cn dn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}
variable {hD : IsBooleanAlgebraOn D d0 d1 dj dm dn}

/-- **Source:** Jech, Chapter 7, completeness of the extension in Exercise 7.31, p.88.
**Statement:** A homomorphism on a completion extending a complete old homomorphism is itself complete.
**Proof:** Pull back the dense family of positive refinements of a unit-sum family to the old algebra; its image still has supremum one and lies below the proposed extension image.
**Formalization:** Constructs the actual separated old refinement family and uses only individual density witnesses.
**Axiom note:** This preservation step needs no internal AC; existence of an extension is treated separately. -/
theorem IsBooleanCompletion.extension_complete {f g H : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsCompleteBooleanHomomorphism hB hD g)
    (hH : IsBooleanHomomorphism hC hD H)
    (hext : ∀ a, a ∈ˢ B → value H (value f a) = value g a) :
    IsCompleteBooleanHomomorphism hC hD H := by
  apply hH.complete_of_unit_suprema
  intro F hF
  let U := sep B (fun a => ∃ x, x ∈ˢ F ∧ BooleanLE c0 cm cn (value f a) x)
  have hU : IsDenseBooleanSubset hB U := by
    refine ⟨sep_subset, ?_⟩
    intro b hb hbne
    have hfb := function_value_mem hf.embedding.1.function hb
    obtain ⟨d, hd, hdne, hdfb⟩ := hF.downward_dense.2 _ hfb (hf.embedding.value_ne_zero hb hbne)
    have hdC := hF.downward_dense.1 d hd
    obtain ⟨q, hq, hqne, hqd⟩ := hf.dense.2 d hdC hdne
    obtain ⟨a, haq⟩ := mem_ran.mp hq
    have ha : a ∈ˢ B := hf.embedding.1.function.2.1 ▸ mem_dom.mpr ⟨q, haq⟩
    have he : value f a = q := value_eq_of_pair hf.embedding.1.function.1 haq
    have hfa := function_value_mem hf.embedding.1.function ha
    have hane : a ≠ b0 := by
      intro hz
      apply hqne
      rw [← he, hz, hf.embedding.1.map_zero]
    have hfad : BooleanLE c0 cm cn (value f a) d := he.symm ▸ hqd
    obtain ⟨_, x, hx, hdx⟩ := mem_sep.mp hd
    refine ⟨a, mem_sep.mpr ⟨ha, x, hx, hC.le_trans hfa hdC (hF.1 x hx) hfad hdx⟩, hane, ?_⟩
    exact (hf.embedding.order_iff ha hb).mpr (hC.le_trans hfa hdC hfb hfad hdfb)
  have hUsup : IsBooleanSupremum hB U b1 := by
    refine ⟨hU.1, hB.one_mem, fun a ha => hB.le_one (hU.1 a ha), ?_⟩
    intro a ha hu
    exact hU.order_detect hB.one_mem ha (fun b hb _ => hu b hb)
  have hgU := hg.map_supremum hUsup
  rw [hg.map_one] at hgU
  refine ⟨?_, hD.one_mem, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hH.function (hF.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hD.le_one (function_value_mem hH.function (hF.1 x hx))
  · intro t ht hu
    apply hgU.2.2.2 t ht
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    obtain ⟨haB, x, hx, hfax⟩ := mem_sep.mp ha
    rw [← hext a haB]
    exact hD.le_trans (function_value_mem hH.function (function_value_mem hf.embedding.1.function haB))
      (function_value_mem hH.function (hF.1 x hx)) ht
      (hH.monotone (function_value_mem hf.embedding.1.function haB) (hF.1 x hx) hfax)
      (hu _ (mem_image.mpr ⟨x, hx, rfl⟩))

/-- **Source:** Jech, Chapter 7, injectivity of the extension in Exercise 7.31, p.88.
**Statement:** A homomorphism on a completion extending an embedding of the old algebra is injective.
**Proof:** A positive kernel element has a positive old refinement by density, contradicting injectivity on the old algebra; zero reflection gives graph injectivity.
**Formalization:** Uses an actual range member and its graph preimage, with no simultaneous representative selection. -/
theorem IsBooleanCompletion.extension_injective {f g H : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanEmbedding hB hD g)
    (hH : IsBooleanHomomorphism hC hD H)
    (hext : ∀ a, a ∈ˢ B → value H (value f a) = value g a) : IsInjective H := by
  apply hH.injective_of_zero_reflecting
  intro c hc hz
  apply Classical.byContradiction
  intro hcne
  obtain ⟨q, hq, hqne, hqc⟩ := hf.dense.2 c hc hcne
  obtain ⟨a, haq⟩ := mem_ran.mp hq
  have ha : a ∈ˢ B := hf.embedding.1.function.2.1 ▸ mem_dom.mpr ⟨q, haq⟩
  have he : value f a = q := value_eq_of_pair hf.embedding.1.function.1 haq
  have hane : a ≠ b0 := by
    intro hzero
    apply hqne
    rw [← he, hzero, hf.embedding.1.map_zero]
  have hh := hH.monotone (function_value_mem hf.embedding.1.function ha) hc (he.symm ▸ hqc)
  rw [hz, hext a ha] at hh
  exact hg.value_ne_zero ha hane ((hD.le_zero_iff (function_value_mem hg.1.function ha)).mp hh)

/-!
## The extension has no freedom on new elements

Every completion point is the supremum of the old points
below it. A complete extension must therefore obey the
same lower-family formula as the comparison map between
two completions:

$$H(c)=\sup\{q(a):a\in A,\ f(a)\le c\}.$$

The target image of $A$ need not be dense in the whole
target completion. That density was needed for surjectivity
in Lemma 7.12, but the displayed formula still determines
the extension uniquely.

<details class="proof" markdown="1">
<summary>Proof of uniqueness</summary>

Reconstruct $c$ as the supremum of the actual image of
its old lower family. A complete extension carries this
supremum to the image supremum. On every old point its
value is already prescribed by $q$, so that family is
exactly the one in the displayed formula. Uniqueness of
suprema determines $H(c)$. Two extensions thus agree on
every point of their common carrier, and function
extensionality identifies their internal graphs.

</details>
-/

/-- **Source:** Jech, Chapter 7, uniqueness in Exercise 7.31 and formula (7.23), pp.82,88.
**Statement:** Every complete extension across a completion has the canonical old-lower-family value.
**Proof:** Preserve the completion's dense reconstruction supremum and replace each old image value by its prescribed extension value.
**Formalization:** Reuses the actual transfer assignment without assuming the target old image is dense. -/
theorem IsBooleanCompletion.extension_value {f g H c : V}
    (hf : IsBooleanCompletion hB hC f) (hH : IsCompleteBooleanHomomorphism hC hD H)
    (hext : ∀ a, a ∈ˢ B → value H (value f a) = value g a) (hc : c ∈ˢ C) :
    value H c = completionTransfer hB hC hD f g c := by
  have hs := hH.map_supremum (hf.supremum_below hc)
  have he : image (value H) (image (value f) (booleanBelowDomain hB hC f c)) =
      image (value g) (booleanBelowDomain hB hC f c) := by
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨a, ha, hext a (mem_sep.mp ha).1⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨value f a, mem_image.mpr ⟨a, ha, rfl⟩,
        (hext a (mem_sep.mp ha).1).symm⟩
  rw [he] at hs
  exact hs.sum_eq.symm

/-- **Source:** Jech, Chapter 7, uniqueness of the complete extension in Exercise 7.31, p.88.
**Statement:** Two complete homomorphisms on a completion agreeing with the same old graph are equal.
**Proof:** Their values both satisfy the canonical lower-family formula; apply internal function extensionality.
**Formalization:** Concludes equality of the graph sets, with no target-density or surjectivity assumption. -/
theorem IsBooleanCompletion.extension_unique {f g H K : V}
    (hf : IsBooleanCompletion hB hC f)
    (hH : IsCompleteBooleanHomomorphism hC hD H) (hK : IsCompleteBooleanHomomorphism hC hD K)
    (hHext : ∀ a, a ∈ˢ B → value H (value f a) = value g a)
    (hKext : ∀ a, a ∈ˢ B → value K (value f a) = value g a) : K = H := by
  apply function_ext hK.function.1 hH.function.1 (hK.function.2.1.trans hH.function.2.1.symm)
  intro c hc
  have hcC : c ∈ˢ C := hK.function.2.1 ▸ hc
  exact (hf.extension_value hK hKext hcC).trans (hf.extension_value hH hHext hcC).symm

/-- **Source:** Jech, Chapter 7, Sikorski construction underlying Exercise 7.31, p.88.
**Statement:** Under AC a complete embedding of an algebra into a complete target extends uniquely to a complete embedding of any completion of the source.
**Proof:** Transport the old map to the actual range subalgebra, apply Sikorski, and use the proved dense injectivity, completeness and uniqueness lemmas.
**Formalization:** Produces the internal extension graph, its exact old value equations, and uniqueness among all complete embedding graphs.
**Axiom note:** AC is explicit only in the Sikorski existence step; all subsequent extension properties were proved without it. -/
theorem complete_boolean_embedding_extension (hAC : AxiomOfChoice V) {f g : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsCompleteBooleanEmbedding hB hD g)
    (hd : IsCompleteBooleanAlgebra hD) :
    ∃ H, IsCompleteBooleanEmbedding hC hD H ∧
      (∀ a, a ∈ˢ B → value H (value f a) = value g a) ∧
      ∀ K, IsCompleteBooleanEmbedding hC hD K →
        (∀ a, a ∈ˢ B → value K (value f a) = value g a) → K = H := by
  have hi := hf.embedding.toRange.inverse
  have hp := hg.1.toIsBooleanHomomorphism.compose hi.1
  obtain ⟨H, hH, hsub⟩ := sikorski_extension (hB := hC) (hC := hD) hAC hf.embedding.1.range_subalgebra hp hd
  have hext : ∀ a, a ∈ˢ B → value H (value f a) = value g a := by
    intro a ha
    have haf : value f a ∈ˢ ran f := value_mem_ran hf.embedding.1.function.1
      (hf.embedding.1.function.2.1.symm ▸ ha)
    have hval := (function_subset_iff hp.function.1 hH.function.1).mp hsub
    rw [← hval.2 _ (hp.function.2.1.symm ▸ haf)]
    rw [value_compose_from hg.1.function hi.1.function haf, bijection_inverse_value hf.embedding.toRange.2 ha]
  have hcomplete := hf.extension_complete hg.1 hH hext
  have hinj := hf.extension_injective ⟨hg.1.toIsBooleanHomomorphism, hg.2⟩ hH hext
  refine ⟨H, ⟨hcomplete, hinj⟩, hext, ?_⟩
  intro K hK hKext
  exact hf.extension_unique hcomplete hK.1 hext hKext

/-- **Source:** Jech, Chapter 7, Exercise 7.31, p.88.
**Statement:** Under AC a regular subalgebra inclusion extends uniquely to a complete embedding between any supplied completions of the two algebras.
**Proof:** Compose its proved complete inclusion with the larger completion embedding, then apply the general complete-embedding extension theorem.
**Formalization:** Uses arbitrary actual completion graphs and proves the exact commuting value condition and graph-level uniqueness.
**Axiom note:** AC is explicit for regularity's maximal-partition criterion and Sikorski's extension theorem. -/
theorem exercise_7_31 (hAC : AxiomOfChoice V) (hA : IsRegularBooleanSubalgebra hB A)
    {f g : V} (hf : IsBooleanCompletion (hA.subalgebra.booleanAlgebra hB) hC f)
    (hg : IsBooleanCompletion hB hD g) :
    ∃ H, IsCompleteBooleanEmbedding hC hD H ∧
      (∀ a, a ∈ˢ A → value H (value f a) = value g a) ∧
      ∀ K, IsCompleteBooleanEmbedding hC hD K →
        (∀ a, a ∈ˢ A → value K (value f a) = value g a) → K = H := by
  have hgcomplete : IsCompleteBooleanEmbedding hB hD g := ⟨hg.complete_homomorphism, hg.embedding.2⟩
  have hinc := hA.inclusion_complete hAC
  have hq := hgcomplete.compose hinc
  obtain ⟨H, hH, hext, huniq⟩ := complete_boolean_embedding_extension hAC hf hq hg.complete
  have hval : ∀ a, a ∈ˢ A → value (compose g (identityOrderMap A)) a = value g a := by
    intro a ha
    rw [value_compose_from hg.embedding.1.function hinc.1.function ha, value_identityOrderMap ha]
  refine ⟨H, hH, fun a ha => (hext a ha).trans (hval a ha), ?_⟩
  intro K hK hKext
  exact huniq K hK (fun a ha => (hKext a ha).trans (hval a ha).symm)

end Jech.Chapter07

