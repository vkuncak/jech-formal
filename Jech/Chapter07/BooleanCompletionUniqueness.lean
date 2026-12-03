import Jech.Chapter07.BooleanDenseSubsets

/-!
# Why the completion is unique

## The canonical comparison map

Suppose $f:B\to C$ and $g:B\to D$ exhibit two complete
Boolean algebras as completions of the same algebra. Every
$c\in C$ is determined by the old elements below it. There is
therefore one natural candidate for its image in $D$:

$$H(c)=\sup\{g(b):b\in B,\ f(b)\le c\}. \tag{7.23}$$

The family on the right is an actual set, and completeness of
$D$ supplies its supremum. The key point is that it has exactly
the intended old elements below it:

$$g(a)\le H(c)\quad\Longleftrightarrow\quad f(a)\le c.$$

This equivalence does more than prove that $H$ extends the old
identification. Since old elements detect comparisons, it makes
$H$ preserve and reflect order. Applying the same construction
in the other direction gives an inverse. Thus its graph is an
actual bijection, and the order criterion proves that it preserves
every Boolean operation.

<details class="proof" markdown="1">
<summary>Proof of the old-element comparison test</summary>

The reverse implication follows because $g(a)$ is one of the
summands defining $H(c)$. For the forward implication, suppose
$f(a)\not\le c$. Density gives a nonzero old element $b$
whose image lies below both $f(a)$ and $-c$. Thus $b\le a$,
so $g(b)\le g(a)\le H(c)$. On the other hand, every summand
$g(x)$ defining $H(c)$ lies below $-g(b)$: its source image
$f(x)$ lies below $c\le-f(b)$, and both embeddings preserve
and reflect this comparison. Consequently $H(c)\le-g(b)$.
This would put the nonzero element $g(b)$ below its own
complement, a contradiction.

Order preservation follows by inclusion of the defining lower
families. To reflect order, test with each old element below the
first source point and use the equivalence twice. The reverse
construction has the same old lower elements as the original
point, so density makes their composites the identity.

</details>

## Uniqueness fixes the old algebra

Lemma 7.12 is stronger than existence of an unspecified
isomorphism. There is exactly one isomorphism between the two
completions that sends $f(b)$ to $g(b)$ for every $b\in B$.
This is the precise meaning of uniqueness over the original
algebra. The proof uses the reconstruction formula and the fact
that an isomorphism preserves every existing supremum.

<details class="proof" markdown="1">
<summary>Proof of uniqueness over the original algebra</summary>

Write $c$ as the supremum of the elements $f(b)$ below it.
Any isomorphism $K:C\to D$ preserving the original algebra
maps this supremum to the supremum of the corresponding $g(b)$.
That is exactly the defining formula for $H(c)$. The two internal
function graphs have the same domain and agree at every domain
member, so they are equal. No choices of representatives or
independent isomorphisms are needed.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 D d0 d1 : V}
variable {bj bm cj cm dj dm : V → V → V} {bn cn dn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}
variable {hD : IsBooleanAlgebraOn D d0 d1 dj dm dn}

/-- **Source:** Jech, Chapter 7, equation (7.23), p.82.
**Definition:** Transfer a completion point by taking the target supremum
of images of the old elements lying below it in the first completion.
**Rationale:** Density determines a point by precisely this lower family.
**Formalization:** Uses a bounded source family, its actual image set,
and the previously verified total supremum notation. -/
noncomputable def completionTransfer
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn)
    (hD : IsBooleanAlgebraOn D d0 d1 dj dm dn) (f g c : V) : V :=
  booleanSum hD (image (value g) (booleanBelowDomain hB hC f c))

/-- **Source:** Jech, Chapter 7, existence of the sum in (7.23), p.82.
**Statement:** The transfer value has the exact supremum universal property.
**Proof:** Its defining family lies in the target, whose completeness supplies the bound.
**Formalization:** The point c may be arbitrary; the family is still bounded by B. -/
theorem completionTransfer_spec {f g : V} (_hf : IsBooleanCompletion hB hC f)
    (hg : IsBooleanCompletion hB hD g) (c : V) :
    IsBooleanSupremum hD (image (value g) (booleanBelowDomain hB hC f c))
      (completionTransfer hB hC hD f g c) := by
  apply booleanSum_spec
  apply (hg.complete _ ?_).1
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact function_value_mem hg.embedding.1.function (mem_sep.mp ha).1

/-- **Source:** Jech, Chapter 7, the comparison map has the target carrier, p.82.
**Statement:** Every transfer value belongs to the second completion.
**Proof:** A supremum is a member of its algebra.
**Formalization:** Extracts the carrier clause of the proved universal property. -/
theorem completionTransfer_mem {f g : V} (hf : IsBooleanCompletion hB hC f)
    (hg : IsBooleanCompletion hB hD g) (c : V) :
    completionTransfer hB hC hD f g c ∈ˢ D :=
  (completionTransfer_spec hf hg c).2.1

/-- **Source:** Jech, Chapter 7, determining comparison in Lemma 7.12, p.82.
**Statement:** An old target element lies below the transfer exactly when
its first-completion image lies below the original point.
**Proof:** A failed source comparison yields a positive dense separator;
it would lie below both the transfer and its own complement.
**Formalization:** Uses actual embedding graphs and the explicit lower-family supremum. -/
theorem completionTransfer_old_le_iff {f g c a : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g)
    (hc : c ∈ˢ C) (ha : a ∈ˢ B) :
    (BooleanLE d0 dm dn (value g a) (completionTransfer hB hC hD f g c) ↔
      BooleanLE c0 cm cn (value f a) c) := by
  have hfa := function_value_mem hf.embedding.1.function ha
  have hga := function_value_mem hg.embedding.1.function ha
  have ht := completionTransfer_spec hf hg c
  constructor
  · intro hgaH
    apply Classical.byContradiction
    intro hnot
    obtain ⟨b, hb, hbne, hfba, hfbnc⟩ := hf.separate_difference hfa hc hnot
    have hfb := function_value_mem hf.embedding.1.function hb
    have hgb := function_value_mem hg.embedding.1.function hb
    have hba := (hf.embedding.order_iff hb ha).mpr hfba
    have hgbH := hD.le_trans hgb hga ht.2.1
      ((hg.embedding.order_iff hb ha).mp hba) hgaH
    have hcnb : BooleanLE c0 cm cn c (cn (value f b)) := by
      have hh := hC.neg_antitone hfb (hC.neg_closed hc) hfbnc
      simpa only [hC.neg_neg hc] using hh
    have hHnb : BooleanLE d0 dm dn (completionTransfer hB hC hD f g c)
        (dn (value g b)) := by
      apply ht.2.2.2 _ (hD.neg_closed hgb)
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      have hxB := (mem_sep.mp hx).1
      have hfx := function_value_mem hf.embedding.1.function hxB
      have hfxnb := hC.le_trans hfx hc (hC.neg_closed hfb) (mem_sep.mp hx).2 hcnb
      have hxb : BooleanLE b0 bm bn x (bn b) := by
        apply (hf.embedding.order_iff hxB (hB.neg_closed hb)).mpr
        simpa only [hf.embedding.1.map_neg hb] using hfxnb
      have hh := (hg.embedding.order_iff hxB (hB.neg_closed hb)).mp hxb
      simpa only [hg.embedding.1.map_neg hb] using hh
    have hself := hD.le_trans hgb ht.2.1 (hD.neg_closed hgb) hgbH hHnb
    have hz := (hD.disjoint_iff_le_neg hgb hgb).mpr hself
    rw [hD.meet_self hgb] at hz
    exact hg.embedding.value_ne_zero hb hbne hz
  · intro hfac
    exact ht.2.2.1 _ (mem_image.mpr ⟨a, mem_sep.mpr ⟨ha, hfac⟩, rfl⟩)

/-- **Source:** Jech, Chapter 7, order preservation of (7.23), p.82.
**Statement:** The canonical transfer preserves comparison.
**Proof:** Every summand for the smaller point is a summand for the larger point.
**Formalization:** Applies the two actual supremum universal properties. -/
theorem completionTransfer_mono {f g c e : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g)
    (hc : c ∈ˢ C) (he : e ∈ˢ C) (hce : BooleanLE c0 cm cn c e) :
    BooleanLE d0 dm dn (completionTransfer hB hC hD f g c)
      (completionTransfer hB hC hD f g e) := by
  have hs := completionTransfer_spec hf hg c
  have ht := completionTransfer_spec hf hg e
  apply hs.2.2.2 _ ht.2.1
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  have haB := (mem_sep.mp ha).1
  apply ht.2.2.1
  exact mem_image.mpr ⟨a, mem_sep.mpr ⟨haB,
    hC.le_trans (function_value_mem hf.embedding.1.function haB) hc he
      (mem_sep.mp ha).2 hce⟩, rfl⟩

/-- **Source:** Jech, Chapter 7, order reflection of (7.23), p.82.
**Statement:** The transfer preserves and reflects comparisons between carrier points.
**Proof:** For reflection, use the old-element criterion and dense order detection.
**Formalization:** Establishes the order test needed for the internal bijection criterion. -/
theorem completionTransfer_le_iff {f g c e : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g)
    (hc : c ∈ˢ C) (he : e ∈ˢ C) :
    (BooleanLE d0 dm dn (completionTransfer hB hC hD f g c)
        (completionTransfer hB hC hD f g e) ↔ BooleanLE c0 cm cn c e) := by
  constructor
  · intro h
    apply hf.order_detect hc he
    intro a ha hac
    apply (completionTransfer_old_le_iff hf hg he ha).mp
    exact hD.le_trans (function_value_mem hg.embedding.1.function ha)
      (completionTransfer_mem hf hg c) (completionTransfer_mem hf hg e)
      ((completionTransfer_old_le_iff hf hg hc ha).mpr hac) h
  · exact completionTransfer_mono hf hg hc he

/-- **Source:** Jech, Chapter 7, onto property of the canonical map, p.82.
**Statement:** Transferring back from the second completion and forward again is the identity.
**Proof:** Both points have exactly the same original-algebra elements below them.
**Formalization:** This supplies a specified preimage for every target point. -/
theorem completionTransfer_reverse {f g d : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g)
    (hd : d ∈ˢ D) :
    completionTransfer hB hC hD f g (completionTransfer hB hD hC g f d) = d := by
  have hc := completionTransfer_mem hg hf d
  have ht := completionTransfer_mem hf hg (completionTransfer hB hD hC g f d)
  apply hD.le_antisymm ht hd
  · apply hg.order_detect ht hd
    intro a ha hat
    exact (completionTransfer_old_le_iff hg hf hd ha).mp
      ((completionTransfer_old_le_iff hf hg hc ha).mp hat)
  · apply hg.order_detect hd ht
    intro a ha had
    exact (completionTransfer_old_le_iff hf hg hc ha).mpr
      ((completionTransfer_old_le_iff hg hf hd ha).mpr had)

/-- **Source:** Jech, Chapter 7, the comparison isomorphism in Lemma 7.12, p.82.
**Definition:** The graph on the first completion of the canonical transfer assignment.
**Rationale:** Packages the pointwise comparison as an internal set-theoretic function.
**Formalization:** Replacement bounds the graph by its actual carrier C. -/
noncomputable def booleanCompletionIsomorphism
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn)
    (hD : IsBooleanAlgebraOn D d0 d1 dj dm dn) (f g : V) : V :=
  graph C (completionTransfer hB hC hD f g)

/-- **Source:** Jech, Chapter 7, the canonical comparison is one-to-one and onto, p.82.
**Statement:** The comparison graph is a bijection between the actual completion carriers.
**Proof:** Order reflection gives injectivity; reverse transfer provides each preimage.
**Formalization:** Proves internal graph bijectivity rather than assuming a carrier equivalence. -/
theorem booleanCompletionIsomorphism_bijective {f g : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g) :
    IsBijectionFrom (booleanCompletionIsomorphism hB hC hD f g) C D := by
  apply graph_isBijectionFrom
  · intro c _hc
    exact completionTransfer_mem hf hg c
  · intro c e hc he hce
    apply hC.le_antisymm hc he
    · apply (completionTransfer_le_iff hf hg hc he).mp
      rw [hce]
      exact hD.le_refl (completionTransfer_mem hf hg e)
    · apply (completionTransfer_le_iff hf hg he hc).mp
      rw [hce]
      exact hD.le_refl (completionTransfer_mem hf hg e)
  · intro d hd
    exact ⟨completionTransfer hB hD hC g f d,
      completionTransfer_mem hg hf d, completionTransfer_reverse hf hg hd⟩

/-- **Source:** Jech, Chapter 7, Lemma 7.12, p.82.
**Statement:** Any two completions of the same Boolean algebra have the canonical Boolean isomorphism.
**Proof:** Its actual graph is a bijection preserving and reflecting order, so it preserves all operations.
**Formalization:** Uses the corrected bijective order criterion already verified independently.
**Axiom note:** No internal Axiom of Choice is required. -/
theorem booleanCompletionIsomorphism_isomorphism {f g : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g) :
    IsBooleanIsomorphism hC hD (booleanCompletionIsomorphism hB hC hD f g) := by
  apply boolean_order_bijection_isomorphism (booleanCompletionIsomorphism_bijective hf hg)
  intro c hc e he
  change BooleanLE c0 cm cn c e ↔
    BooleanLE d0 dm dn (value (graph C (completionTransfer hB hC hD f g)) c)
      (value (graph C (completionTransfer hB hC hD f g)) e)
  rw [value_graph_on _ _ hc, value_graph_on _ _ he]
  exact (completionTransfer_le_iff hf hg hc he).symm

/-- **Source:** Jech, Chapter 7, the map (7.23) extends the old identification, p.82.
**Statement:** Transfer sends the first image of an original member to its second image.
**Proof:** The second image is a summand and bounds every other summand.
**Formalization:** Uses both directions of each embedding's order comparison. -/
theorem completionTransfer_old {f g a : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g)
    (ha : a ∈ˢ B) : completionTransfer hB hC hD f g (value f a) = value g a := by
  have hfa := function_value_mem hf.embedding.1.function ha
  have hga := function_value_mem hg.embedding.1.function ha
  have ht := completionTransfer_spec hf hg (value f a)
  apply hD.le_antisymm ht.2.1 hga
  · apply ht.2.2.2 _ hga
    intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    have hbB := (mem_sep.mp hb).1
    exact (hg.embedding.order_iff hbB ha).mp
      ((hf.embedding.order_iff hbB ha).mpr (mem_sep.mp hb).2)
  · exact (completionTransfer_old_le_iff hf hg hfa ha).mpr (hC.le_refl hfa)

/-- **Source:** Jech, Chapter 7, identity on the original algebra in Lemma 7.12, p.82.
**Statement:** Evaluation of the canonical isomorphism commutes with the two original embeddings.
**Proof:** Evaluate its graph and apply the old-element transfer equality.
**Formalization:** Expresses the extension condition on actual graph values. -/
theorem booleanCompletionIsomorphism_extends {f g a : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g)
    (ha : a ∈ˢ B) :
    value (booleanCompletionIsomorphism hB hC hD f g) (value f a) = value g a := by
  change value (graph C (completionTransfer hB hC hD f g)) (value f a) = value g a
  rw [value_graph_on _ _ (function_value_mem hf.embedding.1.function ha)]
  exact completionTransfer_old hf hg ha

/-- **Source:** Jech, Chapter 7, uniqueness over the dense original algebra, Lemma 7.12, p.82.
**Statement:** Every Boolean isomorphism between the completions that
commutes with the original embeddings equals the canonical graph.
**Proof:** Reconstruct each source point as the supremum of its old lower
elements and transport that supremum through the proposed isomorphism.
**Formalization:** Concludes equality of internal function graphs.
**Axiom note:** No simultaneous choices of representatives are made. -/
theorem booleanCompletionIsomorphism_unique {f g k : V}
    (hf : IsBooleanCompletion hB hC f) (hg : IsBooleanCompletion hB hD g)
    (hk : IsBooleanIsomorphism hC hD k)
    (hext : ∀ a, a ∈ˢ B → value k (value f a) = value g a) :
    k = booleanCompletionIsomorphism hB hC hD f g := by
  have hcan := booleanCompletionIsomorphism_bijective hf hg
  apply function_ext hk.1.function.1 hcan.1.1
  · exact hk.1.function.2.1.trans hcan.1.2.1.symm
  · intro c hc
    have hcC : c ∈ˢ C := hk.1.function.2.1 ▸ hc
    have hs := hk.map_supremum (hf.supremum_below hcC)
    have himage : image (value k) (image (value f) (booleanBelowDomain hB hC f c)) =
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
    rw [himage] at hs
    change value k c = value (graph C (completionTransfer hB hC hD f g)) c
    rw [value_graph_on _ _ hcC]
    exact hs.unique (completionTransfer_spec hf hg c)

end Jech.Chapter07
