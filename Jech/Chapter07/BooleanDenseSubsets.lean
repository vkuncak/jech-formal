import Jech.Chapter07.BooleanCompletion

/-!
# A dense subalgebra determines every comparison

## Recovering an element from old elements below it

Let $D$ be dense in a Boolean algebra $C$. To test $x\le y$,
it suffices to test that every member of $D$ below $x$ is also
below $y$. Indeed, if $x\not\le y$, the nonzero difference
$x-y$ has a positive refinement $d\in D$. This $d$ is below
$x$ and below $-y$, so it cannot also be below $y$.

Consequently every $x\in C$ is the supremum of the actual set
of members of $D$ below it. This supremum exists even without
assuming $C$ complete: the element $x$ itself satisfies its
universal property. When $D$ is the image of a completion
embedding $f:B\to C$, the formula becomes

$$x=\sup\{f(b):b\in B,\ f(b)\le x\}.$$

This is the determining property behind the canonical comparison
map in (7.23). It also explains why an isomorphism between
completions that fixes the old algebra can have no freedom on
the new elements.

<details class="proof" markdown="1">
<summary>Proof of order detection and reconstruction</summary>

If $x-y\ne0$, density produces a nonzero $d\in D$ below it.
Then $d\le x$ and $d\le-y$. Under the proposed comparison
test we would also have $d\le y$, hence $d\le y\cdot(-y)=0$,
contradicting nonzeroness. Thus the test forces $x\le y$.

The set of old elements below $x$ is bounded by $x$. Any other
upper bound passes precisely this comparison test, so $x$ lies
below it. For an image subalgebra, each range member supplies one
preimage from the internal graph; no simultaneous choice of
preimages is used. The same difference argument provides a
source element whose image positively separates a failed target
comparison.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, density argument in Lemma 7.12, p.82.
**Statement:** Comparison is determined by the members of a dense subset below its first operand.
**Proof:** A failed comparison has a nonzero difference, whose dense
refinement cannot lie both below the second operand and its complement.
**Formalization:** Uses only the stated density property and actual carrier comparisons. -/
theorem IsDenseBooleanSubset.order_detect {D x y : V} (hD : IsDenseBooleanSubset hC D)
    (hx : x ∈ˢ C) (hy : y ∈ˢ C)
    (htest : ∀ d, d ∈ˢ D → BooleanLE c0 cm cn d x → BooleanLE c0 cm cn d y) :
    BooleanLE c0 cm cn x y := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨d, hdD, hdne, hddiff⟩ := hD.2 (booleanDifference cm cn x y)
    (hC.difference_closed hx hy) hnot
  have hdC := hD.1 d hdD
  have hdx := hC.le_trans hdC (hC.difference_closed hx hy) hx hddiff (hC.difference_le hx hy)
  have hdny := hC.le_trans hdC (hC.difference_closed hx hy) (hC.neg_closed hy)
    hddiff (hC.meet_le_right hx (hC.neg_closed hy))
  have hzero := hC.le_meet hdC hy (hC.neg_closed hy) (htest d hdD hdx) hdny
  rw [hC.meet_neg hy] at hzero
  exact hdne ((hC.le_zero_iff hdC).mp hzero)

/-- **Source:** Jech, Chapter 7, dense lower sets determine elements, p.82.
**Statement:** Two carrier elements with exactly the same dense-subset members below them are equal.
**Proof:** Apply dense comparison detection in both directions and antisymmetry.
**Formalization:** Does not presume any target completeness. -/
theorem IsDenseBooleanSubset.eq_of_same_below {D x y : V} (hD : IsDenseBooleanSubset hC D)
    (hx : x ∈ˢ C) (hy : y ∈ˢ C)
    (htest : ∀ d, d ∈ˢ D → (BooleanLE c0 cm cn d x ↔ BooleanLE c0 cm cn d y)) : x = y :=
  hC.le_antisymm hx hy
    (hD.order_detect hx hy (fun d hd h => (htest d hd).mp h))
    (hD.order_detect hy hx (fun d hd h => (htest d hd).mpr h))

/-- **Source:** Jech, Chapter 7, reconstruction by dense elements in Lemma 7.12, p.82.
**Statement:** An element is the supremum of the actual dense-subset members below it.
**Proof:** It is their upper bound, and any other bound passes the dense comparison test.
**Formalization:** Bounded Separation forms the tested lower family. -/
theorem IsDenseBooleanSubset.supremum_below {D x : V} (hD : IsDenseBooleanSubset hC D)
    (hx : x ∈ˢ C) :
    IsBooleanSupremum hC (sep D (fun d => BooleanLE c0 cm cn d x)) x := by
  refine ⟨Subset.trans sep_subset hD.1, hx, ?_, ?_⟩
  · intro d hd
    exact (mem_sep.mp hd).2
  · intro y hy hu
    exact hD.order_detect hx hy (fun d hd hdx => hu d (mem_sep.mpr ⟨hd, hdx⟩))

/-- **Source:** Jech, Chapter 7, positive elements under an embedding, pp.79,82.
**Statement:** A Boolean embedding maps a nonzero carrier element to a nonzero element.
**Proof:** If its image were target zero, injectivity and zero preservation would identify it with source zero.
**Formalization:** Uses injectivity of the actual internal function graph. -/
theorem IsBooleanEmbedding.value_ne_zero {f a : V} (hf : IsBooleanEmbedding hB hC f)
    (ha : a ∈ˢ B) (hne : a ≠ b0) : value f a ≠ c0 := by
  intro he
  have hinj : IsInjectionFrom f B C := ⟨hf.1.function, hf.2⟩
  apply hne
  apply hinj.value_injective ha hB.zero_mem
  rw [he, hf.1.map_zero]

/-- **Source:** Jech, Chapter 7, old elements below a completion point in (7.23), p.82.
**Definition:** Source members whose images under the supplied graph lie below c.
**Rationale:** This is the original-algebra family used to compare completions.
**Formalization:** Separation bounds it by the actual source carrier B. -/
noncomputable def booleanBelowDomain
    (_hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (_hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f c : V) : V :=
  sep B (fun b => BooleanLE c0 cm cn (value f b) c)

/-- **Source:** Jech, Chapter 7, completion comparison in Lemma 7.12, p.82.
**Statement:** A completion comparison is detected by images of original-algebra members.
**Proof:** Extract one graph preimage for each tested range member and use dense comparison detection.
**Formalization:** No representative family or Choice premise is introduced. -/
theorem IsBooleanCompletion.order_detect {f x y : V} (hf : IsBooleanCompletion hB hC f)
    (hx : x ∈ˢ C) (hy : y ∈ˢ C)
    (htest : ∀ a, a ∈ˢ B → BooleanLE c0 cm cn (value f a) x →
      BooleanLE c0 cm cn (value f a) y) : BooleanLE c0 cm cn x y := by
  apply hf.dense.order_detect hx hy
  intro d hd hdx
  obtain ⟨a, had⟩ := mem_ran.mp hd
  have ha : a ∈ˢ B := hf.embedding.1.function.2.1 ▸ mem_dom.mpr ⟨d, had⟩
  have he := value_eq_of_pair hf.embedding.1.function.1 had
  have h := htest a ha (he.symm ▸ hdx)
  exact he ▸ h

/-- **Source:** Jech, Chapter 7, reconstruction formula behind (7.23), p.82.
**Statement:** Each completion element is the supremum of the actual
images of original members whose images lie below it.
**Proof:** Use the defining lower comparisons and the completion's dense order test.
**Formalization:** The source family is separated from B and its image is an actual set. -/
theorem IsBooleanCompletion.supremum_below {f c : V} (hf : IsBooleanCompletion hB hC f)
    (hc : c ∈ˢ C) :
    IsBooleanSupremum hC (image (value f) (booleanBelowDomain hB hC f c)) c := by
  refine ⟨?_, hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact function_value_mem hf.embedding.1.function (mem_sep.mp ha).1
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (mem_sep.mp ha).2
  · intro z hz hu
    apply hf.order_detect hc hz
    intro a ha hac
    exact hu (value f a) (mem_image.mpr ⟨a, mem_sep.mpr ⟨ha, hac⟩, rfl⟩)

/-- **Source:** Jech, Chapter 7, positive separation by the dense original algebra, p.82.
**Statement:** A failed completion comparison has a nonzero source member
whose image is below the first element and below the complement of the second.
**Proof:** Refine the nonzero target difference by density and extract its graph preimage.
**Formalization:** Supplies the exact original-algebra witness used in completion uniqueness. -/
theorem IsBooleanCompletion.separate_difference {f x y : V}
    (hf : IsBooleanCompletion hB hC f) (hx : x ∈ˢ C) (hy : y ∈ˢ C)
    (hnot : ¬ BooleanLE c0 cm cn x y) :
    ∃ a, a ∈ˢ B ∧ a ≠ b0 ∧ BooleanLE c0 cm cn (value f a) x ∧
      BooleanLE c0 cm cn (value f a) (cn y) := by
  obtain ⟨d, hd, hdne, hdle⟩ := hf.dense.2 (booleanDifference cm cn x y)
    (hC.difference_closed hx hy) hnot
  obtain ⟨a, had⟩ := mem_ran.mp hd
  have ha : a ∈ˢ B := hf.embedding.1.function.2.1 ▸ mem_dom.mpr ⟨d, had⟩
  have he := value_eq_of_pair hf.embedding.1.function.1 had
  have hdC := function_value_mem hf.embedding.1.function ha
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · intro haz
    apply hdne
    rw [← he, haz, hf.embedding.1.map_zero]
  · apply hC.le_trans hdC (hC.difference_closed hx hy) hx
      (he.symm ▸ hdle) (hC.difference_le hx hy)
  · apply hC.le_trans hdC (hC.difference_closed hx hy) (hC.neg_closed hy)
      (he.symm ▸ hdle) (hC.meet_le_right hx (hC.neg_closed hy))

end Jech.Chapter07
