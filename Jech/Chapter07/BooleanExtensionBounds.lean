import Jech.Chapter07.BooleanAdjoining
import Jech.Chapter07.BooleanInfinitary

/-!
# Choosing the image of a new Boolean element

## The order constraints on an extension

Suppose $A$ is a subalgebra of $B$, $u\in B$, and
$h:A\to C$ is a Boolean homomorphism. If an extension sends
$u$ to $v$, monotonicity forces

$$h(a)\le v\quad(a\in A,\ a\le u),\qquad
v\le h(b)\quad(b\in A,\ u\le b).$$

When $C$ is complete, these constraints are consistent. Every
old lower bound $a$ is below every old upper bound $b$, so
$h(a)\le h(b)$. It follows that

$$\sum\{h(a):a\in A,\ a\le u\}
\ \le\ \prod\{h(b):b\in A,\ u\le b\}.$$

We may take the left-hand supremum itself for $v$. Both
families are actual internal images. The construction uses the
unique supremum, so it makes no simultaneous choice of elements.

The supplied edition's hint to Exercise 7.29 prints a sum in
the upper bound. The needed upper bound is the **infimum**
displayed here: the new value must lie below every old upper
image. The formal statement proves this corrected inequality.

## Why the two-piece value is independent of its coefficients

The intended rule is

$$h^+([a,b]_u)=[h(a),h(b)]_v.$$

The old coefficients are not uniquely determined, so this rule
needs a proof of independence. Suppose $u\cdot a=u\cdot c$.
Then $u$ is disjoint from $a-c$, and hence $u\le -(a-c)$.
The upper-bound constraint gives
$v\le h(-(a-c))=-h(a-c)$. Therefore the part of $h(a)-h(c)$
inside $v$ is zero. Reversing $a,c$ gives
$v\cdot h(a)=v\cdot h(c)$.

The complementary constraint works in the same way outside
$u$: if $v$ is admissible for $u$, then $-v$ is admissible for
$-u$. Thus equal source two-piece expressions have equal target
two-piece expressions. This is the exact check needed to define
an extension on elements, rather than on chosen presentations.

<details class="proof" markdown="1">
<summary>Bounds and independence of presentation</summary>

Completeness supplies the supremum of the lower-image family
and the infimum of the upper-image family. Each upper image
bounds every lower image by preservation of order. The defining
least and greatest properties place the lower supremum below
the upper infimum and prove all individual admissibility bounds.

For independence, form the old-algebra difference $a-c$.
The equality of the source restrictions makes its meet with
$u$ zero. Apply the admissible upper bound at its complement,
then use preservation of complement and meet. This proves
one comparison between the restricted target coefficients;
interchanging the coefficients gives the reverse comparison.
Apply the same reasoning to the complementary pair $-u,-v$.
Finally reassemble the two equal target parts.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {A B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, the necessary inequalities in Exercise 7.29, p.88.
**Definition:** An admissible image belongs to the target and respects every old lower and upper bound of the new element.
**Rationale:** These are precisely the restrictions used to make the two-piece extension well defined.
**Formalization:** The source comparisons involve the ambient algebra; the old coefficients remain in the actual subcarrier. -/
def IsAdmissibleBooleanImage
    (_hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (_hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (A f u v : V) : Prop :=
  v ∈ˢ C ∧
    (∀ a, a ∈ˢ A → BooleanLE b0 bm bn a u → BooleanLE c0 cm cn (value f a) v) ∧
    (∀ b, b ∈ˢ A → BooleanLE b0 bm bn u b → BooleanLE c0 cm cn v (value f b))

/-- **Source:** Jech, Chapter 7, the lower-image family in Exercise 7.29, p.88.
**Definition:** Images of old elements below the element to be adjoined.
**Rationale:** Its supremum is a canonical admissible image.
**Formalization:** Separation in A followed by Replacement gives an actual internal set. -/
noncomputable def booleanExtensionLower
    (_hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) (A f u : V) : V :=
  image (value f) (sep A (fun a => BooleanLE b0 bm bn a u))

/-- **Source:** Jech, Chapter 7, the corrected upper-image family in Exercise 7.29, p.88.
**Definition:** Images of old elements above the element to be adjoined.
**Rationale:** Its infimum gives the required simultaneous upper bound.
**Formalization:** The upper bound is an infimum, correcting the hint's printed summation sign. -/
noncomputable def booleanExtensionUpper
    (_hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) (A f u : V) : V :=
  image (value f) (sep A (fun b => BooleanLE b0 bm bn u b))

/-- **Source:** Jech, Chapter 7, existence of the new value in Exercise 7.29, p.88.
**Statement:** The lower-image supremum is admissible and lies below the upper-image infimum in every complete target algebra.
**Proof:** Every lower coefficient is below every upper coefficient; preserve order and apply both universal properties.
**Formalization:** Proves the corrected pair of actual infinitary bounds, without an internal Choice premise. -/
theorem booleanExtensionBounds
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hc : IsCompleteBooleanAlgebra hC) :
    IsAdmissibleBooleanImage hB hC A f u (booleanSum hC (booleanExtensionLower hB A f u)) ∧
      BooleanLE c0 cm cn (booleanSum hC (booleanExtensionLower hB A f u))
        (booleanProduct hC (booleanExtensionUpper hB A f u)) := by
  have hl : booleanExtensionLower hB A f u ⊆ˢ C := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact function_value_mem hf.function (mem_sep.mp ha).1
  have hr : booleanExtensionUpper hB A f u ⊆ˢ C := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact function_value_mem hf.function (mem_sep.mp ha).1
  have hs := booleanSum_spec (hc _ hl).1
  have hp := booleanProduct_spec (hc _ hr).2
  have hupper : ∀ b, b ∈ˢ A → BooleanLE b0 bm bn u b →
      BooleanLE c0 cm cn (booleanSum hC (booleanExtensionLower hB A f u)) (value f b) := by
    intro b hb hub
    apply hs.2.2.2 _ (function_value_mem hf.function hb)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have hh := mem_sep.mp ha
    exact hf.monotone hh.1 hb (hB.le_trans (hA.subset a hh.1) hu (hA.subset b hb) hh.2 hub)
  refine ⟨⟨hs.2.1, ?_, hupper⟩, ?_⟩
  · intro a ha hau
    exact hs.2.2.1 _ (mem_image.mpr ⟨a, mem_sep.mpr ⟨ha, hau⟩, rfl⟩)
  · apply hp.2.2.2 _ hs.2.1
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact hupper b (mem_sep.mp hb).1 (mem_sep.mp hb).2

/-- **Source:** Jech, Chapter 7, complementary constraints for Exercise 7.29, p.88.
**Statement:** The complement of an admissible image is admissible for the complementary new element.
**Proof:** Complement reverses source and target order, and the old homomorphism preserves complements.
**Formalization:** Derives both complementary inequalities explicitly. -/
theorem IsAdmissibleBooleanImage.complement
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v) :
    IsAdmissibleBooleanImage hB hC A f (bn u) (cn v) := by
  refine ⟨hC.neg_closed hv.1, ?_, ?_⟩
  · intro a ha hal
    have hua : BooleanLE b0 bm bn u (bn a) := by
      have hh := hB.neg_antitone (hA.subset a ha) (hB.neg_closed hu) hal
      simpa only [hB.neg_neg hu] using hh
    have hh := hv.2.2 (bn a) (hA.neg_closed ha) hua
    rw [hf.map_neg ha] at hh
    have hn := hC.neg_antitone hv.1 (hC.neg_closed (function_value_mem hf.function ha)) hh
    simpa only [hC.neg_neg (function_value_mem hf.function ha)] using hn
  · intro b hb hub
    have hbu : BooleanLE b0 bm bn (bn b) u := by
      have hh := hB.neg_antitone (hB.neg_closed hu) (hA.subset b hb) hub
      simpa only [hB.neg_neg hu] using hh
    have hh := hv.2.1 (bn b) (hA.neg_closed hb) hbu
    rw [hf.map_neg hb] at hh
    have hn := hC.neg_antitone (hC.neg_closed (function_value_mem hf.function hb)) hv.1 hh
    simpa only [hC.neg_neg (function_value_mem hf.function hb)] using hn

/-- **Source:** Jech, Chapter 7, well-definedness of the extension in Exercise 7.29, p.88.
**Statement:** Equal old-coefficient restrictions to the new element have equal image restrictions to an admissible value.
**Proof:** Each old directed difference is disjoint from u; admissibility bounds v below its image complement and forces the corresponding target restriction difference to vanish.
**Formalization:** Both comparisons are proved before antisymmetry; no representatives are chosen. -/
theorem IsAdmissibleBooleanImage.restriction_eq
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v a c : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v)
    (ha : a ∈ˢ A) (hc : c ∈ˢ A) (he : bm u a = bm u c) :
    cm v (value f a) = cm v (value f c) := by
  have key : ∀ a, a ∈ˢ A → ∀ c, c ∈ˢ A → bm u a = bm u c →
      BooleanLE c0 cm cn (cm v (value f a)) (cm v (value f c)) := by
    intro a ha c hc he
    have had : bm a (bn c) ∈ˢ A := hA.meet_closed ha (hA.neg_closed hc)
    have hz : bm u (bm a (bn c)) = b0 := by
      rw [← hB.meet_assoc hu (hA.subset a ha) (hB.neg_closed (hA.subset c hc)), he,
        hB.meet_assoc hu (hA.subset c hc) (hB.neg_closed (hA.subset c hc)),
        hB.meet_neg (hA.subset c hc), hB.meet_zero hu]
    have hub := (hB.disjoint_iff_le_neg hu (hA.subset _ had)).mp hz
    have hle := hv.2.2 (bn (bm a (bn c))) (hA.neg_closed had) hub
    rw [hf.map_neg had] at hle
    have hz' := (hC.disjoint_iff_le_neg hv.1 (function_value_mem hf.function had)).mpr hle
    rw [hf.map_meet ha (hA.neg_closed hc), hf.map_neg hc] at hz'
    have hva := function_value_mem hf.function ha
    have hvc := function_value_mem hf.function hc
    apply hC.le_meet (hC.meet_closed hv.1 hva) hv.1 hvc
    · exact hC.meet_le_left hv.1 hva
    · change cm (cm v (value f a)) (cn (value f c)) = c0
      rw [hC.meet_assoc hv.1 hva (hC.neg_closed hvc)]
      exact hz'
  exact hC.le_antisymm (hC.meet_closed hv.1 (function_value_mem hf.function ha))
    (hC.meet_closed hv.1 (function_value_mem hf.function hc))
    (key a ha c hc he) (key c hc a ha he.symm)

/-- **Source:** Jech, Chapter 7, independence of the normal-form representation in Exercise 7.29, p.88.
**Statement:** Equal source two-piece expressions give equal target two-piece expressions for every admissible new image.
**Proof:** Compare the two source restrictions, transfer both through admissibility and complementary admissibility, and reassemble.
**Formalization:** This is the exact consistency theorem needed for an actual function on the adjoined carrier. -/
theorem IsAdmissibleBooleanImage.blend_wellDefined
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v a b c d : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v)
    (ha : a ∈ˢ A) (hb : b ∈ˢ A) (hc : c ∈ˢ A) (hd : d ∈ˢ A)
    (he : booleanBlend bj bm bn u a b = booleanBlend bj bm bn u c d) :
    booleanBlend cj cm cn v (value f a) (value f b) =
      booleanBlend cj cm cn v (value f c) (value f d) := by
  have hs := (hB.blend_eq_iff hu (hA.subset a ha) (hA.subset b hb)
    (hA.subset c hc) (hA.subset d hd)).mp he
  apply (hC.blend_eq_iff hv.1 (function_value_mem hf.function ha) (function_value_mem hf.function hb)
    (function_value_mem hf.function hc) (function_value_mem hf.function hd)).mpr
  exact ⟨hv.restriction_eq hA hf hu ha hc hs.1,
    (hv.complement hA hf hu).restriction_eq hA hf (hB.neg_closed hu) hb hd hs.2⟩

end Jech.Chapter07
