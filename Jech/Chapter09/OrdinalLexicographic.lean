import Jech.Chapter09.BinaryColorings

/-!
# Lexicographic order on ordinal-valued functions

The proof of Lemma 9.26(i) compares tree nodes by the first level where
their histories differ. Before applying that idea to a tree, we verify
the underlying order on an actual function space.

Let $a$ and $b$ be ordinals. Two functions in $b^a$ are compared at
their first unequal coordinate: the function with the smaller ordinal
value precedes the other. Equivalently, there is a coordinate at which
the first value is smaller and all earlier values agree. The ordinal
order on the positions makes a first difference available whenever the
two graphs are distinct.

The same proof works with arbitrary ordinal values, rather than only
the two binary values used earlier in the chapter. This is useful for
histories whose nodes are labeled by ordinals. Every function considered
here is still an internal graph in the fixed internal function set.

<details class="proof" markdown="1">
<summary>Why the comparison is a linear order</summary>

Irreflexivity is ordinal irreflexivity at the claimed comparison
coordinate. For transitivity, compare the two coordinates deciding
$f<g$ and $g<h$. If the first is earlier, the second comparison says
that $g$ and $h$ still agree there, so it decides $f<h$. If the second
is earlier, use the analogous agreement of $f$ and $g$. At equal
coordinates, transitivity of the ordinal values decides the comparison.

Distinct exact-domain functions disagree somewhere. Their least
difference has unequal ordinal values, and ordinal trichotomy chooses
one of the two lexicographic directions. The empty-domain and
empty-value-carrier boundaries are included automatically.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the first-different-level linear order in Lemma 9.26(i), p.120.
**Definition:** At some coordinate the first function has a smaller ordinal value, while all earlier coordinate values agree.
**Rationale:** This is the first-difference lexicographic order for ordinal-valued functions.
**Formalization:** Domain and value-carrier conditions enter the proved carrier-restricted order theorem. -/
def OrdinalLexLT (a f g : V) : Prop :=
  ∃ i, i ∈ˢ a ∧ (∀ j, j ∈ˢ i → value f j = value g j) ∧ value f i ∈ˢ value g i

/-- **Source:** Jech, Chapter 9, linearity of the history comparison in Lemma 9.26(i), p.120.
**Statement:** Lexicographic comparison linearly orders the internal functions from one ordinal into another.
**Proof:** Compare deciding coordinates for transitivity, and compare the two ordinal values at the least difference for trichotomy.
**Formalization:** The theorem proves strict order and trichotomy on the actual function-space set, with no ambient type-order substitution. -/
theorem ordinalLex_linearOrder {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsLinearOrderOn (OrdinalLexLT a) (functionSet a b) where
  irrefl hf := by
    rintro ⟨i, hi, _, hlt⟩
    exact (hb.mem (function_value_mem (mem_functionSet.mp hf) hi)).not_mem_self hlt
  trans hf hg hh hfg hgh := by
    obtain ⟨i, hi, hfirst, hfi⟩ := hfg
    obtain ⟨j, hj, hsecond, hgj⟩ := hgh
    rcases (ha.mem hi).trichotomy (ha.mem hj) with hij | he | hji
    · refine ⟨i, hi, ?_, ?_⟩
      · intro l hl
        exact (hfirst l hl).trans (hsecond l ((ha.mem hj).transitive i l hij hl))
      · exact (hsecond i hij) ▸ hfi
    · subst j
      refine ⟨i, hi, fun l hl => (hfirst l hl).trans (hsecond l hl), ?_⟩
      exact (hb.mem (function_value_mem (mem_functionSet.mp hh) hi)).transitive _ _ hgj hfi
    · refine ⟨j, hj, ?_, ?_⟩
      · intro l hl
        exact (hfirst l ((ha.mem hi).transitive j l hji hl)).trans (hsecond l hl)
      · exact (hfirst j hji).symm ▸ hgj
  trichotomy {f g} hf hg := by
    by_cases he : f = g
    · exact Or.inr (Or.inl he)
    · have hs := firstDifference_spec ha (mem_functionSet.mp hf) (mem_functionSet.mp hg) he
      have hbefore : ∀ j, j ∈ˢ firstDifference a f g → value f j = value g j :=
        fun j hj => firstDifference_agreement ha (mem_functionSet.mp hf) (mem_functionSet.mp hg) he hj
      have hfO := hb.mem (function_value_mem (mem_functionSet.mp hf) hs.1)
      have hgO := hb.mem (function_value_mem (mem_functionSet.mp hg) hs.1)
      rcases hfO.trichotomy hgO with hlt | heq | hgt
      · exact Or.inl ⟨_, hs.1, hbefore, hlt⟩
      · exact (hs.2.1 heq).elim
      · exact Or.inr (Or.inr ⟨_, hs.1, fun j hj => (hbefore j hj).symm, hgt⟩)

end Jech.Chapter09

