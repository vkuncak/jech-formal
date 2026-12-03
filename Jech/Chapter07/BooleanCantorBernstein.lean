import Jech.Chapter07.BooleanCornerIteration
import Jech.Chapter07.BooleanCornerPasting

/-!
# Cantor–Bernstein for relative Boolean algebras

## Exercise 7.28

**Statement.** Let $B$ and $C$ be sigma-complete Boolean
algebras. If $B$ is isomorphic to $C\mathbin{\upharpoonright}b$
and $C$ is isomorphic to $B\mathbin{\upharpoonright}a$,
then $B$ and $C$ are isomorphic.

The source suggests following Cantor–Bernstein. The preceding
modules have constructed the exact ingredients: relative
isomorphisms as corner maps, their countable iteration, and
the two-piece graph with a verified inverse. We now specify
which element splits the algebras.

Write the two corner maps as $f:B\to C$ and $g:C\to B$.
Let $a=g(1_C)$, form the corner self-map $h=g\circ f$,
and start its orbit at $-a$. Set

$$d=\sup_{n<\omega}h^n(-a).$$

The countable-sum theorem gives $d=(-a)+g(f(d))$.
Taking complements and using the exact relative complement
law for $g$ yields $g(-f(d))=-d$, precisely the condition
required by the pasting theorem.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.28</summary>

Both supplied relative isomorphisms give corner embeddings
of the ambient algebras, and their actual composite is a
corner self-embedding. Its internal omega-orbit of $-a$
has at most countable range, so sigma-completeness of $B$
provides $d$. The proved shift identity gives the displayed
fixed-point equation.

By De Morgan and double complementation,

$$-d=a\cdot(-g(f(d)))=g(-f(d)).$$

Consequently the checked pasted graph

$$x\longmapsto f(d\cdot x)+g^{-1}((-d)\cdot x)$$

is an isomorphism of $B$ onto $C$. Its inverse, all graph
domains and ranges, both inverse equations and every
Boolean operation law were proved in the pasting module.
Thus this final step does not assume the desired
bijection or the existence of compatible parts.

Only countable suprema in the source of the orbit are
needed in this construction. The exercise's assumption
that both algebras are sigma-complete therefore supplies
more than the construction uses. No internal Axiom of
Choice or Countable Choice is needed.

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

/-- **Source:** Jech, Chapter 7, the countable split in Exercise 7.28, p.88.
**Definition:** Sum the actual orbit of the complement of the second corner map's unit image under the composite corner map.
**Rationale:** Its fixed-point equation supplies exactly the compatibility of the two complementary pieces.
**Formalization:** Uses the internal orbit and specified Boolean supremum already constructed and verified. -/
noncomputable def booleanCantorBernsteinPivot
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (_hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f g : V) : V :=
  booleanCornerSeries hB (compose g f) (bn (value g c1))

/-- **Source:** Jech, Chapter 7, the actual isomorphism in Exercise 7.28, p.88.
**Definition:** The pasted graph using the specified countable-orbit splitting element.
**Rationale:** Makes the construction a fixed internal function graph determined by the two input graphs.
**Formalization:** Neither a carrier bijection nor a suitable split is assumed. -/
noncomputable def booleanCantorBernsteinMap
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f g : V) : V :=
  booleanCornerPaste hB hC f g (booleanCantorBernsteinPivot hB hC f g)

/-- **Source:** Jech, Chapter 7, compatibility of the two Cantor–Bernstein pieces, Exercise 7.28, p.88.
**Statement:** In a sigma-complete source algebra the specified split belongs to the source and its complementary part is exactly the second corner image of the first image's complement.
**Proof:** Apply the orbit-supremum equation to the actual composite, take complements, and use the second corner map's relative complement law.
**Formalization:** Establishes the compatibility equation required by pasting from the original maps and sigma-completeness alone. -/
theorem booleanCantorBernsteinPivot_spec (hc : IsCountablyCompleteBooleanAlgebra hB) {f g : V}
    (hf : IsBooleanCornerEmbedding hB hC f) (hg : IsBooleanCornerEmbedding hC hB g) :
    booleanCantorBernsteinPivot hB hC f g ∈ˢ B ∧
      value g (cn (value f (booleanCantorBernsteinPivot hB hC f g))) =
        bn (booleanCantorBernsteinPivot hB hC f g) := by
  have ha := function_value_mem hg.function hC.one_mem
  have hcomp := hg.compose hf
  have hs := (booleanCornerSeries_spec hc hcomp (hB.neg_closed ha)).1
  have heq := booleanCornerSeries_equation hc hcomp (hB.neg_closed ha)
  rw [value_compose_from hg.function hf.function hs.2.1] at heq
  have hegn := congrArg bn heq
  have hfd := function_value_mem hf.function hs.2.1
  rw [hB.neg_join (hB.neg_closed ha) (function_value_mem hg.function hfd), hB.neg_neg ha] at hegn
  exact ⟨hs.2.1, (hg.map_neg hfd).trans hegn.symm⟩

/-- **Source:** Jech, Chapter 7, the constructive Cantor–Bernstein theorem behind Exercise 7.28, p.88.
**Statement:** Mutual corner embeddings and countable completeness of one source yield the specified Boolean isomorphism graph.
**Proof:** The orbit construction proves a compatible split, and the two-piece pasting theorem proves the actual graph is a bijective Boolean homomorphism.
**Formalization:** Gives the explicit map, including zero-part boundary cases, with no internal Choice assumption. -/
theorem booleanCantorBernsteinMap_isomorphism (hc : IsCountablyCompleteBooleanAlgebra hB) {f g : V}
    (hf : IsBooleanCornerEmbedding hB hC f) (hg : IsBooleanCornerEmbedding hC hB g) :
    IsBooleanIsomorphism hB hC (booleanCantorBernsteinMap hB hC f g) :=
  booleanCornerPaste_isomorphism hf hg (booleanCantorBernsteinPivot_spec hc hf hg).1
    (booleanCantorBernsteinPivot_spec hc hf hg).2

/-- **Source:** Jech, Chapter 7, Exercise 7.28, p.88.
**Statement:** Two sigma-complete Boolean algebras each isomorphic to a positive relative part of the other are isomorphic.
**Proof:** Convert the supplied actual relative isomorphisms to corner embeddings and use the specified countable-orbit Cantor–Bernstein graph.
**Formalization:** Returns an actual internal Boolean isomorphism; all relative carrier and nonzero-unit hypotheses are explicit.
**Axiom note:** No internal AC or Countable Choice is required; countable completeness of the first algebra already suffices. -/
theorem exercise_7_28 (hBc : IsCountablyCompleteBooleanAlgebra hB)
    (_hCc : IsCountablyCompleteBooleanAlgebra hC) {a b f g : V}
    (ha : a ∈ˢ B) (hane : a ≠ b0) (hb : b ∈ˢ C) (hbne : b ≠ c0)
    (hf : IsBooleanIsomorphism hB (relativeBooleanAlgebra_isBoolean (hB := hC) hb hbne) f)
    (hg : IsBooleanIsomorphism hC (relativeBooleanAlgebra_isBoolean (hB := hB) ha hane) g) :
    ∃ H, IsBooleanIsomorphism hB hC H :=
  ⟨booleanCantorBernsteinMap hB hC f g,
    booleanCantorBernsteinMap_isomorphism hBc
      (booleanCornerEmbedding_of_relative_isomorphism hb hbne hf)
      (booleanCornerEmbedding_of_relative_isomorphism ha hane hg)⟩

end Jech.Chapter07

