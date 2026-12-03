import Jech.Chapter07.BooleanBackAndForth

/-!
# The countable atomless Boolean algebra

## Exercise 7.22 — Uniqueness up to isomorphism

**Statement.** Any two countable atomless Boolean algebras are
isomorphic.

The finite extension construction shows why neither algebra can
have a local obstruction to an isomorphism. A new element only
splits finitely many old atoms, and atomlessness supplies the
matching target splits. Countability lets us address every element
by a sequence of these finite steps.

The final map is the union of the actual set of stage graphs.
Every source element eventually receives an image, and every
target element eventually receives a preimage. Any two graph
pairs appear together in one later finite stage; that stage proves
functionality and injectivity. The same common-stage argument
preserves and reflects Boolean comparison. The verified order
bijection criterion then supplies all the Boolean operation laws.

<details class="proof" markdown="1">
<summary>Solution to Exercise 7.22</summary>

Fix counting bijections for the two carriers and invert them to
obtain enumerations. Coordinatewise transport identifies their
product with the natural square, which is countable. Its finite
subsets are therefore countable as well; invert one counting
bijection to enumerate all candidate finite graphs.

Apply the specified least-index recursion. Its invariant says
that every stage is a finite partial Boolean isomorphism, and
each stage is contained in the next. Let $F$ be the union of
the image of this stage assignment on $\omega$.

If two pairs in $F$ have the same first coordinate, put both
pairs in a common finite stage and use its functionality. If
they have the same second coordinate, use its injectivity.
The two enumeration obligations at every successor stage give
$\operatorname{dom}(F)=B$ and $\operatorname{ran}(F)=C$.
For any two source members, their image pairs occur together
at some stage. That finite embedding preserves and reflects
their comparison, and its graph values agree with the union's
values. Thus $F$ is an order bijection of the two Boolean
algebras, hence a Boolean isomorphism.

Only three individual counting bijections were fixed. The
successive splitting and extension choices were specified by
least natural indices, so the theorem uses no internal Choice
or dependent-choice axiom.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, limiting map in Exercise 7.22, p.87.
**Definition:** Union the internal family of all finite stage graphs.
**Rationale:** Every pair assigned at a finite stage survives in this final graph.
**Formalization:** Replacement on omega and Union form an actual set of ordered pairs. -/
noncomputable def booleanBackAndForthMap
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (eB eC eG : V) : V :=
  sUnion (image (booleanBackAndForthStage hB hC eB eC eG) omega)

/-- **Source:** Jech, Chapter 7, finite-stage membership in Exercise 7.22, p.87.
**Statement:** A pair belongs to the final union exactly when it belongs to some natural stage.
**Proof:** Expand membership in the internal image and union.
**Formalization:** The witnessing index belongs to the actual omega. -/
theorem mem_booleanBackAndForthMap {eB eC eG p : V} :
    p ∈ˢ booleanBackAndForthMap hB hC eB eC eG ↔
      ∃ n, n ∈ˢ (omega : V) ∧ p ∈ˢ booleanBackAndForthStage hB hC eB eC eG n := by
  constructor
  · intro hp
    obtain ⟨S, hS, hpS⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hS
    exact ⟨n, hn, hpS⟩
  · rintro ⟨n, hn, hp⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, hp⟩

/-- **Source:** Jech, Chapter 7, constructed isomorphism in Exercise 7.22, p.87.
**Statement:** The specified union graph is a Boolean isomorphism between the two enumerated atomless algebras.
**Proof:** Common stages give functionality, injectivity, and comparison equivalence; the two enumeration requests give the exact full domain and range.
**Formalization:** Proves the internal graph's bijectivity and every Boolean operation law. -/
theorem booleanBackAndForthMap_isomorphism {eB eC eG : V}
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (heB : IsFunctionOnto eB omega B) (heC : IsFunctionOnto eC omega C)
    (heG : IsFunctionOnto eG omega (finiteSubsets (prod B C))) :
    IsBooleanIsomorphism hB hC (booleanBackAndForthMap hB hC eB eC eG) := by
  let F := booleanBackAndForthMap hB hC eB eC eG
  let G := booleanBackAndForthStage hB hC eB eC eG
  have hG : ∀ n, n ∈ˢ (omega : V) → IsFinitePartialBooleanIso hB hC (G n) :=
    fun _ hn => booleanBackAndForthStage_spec hBa hCa heB heC heG hn
  have hGF : ∀ n, n ∈ˢ (omega : V) → G n ⊆ˢ F :=
    fun n hn p hp => mem_booleanBackAndForthMap.mpr ⟨n, hn, hp⟩
  have hdir : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) →
      ∃ k, k ∈ˢ (omega : V) ∧ G n ⊆ˢ G k ∧ G m ⊆ˢ G k :=
    fun _ hn _ hm => booleanBackAndForthStage_directed hBa hCa heB heC heG hn hm
  have hfunc : IsFunction F := by
    constructor
    · intro p hp
      obtain ⟨n, hn, hpn⟩ := mem_booleanBackAndForthMap.mp hp
      exact (hG n hn).embedding.1.function.1.1 p hpn
    · intro x y z hxy hxz
      obtain ⟨n, hn, hnxy⟩ := mem_booleanBackAndForthMap.mp hxy
      obtain ⟨m, hm, hmxz⟩ := mem_booleanBackAndForthMap.mp hxz
      obtain ⟨k, hk, hnk, hmk⟩ := hdir n hn m hm
      exact (hG k hk).embedding.1.function.1.2 x y z (hnk _ hnxy) (hmk _ hmxz)
  have hinj : IsInjective F := by
    intro x y z hxz hyz
    obtain ⟨n, hn, hnxz⟩ := mem_booleanBackAndForthMap.mp hxz
    obtain ⟨m, hm, hmyz⟩ := mem_booleanBackAndForthMap.mp hyz
    obtain ⟨k, hk, hnk, hmk⟩ := hdir n hn m hm
    exact (hG k hk).embedding.2 x y z (hnk _ hnxz) (hmk _ hmyz)
  have hrequests : ∀ n, n ∈ˢ (omega : V) →
      value eB n ∈ˢ dom (G (vsucc n)) ∧ value eC n ∈ˢ ran (G (vsucc n)) := by
    intro n hn
    have hr := (booleanBackAndForthRound_spec hBa hCa heB heC heG (hG n hn) hn).2.2
    simpa only [G, booleanBackAndForthStage_succ eB eC eG hn] using hr
  have hd : dom F = B := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hp⟩ := mem_dom.mp hx
      obtain ⟨n, hn, hpn⟩ := mem_booleanBackAndForthMap.mp hp
      exact (hG n hn).domain_subalgebra.subset x (mem_dom.mpr ⟨y, hpn⟩)
    · intro hx
      obtain ⟨n, hn, hnx⟩ := surjection_value_surjective heB hx
      exact hnx ▸ dom_mono (hGF (vsucc n) (vsucc_mem_omega hn)) _ (hrequests n hn).1
  have hr : ran F = C := by
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hp⟩ := mem_ran.mp hy
      obtain ⟨n, hn, hpn⟩ := mem_booleanBackAndForthMap.mp hp
      exact (hG n hn).embedding.1.function.2.2 y (mem_ran.mpr ⟨x, hpn⟩)
    · intro hy
      obtain ⟨n, hn, hny⟩ := surjection_value_surjective heC hy
      obtain ⟨x, hxy⟩ := mem_ran.mp (hrequests n hn).2
      exact hny ▸ mem_ran.mpr ⟨x, hGF (vsucc n) (vsucc_mem_omega hn) _ hxy⟩
  apply boolean_order_bijection_isomorphism ⟨⟨hfunc, hd, fun y hy => hr ▸ hy⟩, hinj, hr⟩
  intro x hx y hy
  have hpx := pair_value_mem hfunc (hd.symm ▸ hx)
  have hpy := pair_value_mem hfunc (hd.symm ▸ hy)
  obtain ⟨n, hn, hnx⟩ := mem_booleanBackAndForthMap.mp hpx
  obtain ⟨m, hm, hmy⟩ := mem_booleanBackAndForthMap.mp hpy
  obtain ⟨k, hk, hnk, hmk⟩ := hdir n hn m hm
  have hxk := hnk _ hnx
  have hyk := hmk _ hmy
  have hxdom : x ∈ˢ dom (G k) := mem_dom.mpr ⟨value F x, hxk⟩
  have hydom : y ∈ˢ dom (G k) := mem_dom.mpr ⟨value F y, hyk⟩
  have hc := (hG k hk).embedding.order_iff hxdom hydom
  rw [value_eq_of_pair (hG k hk).embedding.1.function.1 hxk,
    value_eq_of_pair (hG k hk).embedding.1.function.1 hyk] at hc
  exact hc

/-- **Source:** Jech, Chapter 7, Exercise 7.22, p.87.
**Statement:** Any two countable atomless Boolean algebras admit an actual Boolean isomorphism.
**Proof:** Enumerate both carriers and the finite subsets of their countable product, then use the constructed back-and-forth union.
**Formalization:** Countability is internal equinumerosity with omega; the conclusion contains an internal bijection preserving all operations.
**Axiom note:** No internal Choice, countable Choice, or dependent Choice is assumed. -/
theorem exercise_7_22
    (hBa : IsAtomlessBooleanAlgebra hB) (hCa : IsAtomlessBooleanAlgebra hC)
    (hBc : CountableSet B) (hCc : CountableSet C) :
    ∃ f, IsBooleanIsomorphism hB hC f := by
  have hprod : CountableSet (prod B C) :=
    (cardinalProduct_congr hBc hCc).trans omega_square_equinumerous
  obtain ⟨eB, heB⟩ := hBc.symm
  obtain ⟨eC, heC⟩ := hCc.symm
  obtain ⟨eG, heG⟩ := (finiteSubsets_countable hprod).symm
  exact ⟨_, booleanBackAndForthMap_isomorphism hBa hCa
    ⟨heB.1, heB.2.2⟩ ⟨heC.1, heC.2.2⟩ ⟨heG.1, heG.2.2⟩⟩

end Jech.Chapter07
