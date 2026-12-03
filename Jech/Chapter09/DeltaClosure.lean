import Jech.Chapter09.DeltaBounds
import Jech.Chapter08.ClosurePoints
import Jech.Chapter08.Trace

/-!
# Closure points for a sequence of small sets

The pressing-down proof of the delta lemma needs a coherent
ordering of the sets. Suppose $\langle X_i:i<\lambda\rangle$
is a sequence of subsets of a regular uncountable cardinal
$\lambda$, and every $X_i$ has size below $\lambda$.
Each $X_i$ is bounded in $\lambda$. Record its ordinal
supremum in the actual function $i\mapsto\bigcup X_i$.

The closure points of this function form a club. At any such
point $\alpha$, every earlier set lies below $\alpha$:

$$i<\alpha\quad\Longrightarrow\quad X_i\subseteq\alpha.$$

This is the separation property used later. If two chosen
indices satisfy $i<j$ and their initial traces have a common
value $R$, then $X_i\subseteq j$, so any point of
$X_i\cap X_j$ belongs to $X_j\cap j=R$. Conversely, the
common trace lies in both sets. Thus their intersection is
exactly the proposed root.

<details class="proof" markdown="1">
<summary>Proof of the closure and intersection mechanisms</summary>

Regularity says that a smaller subset has supremum below
$\lambda$, so the supremum assignment is a self-function
of $\lambda$. The proved closure-point theorem makes its
closure set club. If $x\in X_i$, then the ordinal $x$ is
at most $\bigcup X_i$; at a closure point above $i$, that
supremum is strictly below the closure point. Hence $x$ is
below the same point.

For the intersection assertion, a point in both $X_i$ and
$X_j$ lies below the later index and so lies in its initial
trace. Equality of the two traces puts every root point in
both sets. The opposite ordering of two distinct indices is
handled by symmetry of intersection.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 9, the stationary thinning in Theorem 9.19 and Exercise 9.10, pp.118,123.
**Definition:** The small-set closure club is the closure-point set of the actual sequence of ordinal suprema of the input sets.
**Rationale:** Closure ensures that every earlier set lies below the current ordinal index.
**Formalization:** The supremum assignment is an actual graph; the club carrier is the existing bounded Separation closure set. -/
noncomputable def smallSetClosureClub (l f : V) : V :=
  closurePoints l (graph l (fun i => sUnion (value f i)))

/-- **Source:** Jech, Chapter 9, club preparation for Theorem 9.19 and Exercise 9.10, pp.118,123.
**Statement:** The closure set of a sequence of smaller subsets of a regular uncountable cardinal is club in that cardinal.
**Proof:** Every set has bounded supremum by regularity, so its supremum graph is a self-function; apply the checked closure-point club theorem.
**Formalization:** Uses internal cardinal comparison and actual graph domains, with no new simultaneous selection. -/
theorem smallSetClosureClub_isClub {l f : V} (hl : IsRegularCardinal l)
    (hu : (omega : V) ∈ˢ l) (hf : IsFunctionFrom f l (power l))
    (hsmall : ∀ i, i ∈ˢ l → CardinalLT (value f i) l) :
    IsClub l (smallSetClosureClub l f) := by
  have hlim := infinite_cardinal_isLimit hl.1
    ((ordinal_infinite_iff_omega_subset hl.1.ordinal).mpr hl.2.1)
  apply closurePoints_isClub hl hu
  apply graph_isFunctionFrom
  intro i hi
  have hs : CardinalLT (value f i) (cofinality l) := hl.2.2.symm ▸ hsmall i hi
  exact (small_subset_bounded hlim (ne_empty_of_mem hu)
    (mem_power.mp (function_value_mem hf hi)) hs).2

/-- **Source:** Jech, Chapter 9, ordered separation in the pressing-down delta proof, pp.118,123.
**Statement:** At a small-set closure point, every set with an earlier index is contained in that point.
**Proof:** Its supremum is below the closure point, and every ordinal member is at most that supremum.
**Formalization:** The pointwise closure law concerns the exact values of the internal set sequence. -/
theorem smallSetClosureClub_earlier {l f a i : V} (hl : IsOrdinal l)
    (hf : IsFunctionFrom f l (power l)) (ha : a ∈ˢ smallSetClosureClub l f) (hi : i ∈ˢ a) :
    value f i ⊆ˢ a := by
  have ha' := mem_closurePoints.mp ha
  have hil : i ∈ˢ l := hl.transitive a i ha'.1 hi
  have hsup := ha'.2 i hi
  rw [value_graph_on l (fun j => sUnion (value f j)) hil] at hsup
  intro x hx
  have hxl := mem_power.mp (function_value_mem hf hil) x hx
  exact ordinal_le_lt_mem (hl.mem hxl) ((hl.mem ha'.1).mem hsup) (hl.mem ha'.1)
    (subset_union_of_mem hx) hsup

/-- **Source:** Jech, Chapter 9, the final intersection argument in Theorem 9.19 and Exercise 9.10, pp.118,123.
**Statement:** If all chosen initial traces are one root and each earlier chosen set lies below every later chosen index, the value family has that common root.
**Proof:** Compare distinct index ordinals; the earlier set forces every intersection point into the later initial trace, and both trace equalities contain the root.
**Formalization:** Distinct output sets imply distinct indices even when the full sequence is not injective. -/
theorem deltaRoot_of_equal_initial_traces {l f I R : V} (hl : IsOrdinal l) (hI : I ⊆ˢ l)
    (htrace : ∀ i, i ∈ˢ I → inter (value f i) i = R)
    (hearlier : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ∈ˢ j → value f i ⊆ˢ j) :
    HasDeltaRoot (image (value f) I) R := by
  have hpair : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ∈ˢ j →
      inter (value f i) (value f j) = R := by
    intro i hi j hj hij
    apply ext
    intro x
    constructor
    · intro hx
      have hx' := mem_inter.mp hx
      exact htrace j hj ▸ mem_inter.mpr ⟨hx'.2, hearlier i hi j hj hij x hx'.1⟩
    · intro hx
      exact mem_inter.mpr ⟨(mem_inter.mp ((htrace i hi).symm ▸ hx)).1,
        (mem_inter.mp ((htrace j hj).symm ▸ hx)).1⟩
  intro X hX Y hY hne
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hY
  rcases (hl.mem (hI i hi)).trichotomy (hl.mem (hI j hj)) with hij | he | hji
  · exact hpair i hi j hj hij
  · exact (hne (congrArg (value f) he)).elim
  · exact (inter_comm _ _).trans (hpair j hj i hi hji)

end Jech.Chapter09
