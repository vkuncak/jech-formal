import Jech.Chapter07.BooleanCornerEmbeddings
import Jech.Chapter02.NormalFunctions

/-!
# The countable orbit used by Cantor–Bernstein

The usual Cantor–Bernstein proof follows a point through
successive applications of a composite embedding. In a
sigma-complete Boolean algebra we follow an element in
the same way and take the countable join of its orbit.

For a corner self-embedding $h$ and an initial element
$u$, put $u_0=u$ and $u_{n+1}=h(u_n)$. The internal
omega-sequence and its range are constructed explicitly.
Sigma-completeness supplies

$$d=\sup_{n<\omega}u_n.$$

Removing the first orbit term leaves exactly the image
of the entire orbit under $h$. Since a corner embedding
preserves existing suprema, this gives

$$d=u+h(d).$$

The initial value and corner map determine the sequence by
recursion on the internal set $\omega$. Its range determines
the supremum uniquely.

<details class="proof" markdown="1">
<summary>Proof of the countable fixed-point equation</summary>

The recursion theorem gives a function graph on $\omega$
with the prescribed zero and successor values. Induction
on $\omega$ puts every term in the algebra. Its range is
at most countable because it is an image of $\omega$.

The range equals the union of the singleton initial value
and the image of the range under $h$. In the forward
direction distinguish a zero index from a successor; in the
reverse direction increase the displayed index by one.
The image range has supremum $h(d)$ by the preceding
corner-map theorem. The union therefore has supremum
$u+h(d)$. Since the same range has supremum $d$,
uniqueness gives the equation, including cases where
different orbit terms coincide.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, countable iteration in Exercise 7.28, p.88.
**Definition:** Start at the specified element and repeatedly evaluate the supplied internal graph.
**Rationale:** Provides the uniquely specified finite iterates used by the countable orbit.
**Formalization:** This numeral recursion provides a compatibility comparison with the internal orbit. -/
noncomputable def booleanCornerIterate (f u : V) : Nat → V
  | 0 => u
  | n + 1 => value f (booleanCornerIterate f u n)

/-- **Source:** Jech, Chapter 7, the actual sequence in Exercise 7.28, p.88.
**Definition:** The graph on internal omega of the exact finite-iteration assignment.
**Rationale:** Makes the iteration a set-theoretic sequence with its precise domain.
**Formalization:** The omega recursion theorem produces the sequence graph. -/
noncomputable def booleanCornerSequence (f u : V) : V :=
  omegaIteration (value f) u

/-- **Source:** Jech, Chapter 7, the family summed in Exercise 7.28, p.88.
**Definition:** The internal image of omega under finite iteration.
**Rationale:** Gives the actual countable family to which sigma-completeness applies.
**Formalization:** The next range theorem identifies it exactly with the constructed sequence's range. -/
noncomputable def booleanCornerOrbit (f u : V) : V :=
  image (value (booleanCornerSequence f u)) omega

/-- **Source:** Jech, Chapter 7, iteration carrier bound in Exercise 7.28, p.88.
**Statement:** Every finite iterate of a corner self-embedding stays in the algebra.
**Proof:** Induct using the graph's codomain bound.
**Formalization:** The initial carrier premise is explicit. -/
theorem booleanCornerIterate_mem {f u : V} (hf : IsBooleanCornerEmbedding hB hB f)
    (hu : u ∈ˢ B) (n : Nat) : booleanCornerIterate f u n ∈ˢ B := by
  induction n with
  | zero => exact hu
  | succ n ih => exact function_value_mem hf.function ih

/-- **Source:** Jech, Chapter 7, recursion equations in Exercise 7.28, p.88.
**Statement:** The actual sequence starts at the prescribed element and its next value is the graph image of its current value.
**Proof:** Evaluate the internal omega iteration at zero and at a successor.
**Formalization:** Both equations are stated on the internal omega-domain graph. -/
theorem booleanCornerSequence_equations (f u : V) :
    value (booleanCornerSequence f u) empty = u ∧
      ∀ n, n ∈ˢ (omega : V) →
        value (booleanCornerSequence f u) (vsucc n) = value f (value (booleanCornerSequence f u) n) :=
  ⟨omegaIteration_zero (value f) u, fun _ hn => omegaIteration_succ (value f) u hn⟩

/-- **Source:** Jech, Chapter 7, internal iteration graph in Exercise 7.28, p.88.
**Statement:** The constructed sequence is an actual function from omega into the algebra.
**Proof:** Internal induction and the recursion equations put the value at every index in the carrier.
**Formalization:** Proves the full graph-function assertion, including exact domain. -/
theorem booleanCornerSequence_function {f u : V} (hf : IsBooleanCornerEmbedding hB hB f)
    (hu : u ∈ˢ B) : IsFunctionFrom (booleanCornerSequence f u) omega B := by
  have hs := omegaIteration_sequence (value f) u
  have he := booleanCornerSequence_equations f u
  refine ⟨hs.2.1, hs.2.2, ?_⟩
  intro x hx
  obtain ⟨n, hp⟩ := mem_ran.mp hx
  have hn : n ∈ˢ (omega : V) := hs.2.2 ▸ mem_dom.mpr ⟨x, hp⟩
  rw [← value_eq_of_pair hs.2.1 hp]
  apply natural_induction (fun n => value (booleanCornerSequence f u) n ∈ˢ B) ?_ ?_ hn
  · exact he.1.symm ▸ hu
  · intro n hn ih
    rw [he.2 n hn]
    exact function_value_mem hf.function ih

/-- **Source:** Jech, Chapter 7, numeral bridge in Exercise 7.28, p.88.
**Statement:** Evaluating the internal sequence at a numeral gives exactly the corresponding finite iterate.
**Proof:** Induct on the numeral and use the recursion equations of the internal sequence.
**Formalization:** This is an exact equality between set-valued sequence evaluation and numeral recursion. -/
theorem booleanCornerSequence_value (f u : V) (n : Nat) :
    value (booleanCornerSequence f u) (vnat n) = booleanCornerIterate f u n := by
  have he := booleanCornerSequence_equations f u
  induction n with
  | zero => exact he.1
  | succ n ih =>
    change value (booleanCornerSequence f u) (vsucc (vnat n)) =
      value f (booleanCornerIterate f u n)
    rw [he.2 _ (vnat_mem_omega n), ih]

/-- **Source:** Jech, Chapter 7, the range of the actual orbit sequence, Exercise 7.28, p.88.
**Statement:** The sequence's graph range is exactly the internal orbit family.
**Proof:** Read each graph pair as its displayed finite-iteration value, and conversely use its evaluation pair.
**Formalization:** Provides equality of actual internal sets. -/
theorem booleanCornerSequence_range (f u : V) :
    ran (booleanCornerSequence f u) = booleanCornerOrbit f u := by
  have hs := omegaIteration_sequence (value f) u
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨n, hp⟩ := mem_ran.mp hy
    exact mem_image.mpr ⟨n, hs.2.2 ▸ mem_dom.mpr ⟨y, hp⟩, (value_eq_of_pair hs.2.1 hp).symm⟩
  · intro hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    exact value_mem_ran hs.2.1 (hs.2.2.symm ▸ hn)

/-- **Source:** Jech, Chapter 7, applicability of sigma-completeness in Exercise 7.28, p.88.
**Statement:** The actual orbit family is at most countable.
**Proof:** It is an image of omega.
**Formalization:** Uses the proved internal image-countability theorem, without internal Countable Choice. -/
theorem booleanCornerOrbit_countable (f u : V) : AtMostCountable (booleanCornerOrbit f u) :=
  atMostCountable_image (Or.inr omega_countable) _

/-- **Source:** Jech, Chapter 7, shifting the orbit in Exercise 7.28, p.88.
**Statement:** The orbit is exactly its initial singleton union the image of the orbit under the corner graph.
**Proof:** Distinguish zero and successor in internal omega, and take the successor of an existing index in the reverse direction.
**Formalization:** The identity is between the actual countable families and holds even when orbit values repeat. -/
theorem booleanCornerOrbit_shift (f u : V) :
    booleanCornerOrbit f u = binUnion (sing u) (image (value f) (booleanCornerOrbit f u)) := by
  classical
  have he := booleanCornerSequence_equations f u
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    by_cases hz : n = empty
    · rw [hz, he.1]
      exact mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))
    · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hz
      rw [he.2 m hm]
      exact mem_binUnion.mpr (Or.inr
        (mem_image.mpr ⟨_, mem_image.mpr ⟨m, hm, rfl⟩, rfl⟩))
  · intro hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_image.mpr ⟨empty, empty_mem_omega, (mem_sing.mp hx).trans he.1.symm⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨vsucc n, vsucc_mem_omega hn, (he.2 n hn).symm⟩

/-- **Source:** Jech, Chapter 7, countable orbit sum in Exercise 7.28, p.88.
**Definition:** The uniquely specified supremum of the actual orbit family, when that supremum exists.
**Rationale:** This is the element used to split the two algebras in the Cantor–Bernstein argument.
**Formalization:** Uses established totalized Boolean sum notation; the next theorem proves existence under sigma-completeness. -/
noncomputable def booleanCornerSeries (hB : IsBooleanAlgebraOn B zero one join meet neg) (f u : V) : V :=
  booleanSum hB (booleanCornerOrbit f u)

/-- **Source:** Jech, Chapter 7, the countable supremum in Exercise 7.28, p.88.
**Statement:** In a sigma-complete algebra the series is the supremum of the actual orbit, equivalently of the constructed sequence's range.
**Proof:** Apply sigma-completeness to its carrier bound and proved countability, then the Boolean-sum specification.
**Formalization:** Establishes the actual internal family whose supremum is used. -/
theorem booleanCornerSeries_spec (hc : IsCountablyCompleteBooleanAlgebra hB) {f u : V}
    (hf : IsBooleanCornerEmbedding hB hB f) (hu : u ∈ˢ B) :
    IsBooleanSupremum hB (booleanCornerOrbit f u) (booleanCornerSeries hB f u) ∧
      IsBooleanSupremum hB (ran (booleanCornerSequence f u)) (booleanCornerSeries hB f u) := by
  have hF : booleanCornerOrbit f u ⊆ˢ B :=
    booleanCornerSequence_range f u ▸ (booleanCornerSequence_function hf hu).2.2
  have hs := booleanSum_spec (hc _ hF (booleanCornerOrbit_countable f u)).1
  exact ⟨hs, (booleanCornerSequence_range f u).symm ▸ hs⟩

/-- **Source:** Jech, Chapter 7, the fixed-point equation in the Cantor–Bernstein argument of Exercise 7.28, p.88.
**Statement:** The countable orbit supremum equals the join of its initial value and its image under the corner self-embedding.
**Proof:** The graph preserves the existing orbit supremum; the exact orbit-shift identity and uniqueness of the union supremum give the equation.
**Formalization:** No pairwise disjointness or strict growth of the orbit is assumed, so all boundary cases are retained. -/
theorem booleanCornerSeries_equation (hc : IsCountablyCompleteBooleanAlgebra hB) {f u : V}
    (hf : IsBooleanCornerEmbedding hB hB f) (hu : u ∈ˢ B) :
    booleanCornerSeries hB f u = join u (value f (booleanCornerSeries hB f u)) := by
  have hs := (booleanCornerSeries_spec hc hf hu).1
  have ht := (hB.singleton_supremum hu).union (hf.map_supremum hs)
  rw [← booleanCornerOrbit_shift f u] at ht
  exact hs.unique ht

end Jech.Chapter07

