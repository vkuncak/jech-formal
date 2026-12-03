import Jech.Chapter02.Recursion
import Jech.Chapter01.Finiteness

/-!
# Finite ordinals and sequences

## Counting and arranging

**Definition 2.13, continued.** The members of $\omega$ are the **finite
ordinals**, or **natural numbers**. We have already proved that these are
ordinals and that $\omega$ is the least nonzero limit ordinal. Thus the
natural numbers constructed from an inductive set in Chapter 1 coincide
with the finite initial part of the ordinal hierarchy.

A set $X$ is **finite** when it can be put in bijection with some
$n\in\omega$; otherwise it is **infinite**. The direction in which a
bijection is written makes no difference: reversing its ordered pairs
gives a bijection in the other direction. Consequently this definition
agrees exactly with the finiteness convention already used in Chapter 1.

An ordinal is finite as a set precisely when it lies below $\omega$.
This additional observation connects two uses of the word “finite”: the
position of an ordinal in the ordering, and the number of its members.

<details class="proof" markdown="1">
<summary>Proof of the finiteness agreement</summary>

Every member of $\omega$ is Tarski finite, by Chapter 1, and hence finite
in the bijection sense. Conversely, suppose an ordinal $\alpha$ is
finite but does not belong to $\omega$. Ordinal comparison then gives
$\omega\subseteq\alpha$. Every subset of a finite set is finite: the
identity assignment on the larger set covers the smaller set, so the
finite-image argument from Chapter 1 applies. This would make $\omega$
finite, contradicting its proved infinitude.

</details>
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, Definition 2.13, p. 20.
**Definition:** A finite ordinal is a member of the least nonzero limit
ordinal. **Rationale:** This is the book's natural-number convention.
**Formalization:** The existing internal set `omega` is used. -/
def IsFiniteOrdinal (a : V) : Prop := a ∈ˢ (omega : V)

/-- **Source:** Jech, Chapter 2, Definition 2.13, p. 20.
**Statement:** Every finite ordinal is an ordinal.
**Proof:** Every member of the ordinal omega is an ordinal.
**Formalization:** This explicitly connects the two ordinal predicates. -/
theorem IsFiniteOrdinal.ordinal {a : V} (ha : IsFiniteOrdinal a) :
    IsOrdinal a := ordinal_natural ha

/-- **Source:** Jech, Chapter 2, Definition 2.13, p. 20.
**Statement:** A set is finite exactly when it has an internal bijection
onto a natural number. **Proof:** Invert the bijection in Chapter 1's
definition, in either direction. **Formalization:** Both graph orientations
express the same property without changing the representation of sets. -/
theorem finiteSet_iff_bijection_to_natural {X : V} :
    FiniteSet X ↔ ∃ n, n ∈ˢ (omega : V) ∧ ∃ f, IsBijectionFrom f X n := by
  constructor
  · rintro ⟨n, hn, f, hf⟩
    exact ⟨n, hn, Jech.Chapter01.inverse f, inverse_isBijectionFrom hf⟩
  · rintro ⟨n, hn, f, hf⟩
    exact ⟨n, hn, Jech.Chapter01.inverse f, inverse_isBijectionFrom hf⟩

/-- **Source:** Jech, Chapter 2, Definition 2.13, p. 20, terminology bridge.
**Statement:** An ordinal is finite as a set exactly when it is a finite
ordinal. **Proof:** A natural is Tarski finite. An ordinal not below omega
contains omega, contradicting finiteness inherited by subsets.
**Formalization:** Uses the already proved equivalence of the two finite-set
definitions, with no new numerical representation. -/
theorem IsOrdinal.finiteSet_iff {a : V} (ha : IsOrdinal a) :
    FiniteSet a ↔ IsFiniteOrdinal a := by
  constructor
  · intro hf
    apply Classical.byContradiction
    intro hn
    have hsub : (omega : V) ⊆ˢ a := by
      rcases ha.trichotomy ordinal_omega with h | h | h
      · exact (hn h).elim
      · rw [h]
        exact Subset.refl _
      · exact ha.subset_of_mem h
    exact omega_not_tFinite (tFinite_of_cover (finiteSet_tFinite hf) (fun x : V => x)
      (fun y hy => ⟨y, hsub y hy, rfl⟩))
  · intro hn
    exact finiteSet_iff_tFinite.mpr (tFinite_of_mem_omega hn)

/-!
## A domain records the length

An **infinite sequence** is a function with domain $\omega$. Its values
are written $\langle a_n:n<\omega\rangle$. A **finite sequence of length
$n$** has domain the finite ordinal $n$; that domain already is the set
of positions $\{i:i<n\}$. More generally, a **transfinite sequence of
length $\alpha$** is a function whose domain is the ordinal $\alpha$.

The range may consist of arbitrary sets. To say that a sequence is
**in $X$** adds the condition that every value belongs to $X$. Neither
“sequence” nor “enumeration” requires distinct values. A sequence
enumerates its range because every member of the range occurs as a
value at some position; repetitions are allowed.

We keep the sequence as an actual set of ordered pairs. Its length is
therefore determined by its domain. A class sequence indexed by all
ordinals is a different object: its bounded restrictions are sets, but
the whole ordinal domain is a proper class. The class-recursion theorem
makes this distinction explicit.
-/

/-- **Source:** Jech, Chapter 2, sequences, p. 21.
**Definition:** A sequence of length `a` is a function with domain the
ordinal `a`. **Rationale:** Length is an internal ordinal domain.
**Formalization:** The sequence itself is a set-coded graph in `V`. -/
def IsSequence (s a : V) : Prop :=
  IsOrdinal a ∧ IsFunction s ∧ dom s = a

/-- **Source:** Jech, Chapter 2, infinite sequences, p. 21.
**Definition:** An infinite sequence has domain omega.
**Rationale:** It has one value at every natural-number position.
**Formalization:** No external Lean stream replaces the graph. -/
def IsInfiniteSequence (s : V) : Prop := IsSequence s omega

/-- **Source:** Jech, Chapter 2, finite sequences, p. 21.
**Definition:** A finite sequence has some natural number as its length.
**Rationale:** The natural number is precisely the set of its earlier
positions. **Formalization:** The length witness belongs to internal omega. -/
def IsFiniteSequence (s : V) : Prop :=
  ∃ n, n ∈ˢ (omega : V) ∧ IsSequence s n

/-- **Source:** Jech, Chapter 2, transfinite sequences, p. 21.
**Definition:** A transfinite sequence is a function with ordinal domain.
**Rationale:** Its length can be recovered from the graph.
**Formalization:** The domain and ordinal predicate are both internal-set
constructions. -/
def IsTransfiniteSequence (s : V) : Prop :=
  IsFunction s ∧ IsOrdinal (dom s)

/-- **Source:** Jech, Chapter 2, a sequence in a set, p. 21.
**Definition:** A sequence in `X` of length `a` is a function from the
ordinal `a` into `X`. **Rationale:** This adds the range requirement to
the sequence notion. **Formalization:** The range need not exhaust `X`. -/
def IsSequenceIn (s a X : V) : Prop :=
  IsOrdinal a ∧ IsFunctionFrom s a X

/-- **Source:** Jech, Chapter 2, sequence length terminology, p. 21.
**Statement:** A graph is a transfinite sequence exactly when it is a
sequence of its own domain length. **Proof:** Unpack the definitions.
**Formalization:** No length is supplied independently of the graph. -/
theorem transfiniteSequence_iff {s : V} :
    IsTransfiniteSequence s ↔ IsSequence s (dom s) := by
  exact ⟨fun h => ⟨h.2, h.1, rfl⟩, fun h => ⟨h.2.1, h.1⟩⟩

/-- **Source:** Jech, Chapter 2, enumeration of the range, p. 21.
**Statement:** Every value in the range of a sequence occurs at a position
below its length, and conversely. **Proof:** A range member has a graph pair;
functionality identifies its output with evaluation.
**Formalization:** The equivalence permits repetitions. -/
theorem sequence_enumerates_range {s a y : V} (hs : IsSequence s a) :
    y ∈ˢ ran s ↔ ∃ i, i ∈ˢ a ∧ value s i = y := by
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    exact ⟨i, hs.2.2 ▸ mem_dom.mpr ⟨y, hi⟩, value_eq_of_pair hs.2.1 hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact value_mem_ran hs.2.1 (hs.2.2.symm ▸ hi)

/-- **Source:** Jech, Chapter 2, earlier histories of sequences, pp. 21–22.
**Statement:** Restricting a sequence to a smaller ordinal gives a sequence
of that shorter length. **Proof:** Restriction preserves functionality and
has exactly the restricting domain when this is a subset of the old one.
**Formalization:** Uses the set-coded restriction operation. -/
theorem IsSequence.restrict {s a b : V} (hs : IsSequence s a)
    (hb : b ∈ˢ a) : IsSequence (Jech.Chapter01.restrict s b) b := by
  refine ⟨hs.1.mem hb, restrict_isFunction hs.2.1 b, ?_⟩
  apply dom_restrict_eq_of_subset
  rw [hs.2.2]
  exact hs.1.subset_of_mem hb

/-!
## Appending one term

If $s$ has length $\alpha$, appending a set $x$ produces the sequence

$$s^\frown x=s\cup\{(\alpha,x)\}.$$

The new position is exactly $\alpha$. It was absent from the old domain
because $\alpha\notin\alpha$, and the new domain is $\alpha+1$.
All earlier values stay the same; the value at $\alpha$ is $x$.

<details class="proof" markdown="1">
<summary>Proof of the append laws</summary>

All old graph members are ordered pairs, as is the one new member.
Two old pairs with the same first coordinate have equal second
coordinates because $s$ is a function. An old pair cannot conflict with
the new pair: that would put $\alpha$ in the old domain $\alpha$.
Thus the enlarged graph is a function. Its first coordinates are exactly
the old positions together with $\alpha$, so its domain is
$\alpha\cup\{\alpha\}$. The claimed evaluations follow from the
corresponding graph pairs.

</details>
-/

/-- **Source:** Jech, Chapter 2, sequence concatenation with one term, p. 21.
**Definition:** Append at position `a` by adjoining the pair `(a,x)`.
**Rationale:** For a sequence of length `a`, this is the book's append
operation. **Formalization:** The graph is literally the displayed union. -/
noncomputable def sequenceAppend (s a x : V) : V :=
  binUnion s (sing (kpair a x))

/-- **Source:** Jech, Chapter 2, sequence concatenation with one term, p. 21.
**Statement:** The appended graph contains exactly the old pairs and the
new pair. **Proof:** Expand union and singleton membership.
**Formalization:** Pair injectivity identifies the two coordinates. -/
theorem kpair_mem_sequenceAppend {s a x i y : V} :
    kpair i y ∈ˢ sequenceAppend s a x ↔
      kpair i y ∈ˢ s ∨ (i = a ∧ y = x) := by
  rw [sequenceAppend, mem_binUnion, mem_sing]
  exact or_congr Iff.rfl ordered_pair_eq_iff

/-- **Source:** Jech, Chapter 2, sequence concatenation with one term, p. 21.
**Statement:** Appending a term to a sequence of length `a` gives a sequence
of length `a+1`. **Proof:** The new input is not in the old domain, so
adjoining its pair preserves functionality and extends the domain by one.
**Formalization:** Non-self-membership follows from ordinal well-ordering. -/
theorem IsSequence.append {s a : V} (hs : IsSequence s a) (x : V) :
    IsSequence (sequenceAppend s a x) (vsucc a) := by
  refine ⟨hs.1.succ, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases mem_binUnion.mp hp with hp | hp
    · exact hs.2.1.1 p hp
    · exact ⟨a, x, mem_sing.mp hp⟩
  · intro i y z hy hz
    rcases kpair_mem_sequenceAppend.mp hy with hys | ⟨hia, hyx⟩
    · rcases kpair_mem_sequenceAppend.mp hz with hzs | ⟨hia, _⟩
      · exact hs.2.1.2 i y z hys hzs
      · have hi : i ∈ˢ a := hs.2.2 ▸ mem_dom.mpr ⟨y, hys⟩
        rw [hia] at hi
        exact (hs.1.not_mem_self hi).elim
    · rcases kpair_mem_sequenceAppend.mp hz with hzs | ⟨_, hzx⟩
      · have hi : i ∈ˢ a := hs.2.2 ▸ mem_dom.mpr ⟨z, hzs⟩
        rw [hia] at hi
        exact (hs.1.not_mem_self hi).elim
      · exact hyx.trans hzx.symm
  · apply ext
    intro i
    constructor
    · intro hi
      obtain ⟨y, hy⟩ := mem_dom.mp hi
      rcases kpair_mem_sequenceAppend.mp hy with hy | ⟨he, _⟩
      · exact mem_vsucc.mpr (Or.inl (hs.2.2 ▸ mem_dom.mpr ⟨y, hy⟩))
      · exact mem_vsucc.mpr (Or.inr he)
    · intro hi
      rcases mem_vsucc.mp hi with hi | rfl
      · exact mem_dom.mpr ⟨value s i, kpair_mem_sequenceAppend.mpr
          (Or.inl (pair_value_mem hs.2.1 (hs.2.2.symm ▸ hi)))⟩
      · exact mem_dom.mpr ⟨x, kpair_mem_sequenceAppend.mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Source:** Jech, Chapter 2, sequence concatenation, p. 21.
**Statement:** Appending preserves each earlier value.
**Proof:** Its old evaluation pair remains in the enlarged graph.
**Formalization:** The position is required to lie in the old domain. -/
theorem value_sequenceAppend_of_mem {s a i : V} (hs : IsSequence s a)
    (x : V) (hi : i ∈ˢ a) : value (sequenceAppend s a x) i = value s i :=
  value_eq_of_pair (hs.append x).2.1 (kpair_mem_sequenceAppend.mpr
    (Or.inl (pair_value_mem hs.2.1 (hs.2.2.symm ▸ hi))))

/-- **Source:** Jech, Chapter 2, sequence concatenation, p. 21.
**Statement:** The value at the newly appended position is the appended
term. **Proof:** Use the new graph pair and the proved functionality.
**Formalization:** The argument does not assume an evaluation outside the
old domain. -/
theorem value_sequenceAppend_last {s a : V} (hs : IsSequence s a) (x : V) :
    value (sequenceAppend s a x) a = x :=
  value_eq_of_pair (hs.append x).2.1
    (kpair_mem_sequenceAppend.mpr (Or.inr ⟨rfl, rfl⟩))

/-!
## Supremum as the union of the range

For an ordinal-valued sequence $s$, its supremum is

$$\sup_{\xi<\alpha}s(\xi)=\bigcup\operatorname{ran}(s).$$

It is an ordinal, it contains every term as a subset, and it is contained
in any common upper bound. These properties hold even for an empty
sequence. Calling this supremum a **limit of a sequence**, as in
Definition 2.17, adds the book's hypotheses: a nonzero limit length and
nondecreasing values. Keeping the general supremum operation available
also makes later recursive definitions concise.

<details class="proof" markdown="1">
<summary>Proof of the supremum properties</summary>

A member of the union belongs to some member of the range, hence to
some value of the sequence. This proves both directions of the
membership formula. Each value is therefore a subset of the union.
If every value is a subset of $\beta$, every member of the union lies
in $\beta$ as well. Conversely, if the union is a subset of $\beta$,
so is every value. Finally, a union of a set of ordinals is an ordinal,
by the earlier ordinal-union theorem.

</details>
-/

/-- **Source:** Jech, Chapter 2, suprema in Definition 2.17, p. 23.
**Definition:** The supremum of a set-coded sequence is the union of its
range. **Rationale:** For ordinal values this is their least ordinal upper
bound. **Formalization:** The operation is total, with ordinal hypotheses
stated in its theorems. -/
noncomputable def sequenceSup (s : V) : V := sUnion (ran s)

/-- **Source:** Jech, Chapter 2, range and supremum of a sequence, pp. 21, 23.
**Statement:** The range of the graph of an assignment is its Replacement
image. **Proof:** The same assigned outputs characterize both sets.
**Formalization:** This bridges class assignments and bounded sequence graphs. -/
theorem ran_graph_eq_image (A : V) (F : V → V) :
    ran (graph A F) = image F A := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := mem_ran.mp hy
    obtain ⟨hxA, he⟩ := kpair_mem_graph.mp hx
    exact mem_image.mpr ⟨x, hxA, he⟩
  · intro hy
    obtain ⟨x, hxA, he⟩ := mem_image.mp hy
    exact mem_ran.mpr ⟨x, kpair_mem_graph.mpr ⟨hxA, he⟩⟩

/-- **Source:** Jech, Chapter 2, suprema in Definition 2.17, p. 23.
**Statement:** The supremum of a graph is the union of the assignment's
image. **Proof:** Replace the range by the proved image formula.
**Formalization:** Both sides are sets in the original universe. -/
theorem sequenceSup_graph (A : V) (F : V → V) :
    sequenceSup (graph A F) = sUnion (image F A) := by
  rw [sequenceSup, ran_graph_eq_image]

/-- **Source:** Jech, Chapter 2, suprema in Definition 2.17, p. 23.
**Statement:** A member of a sequence supremum belongs to some sequence
value. **Proof:** Unpack union and range membership, and identify the output
with evaluation. **Formalization:** Domain membership is retained explicitly. -/
theorem mem_sequenceSup {s z : V} (hs : IsFunction s) :
    z ∈ˢ sequenceSup s ↔ ∃ i, i ∈ˢ dom s ∧ z ∈ˢ value s i := by
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnion.mp hz
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    exact ⟨i, mem_dom.mpr ⟨y, hi⟩, (value_eq_of_pair hs hi).symm ▸ hzy⟩
  · rintro ⟨i, hi, hz⟩
    exact mem_sUnion.mpr ⟨value s i, value_mem_ran hs hi, hz⟩

/-- **Source:** Jech, Chapter 2, suprema in Definition 2.17, p. 23.
**Statement:** A sequence with ordinal range has an ordinal supremum.
**Proof:** Apply the theorem on unions of sets of ordinals.
**Formalization:** Neither monotonicity nor nonempty domain is needed. -/
theorem ordinal_sequenceSup {s : V}
    (hs : ∀ a, a ∈ˢ ran s → IsOrdinal a) : IsOrdinal (sequenceSup s) :=
  ordinal_union hs

/-- **Source:** Jech, Chapter 2, suprema in Definition 2.17, p. 23.
**Statement:** Each value is a subset of the sequence supremum.
**Proof:** It is a member of the range and hence a subset of its union.
**Formalization:** The value's input must lie in the graph domain. -/
theorem value_subset_sequenceSup {s i : V} (hs : IsFunction s)
    (hi : i ∈ˢ dom s) : value s i ⊆ˢ sequenceSup s :=
  subset_union_of_mem (value_mem_ran hs hi)

/-- **Source:** Jech, Chapter 2, suprema in Definition 2.17, p. 23.
**Statement:** A bound contains the supremum exactly when it contains
every sequence value. **Proof:** Use the membership formula in one direction
and the inclusion of every term in the supremum in the other.
**Formalization:** This is the least-upper-bound property stated as inclusion. -/
theorem sequenceSup_subset_iff {s b : V} (hs : IsFunction s) :
    sequenceSup s ⊆ˢ b ↔ ∀ i, i ∈ˢ dom s → value s i ⊆ˢ b := by
  constructor
  · intro hb i hi z hz
    exact hb z (value_subset_sequenceSup hs hi z hz)
  · intro hb z hz
    obtain ⟨i, hi, hzi⟩ := (mem_sequenceSup hs).mp hz
    exact hb i hi z hzi

end Jech.Chapter02
