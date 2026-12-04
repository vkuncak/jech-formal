import Jech.Chapter04.CantorSpace
import Jech.Chapter04.UnaryOrdinalArithmetic

/-!
# Arithmetic of the unary block code

## Zeros followed by a separator

To turn a natural sequence into a binary sequence, replace an entry
$n$ by the block $0^n1$: $n$ zeros followed by a one. The ones mark
the ends of the blocks. Conversely, a binary sequence with infinitely
many ones can be read block by block, counting the zeros before each
successive one.

This code is useful for equation (4.10). A Baire prefix $s$ of length
$k$ becomes a binary prefix of length

$$L(s)=\sum_{i<k}(s(i)+1).$$

Under fair binary weights its cylinder therefore has weight
$2^{-L(s)}=\prod_{i<k}2^{-(s(i)+1)}$, the product displayed in
the source. The construction here establishes the coding laws;
the measure construction separately proves that these weights extend
to an actual measure.

Finite-ordinal histories construct the unary graphs and determine
their exact prefix lengths. The numerical offsets below agree with
those histories at every natural numeral. This comparison supplies
the exponents in the cylinder probability formula.

<details class="proof" markdown="1">
<summary>Offsets, separators, and canonical decoding</summary>

Let $L_0=0$ and $L_{n+1}=L_n+a(n)+1$. The $n$-th separator is
at position $L_n+a(n)$, and the positions in its block run from
$L_n$ through that separator. The offsets increase strictly, satisfy
$L_n\geq n$, and partition all natural positions into finite blocks.

For decoding, take the least position of a one at or after the
current starting point, count the intervening positions, and restart
immediately after that one. Leastness determines each stage uniquely.
There is no simultaneous arbitrary choice of separators. On inputs
without a later one, the totalized arithmetic returns a zero-length
run; this convention is irrelevant on the intended infinitely-many-ones
carrier.

</details>
-/

namespace Jech.Chapter04

private theorem natural_predicate_least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := h
  have aux : ∀ n, P n → ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hsmall : ∃ k, k < n ∧ P k
      · obtain ⟨k, hkn, hk⟩ := hsmall
        exact ih k hkn hk
      · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun hmn => hsmall ⟨m, hmn, hm⟩)⟩
  exact aux n hn

private theorem increasing_steps_mono (L : Nat → Nat) (hstep : ∀ n, L n < L (n + 1))
    {m n : Nat} (hmn : m ≤ n) : L m ≤ L n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (hstep _))

private theorem increasing_steps_lower (L : Nat → Nat) (hstep : ∀ n, L n < L (n + 1))
    (n : Nat) : n ≤ L n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have h := hstep n; omega

private theorem increasing_steps_interval (L : Nat → Nat) (hz : L 0 = 0)
    (hstep : ∀ n, L n < L (n + 1)) (m : Nat) :
    ∃ n, L n ≤ m ∧ m < L (n + 1) := by
  induction m with
  | zero => exact ⟨0, by omega, by have h := hstep 0; omega⟩
  | succ m ih =>
    obtain ⟨n, hn, hm⟩ := ih
    by_cases hnext : m + 1 < L (n + 1)
    · exact ⟨n, by omega, hnext⟩
    · exact ⟨n + 1, by omega, by have h := hstep (n + 1); omega⟩

/-- **Source:** Jech, Chapter 4, explicit unary coding supporting equation (4.10), p.44.
**Definition:** The offset after n entries is the sum of the first n block lengths, each digit plus one.
**Rationale:** The added one counts the separator at the end of every block.
**Formalization:** A natural recursion computes the lengths later realized as internal finite ordinals. -/
def unaryOffset (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => unaryOffset a n + a n + 1

/-- **Source:** Jech, Chapter 4, unary prefix length for equation (4.10), p.44.
**Statement:** The empty prefix has length zero, and adjoining one entry adds its value plus one.
**Proof:** Evaluate the two primitive recursion clauses.
**Formalization:** These are exact numerical identities for the later internal domain lengths. -/
theorem unaryOffset_equations (a : Nat → Nat) (n : Nat) :
    unaryOffset a 0 = 0 ∧ unaryOffset a (n + 1) = unaryOffset a n + a n + 1 := ⟨rfl, rfl⟩

/-- **Source:** Jech, Chapter 4, unary-block boundaries, p.44.
**Statement:** Every successive block endpoint strictly exceeds the previous one.
**Proof:** Each block has at least its terminating separator.
**Formalization:** Covers a digit equal to zero. -/
theorem unaryOffset_step (a : Nat → Nat) (n : Nat) : unaryOffset a n < unaryOffset a (n + 1) := by
  rw [(unaryOffset_equations a n).2]
  omega

/-- **Source:** Jech, Chapter 4, ordering unary-block boundaries, p.44.
**Statement:** The cumulative unary length is monotone in the number of entries.
**Proof:** Iterate the strict successor growth of offsets.
**Formalization:** The argument compares natural positions of finite internal graphs. -/
theorem unaryOffset_mono (a : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    unaryOffset a m ≤ unaryOffset a n := increasing_steps_mono _ (unaryOffset_step a) h

/-- **Source:** Jech, Chapter 4, unbounded unary lengths, p.44.
**Statement:** The unary length of n entries is at least n.
**Proof:** Every entry contributes at least one position.
**Formalization:** This supplies a finite input prefix long enough for any requested output prefix. -/
theorem unaryOffset_lower (a : Nat → Nat) (n : Nat) : n ≤ unaryOffset a n :=
  increasing_steps_lower _ (unaryOffset_step a) n

/-- **Source:** Jech, Chapter 4, locating a position in a unary block, p.44.
**Statement:** Every natural position lies between two successive unary offsets.
**Proof:** The consecutive increasing intervals cover zero and extend to each successor position.
**Formalization:** No infinite choice of block indices is used. -/
theorem unaryOffset_interval (a : Nat → Nat) (m : Nat) :
    ∃ n, unaryOffset a n ≤ m ∧ m < unaryOffset a (n + 1) :=
  increasing_steps_interval _ rfl (unaryOffset_step a) m

/-- **Source:** Jech, Chapter 4, separators in the unary code for equation (4.10), p.44.
**Definition:** A position contains a one exactly when it is the last position of some unary block.
**Rationale:** All other positions contain zero.
**Formalization:** This predicate will define a binary-valued internal graph by Separation and Replacement. -/
def UnaryPosition (a : Nat → Nat) (m : Nat) : Prop :=
  ∃ n, m = unaryOffset a n + a n

/-- **Source:** Jech, Chapter 4, exact unary block shape, p.44.
**Statement:** Within one block, its only separator is its last position.
**Proof:** Earlier separators precede the block and later separators follow it, by offset monotonicity.
**Formalization:** Establishes the actual zero-run followed by one pattern. -/
theorem unaryPosition_in_block (a : Nat → Nat) {n m : Nat}
    (hlo : unaryOffset a n ≤ m) (hhi : m < unaryOffset a (n + 1)) :
    UnaryPosition a m ↔ m = unaryOffset a n + a n := by
  constructor
  · rintro ⟨k, he⟩
    have hkn : k = n := by
      rcases Nat.lt_trichotomy k n with h | h | h
      · have hm := unaryOffset_mono a (Nat.succ_le_of_lt h)
        rw [(unaryOffset_equations a k).2] at hm
        omega
      · exact h
      · have hm := unaryOffset_mono a (Nat.succ_le_of_lt h)
        change unaryOffset a (n + 1) ≤ unaryOffset a k at hm
        omega
    exact hkn ▸ he
  · exact fun he => ⟨n, he⟩

/-- **Source:** Jech, Chapter 4, range of the unary code, p.44.
**Statement:** There is a unary separator at or beyond every natural position.
**Proof:** The separator of block n occurs at a position at least n.
**Formalization:** Proves infinitely many ones rather than merely a nonempty binary output. -/
theorem unaryPosition_unbounded (a : Nat → Nat) (m : Nat) :
    ∃ k, m ≤ k ∧ UnaryPosition a k :=
  ⟨unaryOffset a m + a m, by have h := unaryOffset_lower a m; omega, m, rfl⟩

/-- **Source:** Jech, Chapter 4, canonical decoding of unary blocks, p.44.
**Definition:** Take the least marked position at or after the starting position, or return the starting position if there is none.
**Rationale:** Least positions make the decoder deterministic.
**Formalization:** The least natural is uniquely specified; the totalized fallback is irrelevant on sequences with infinitely many marks. -/
noncomputable def unaryNextPosition (P : Nat → Prop) (k : Nat) : Nat := by
  classical
  exact if h : ∃ m, k ≤ m ∧ P m then
    Classical.choose (natural_predicate_least (fun m => k ≤ m ∧ P m) h) else k

/-- **Source:** Jech, Chapter 4, least-separator decoding, p.44.
**Statement:** When a later marked position exists, the next position is marked, is at least the start, and is no larger than any other eligible mark.
**Proof:** Read the defining least-natural specification.
**Formalization:** The theorem records the minimum property needed to exclude skipped separators. -/
theorem unaryNextPosition_spec {P : Nat → Prop} {k : Nat} (h : ∃ m, k ≤ m ∧ P m) :
    k ≤ unaryNextPosition P k ∧ P (unaryNextPosition P k) ∧
      ∀ m, k ≤ m → P m → unaryNextPosition P k ≤ m := by
  classical
  rw [unaryNextPosition, dite_eq_left h]
  have hs := Classical.choose_spec (natural_predicate_least (fun m => k ≤ m ∧ P m) h)
  exact ⟨hs.1.1, hs.1.2, fun m hm hP => hs.2 m ⟨hm, hP⟩⟩

/-- **Source:** Jech, Chapter 4, totalized unary decoding, p.44.
**Statement:** The next-position operation never moves before its starting position.
**Proof:** Use the least-position bound if a mark exists, and equality in the fallback case.
**Formalization:** Holds even on binary sequences outside the intended coding range. -/
theorem unaryNextPosition_ge (P : Nat → Prop) (k : Nat) : k ≤ unaryNextPosition P k := by
  classical
  by_cases h : ∃ m, k ≤ m ∧ P m
  · exact (unaryNextPosition_spec h).1
  · rw [unaryNextPosition, dite_eq_right h]
    exact Nat.le_refl _

/-- **Source:** Jech, Chapter 4, decoding an encoded block, p.44.
**Statement:** Starting at a unary block boundary finds exactly that block's terminal separator.
**Proof:** The terminal position is an eligible mark, and the minimum cannot be any other marked position within the block.
**Formalization:** This is the key local inverse law for the run-length decoder. -/
theorem unaryNextPosition_encoded (a : Nat → Nat) (n : Nat) :
    unaryNextPosition (UnaryPosition a) (unaryOffset a n) = unaryOffset a n + a n := by
  have hs := unaryNextPosition_spec
    (show ∃ m, unaryOffset a n ≤ m ∧ UnaryPosition a m from
      ⟨unaryOffset a n + a n, by omega, n, rfl⟩)
  have hle := hs.2.2 (unaryOffset a n + a n) (by omega) ⟨n, rfl⟩
  exact (unaryPosition_in_block a hs.1 (by
    rw [(unaryOffset_equations a n).2]
    omega)).mp hs.2.1

/-- **Source:** Jech, Chapter 4, successive unary decoding starts, p.44.
**Definition:** The decoder begins at zero and restarts immediately after each least next marked position.
**Rationale:** Each restart removes one complete zero-run and its separator.
**Formalization:** Primitive natural recursion determines all stages without countable Choice. -/
noncomputable def unaryDecodeStart (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => unaryNextPosition P (unaryDecodeStart P n) + 1

/-- **Source:** Jech, Chapter 4, unary run lengths, p.44.
**Definition:** A decoded entry counts the positions between its starting point and its next separator.
**Rationale:** These are precisely the zeros in the corresponding unary block.
**Formalization:** Natural subtraction is exact because the next-position lower bound has been proved. -/
noncomputable def unaryRun (P : Nat → Prop) (n : Nat) : Nat :=
  unaryNextPosition P (unaryDecodeStart P n) - unaryDecodeStart P n

/-- **Source:** Jech, Chapter 4, decoding stage growth, p.44.
**Statement:** Decoder starting positions strictly increase and eventually exceed every finite bound.
**Proof:** The next mark is no earlier than the current start, and the restart adds one.
**Formalization:** The statement also holds for the totalized fallback convention. -/
theorem unaryDecodeStart_step (P : Nat → Prop) (n : Nat) :
    unaryDecodeStart P n < unaryDecodeStart P (n + 1) := by
  change unaryDecodeStart P n < unaryNextPosition P (unaryDecodeStart P n) + 1
  have h := unaryNextPosition_ge P (unaryDecodeStart P n)
  omega

/-- **Source:** Jech, Chapter 4, re-encoding decoded lengths, p.44.
**Statement:** The cumulative lengths of the decoded runs are exactly the decoder's starting positions.
**Proof:** Induct through the two recursions and cancel the exact natural subtraction.
**Formalization:** This equality aligns every encoded block with its original binary positions. -/
theorem unaryOffset_decode (P : Nat → Prop) (n : Nat) :
    unaryOffset (unaryRun P) n = unaryDecodeStart P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(unaryOffset_equations _ n).2, ih]
    unfold unaryRun
    change _ = unaryNextPosition P (unaryDecodeStart P n) + 1
    have h := unaryNextPosition_ge P (unaryDecodeStart P n)
    omega

/-- **Source:** Jech, Chapter 4, unary decoding inverse, p.44.
**Statement:** Decoding the unary separator positions of a natural sequence recovers its entries.
**Proof:** The decoder starts at the original block boundaries and its next separator is the original block endpoint.
**Formalization:** The conclusion is pointwise equality of natural digits before transport to internal graphs. -/
theorem unaryRun_encode (a : Nat → Nat) (n : Nat) : unaryRun (UnaryPosition a) n = a n := by
  have hstart : ∀ n, unaryDecodeStart (UnaryPosition a) n = unaryOffset a n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change unaryNextPosition (UnaryPosition a) (unaryDecodeStart (UnaryPosition a) n) + 1 = _
      rw [ih, unaryNextPosition_encoded, (unaryOffset_equations a n).2]
  unfold unaryRun
  rw [hstart, unaryNextPosition_encoded]
  omega

/-- **Source:** Jech, Chapter 4, range characterization of unary coding, p.44.
**Statement:** Re-encoding the decoded runs of an unbounded marked sequence recovers exactly its marked positions.
**Proof:** Every decoder mark is original; conversely locate an original mark between two decoder starts and use leastness to identify it with that interval's terminal mark.
**Formalization:** Unboundedness is the precise infinitely-many-ones hypothesis. -/
theorem unaryPosition_decode {P : Nat → Prop} (hP : ∀ k, ∃ m, k ≤ m ∧ P m) (m : Nat) :
    UnaryPosition (unaryRun P) m ↔ P m := by
  constructor
  · rintro ⟨n, he⟩
    rw [unaryOffset_decode] at he
    have hg := unaryNextPosition_ge P (unaryDecodeStart P n)
    have hm : m = unaryNextPosition P (unaryDecodeStart P n) := by
      unfold unaryRun at he
      omega
    exact hm ▸ (unaryNextPosition_spec (hP _)).2.1
  · intro hm
    obtain ⟨n, hlo, hhi⟩ := increasing_steps_interval _ rfl (unaryDecodeStart_step P) m
    have hs := unaryNextPosition_spec (hP (unaryDecodeStart P n))
    have hle := hs.2.2 m hlo hm
    change m < unaryNextPosition P (unaryDecodeStart P n) + 1 at hhi
    refine ⟨n, ?_⟩
    rw [unaryOffset_decode]
    unfold unaryRun
    omega

/-!
## Finite observations determine finite observations

The block code has a stronger property than injectivity. Prescribing
the first $n$ input entries is equivalent to prescribing exactly the
first $L_n$ output bits, where those bits end at a separator. The
separator is essential: a prefix cut in the middle of a run may only
give a lower bound on the corresponding natural entry.

<details class="proof" markdown="1">
<summary>Why the prefix condition works in both directions</summary>

Equal input prefixes have equal intermediate offsets and equal
terminal marks in every completed block, so their encoded bits
agree throughout the encoded prefix. Conversely, read the least
next separator. Agreement through a completed block makes that
least separator identical in the two binary sequences. It gives
the same run length, and induction repeats the argument at the
next common starting position.

</details>
-/

/-- **Source:** Jech, Chapter 4, finite unary lengths in equation (4.10), p.44.
**Statement:** Equal input digits below a length give equal cumulative unary lengths there.
**Proof:** Induct on the length and use the successor offset equation.
**Formalization:** Only the specified finite input prefix is used. -/
theorem unaryOffset_congr {a b : Nat → Nat} (n : Nat)
    (h : ∀ i, i < n → a i = b i) : unaryOffset a n = unaryOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(unaryOffset_equations a n).2, (unaryOffset_equations b n).2,
      ih (fun i hi => h i (by omega)), h n (by omega)]

/-- **Source:** Jech, Chapter 4, finite dependence of the unary decoder, p.44.
**Statement:** Agreement of marked positions through the first eligible mark gives the same next marked position.
**Proof:** That mark is eligible in both predicates; their minimum properties and agreement before it force the two minima equal.
**Formalization:** Does not assume that either full infinite predicate agrees beyond this finite bound. -/
theorem unaryNextPosition_congr {P Q : Nat → Prop} {k : Nat}
    (hP : ∃ m, k ≤ m ∧ P m)
    (h : ∀ m, m ≤ unaryNextPosition P k → (P m ↔ Q m)) :
    unaryNextPosition P k = unaryNextPosition Q k := by
  have hp := unaryNextPosition_spec hP
  have hQ : ∃ m, k ≤ m ∧ Q m :=
    ⟨unaryNextPosition P k, hp.1, (h _ (Nat.le_refl _)).mp hp.2.1⟩
  have hq := unaryNextPosition_spec hQ
  have hqp := hq.2.2 _ hp.1 ((h _ (Nat.le_refl _)).mp hp.2.1)
  exact Nat.le_antisymm (hp.2.2 _ hq.1 ((h _ hqp).mpr hq.2.1)) hqp

/-- **Source:** Jech, Chapter 4, cylinder correspondence for equation (4.10), p.44.
**Statement:** Agreement on n natural entries is equivalent to agreement of unary bits through the end of the corresponding n blocks.
**Proof:** Forward agreement aligns every block; reverse agreement aligns each least separator and then its run length.
**Formalization:** The output bound is the cumulative length of the first input, including all separators. -/
theorem unaryPrefix_iff (a b : Nat → Nat) (N : Nat) :
    (∀ n, n < N → a n = b n) ↔
      (∀ m, m < unaryOffset a N → (UnaryPosition a m ↔ UnaryPosition b m)) := by
  constructor
  · intro h m hm
    obtain ⟨n, hlo, hhi⟩ := unaryOffset_interval a m
    have hnN : n < N := by
      apply Nat.lt_of_not_ge
      intro hNn
      have hle := unaryOffset_mono a hNn
      omega
    have hstart := unaryOffset_congr n (fun i hi => h i (by omega))
    have hend := unaryOffset_congr (n + 1) (fun i hi => h i (by omega))
    rw [unaryPosition_in_block a hlo hhi,
      unaryPosition_in_block b (hstart ▸ hlo) (hend ▸ hhi), hstart, h n hnN]
  · induction N with
    | zero => intro _ n hn; omega
    | succ N ih =>
      intro h
      have hold : ∀ n, n < N → a n = b n := ih (fun m hm =>
        h m (Nat.lt_of_lt_of_le hm (unaryOffset_mono a (by omega))))
      have hstart := unaryOffset_congr N hold
      have hlast : a N = b N := by
        have he := unaryNextPosition_congr
          (unaryPosition_unbounded a (unaryOffset a N)) (Q := UnaryPosition b) (by
            intro m hm
            rw [unaryNextPosition_encoded] at hm
            apply h m
            rw [(unaryOffset_equations a N).2]
            omega)
        rw [unaryNextPosition_encoded, hstart, unaryNextPosition_encoded] at he
        omega
      intro n hn
      by_cases hnN : n < N
      · exact hold n hnN
      · have he : n = N := by omega
        exact he ▸ hlast

/-- **Source:** Jech, Chapter 4, exponent in equation (4.10), p.44.
**Statement:** The unary offset equals the finite sum of each input digit plus one.
**Proof:** Expand the increasing list of positions and use the offset successor equation.
**Formalization:** Expresses the finite sum as a native natural fold, later connected to the internal prefix domain. -/
theorem unaryOffset_finiteSum (a : Nat → Nat) (n : Nat) :
    unaryOffset a n = (List.range n).foldl (fun z i => z + a i + 1) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← ih]
    rfl

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, comparison for the unary construction of equation (4.10), p.44.
**Statement:** Inclusion between finite numerals agrees with their numerical order.
**Proof:** Ordinal inclusion is equality or membership, and both have finite numeral equivalents.
**Formalization:** This transports order only at the interface with the numerical version. -/
theorem unary_vnat_subset_iff {m n : Nat} : (vnat m : V) ⊆ˢ vnat n ↔ m ≤ n := by
  rw [(ordinal_natural (vnat_mem_omega m)).subset_iff (ordinal_natural (vnat_mem_omega n)),
    finiteOrdinal_eq_iff, finiteOrdinal_mem_iff]
  omega

/-- **Source:** Jech, Chapter 4, comparison of unary offsets for equation (4.10), p.44.
**Statement:** The internal offset is the numeral of the numerical offset at the same index.
**Proof:** Both begin at zero and obey the same successor equation under finite ordinal addition.
**Formalization:** Provides the length conversion for the numerical cylinder weight formula. -/
theorem ordinalUnaryOffset_vnat {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) (n : Nat) :
    ordinalUnaryOffset a (vnat n) =
      vnat (unaryOffset (fun i => naturalValue (a (vnat i))) n) := by
  induction n with
  | zero => exact ordinalUnaryOffset_zero a
  | succ n ih =>
    let b := fun i : Nat => naturalValue (a (vnat i))
    change ordinalUnaryOffset a (vsucc (vnat n)) = vnat (unaryOffset b n + b n + 1)
    rw [ordinalUnaryOffset_succ ha (vnat_mem_omega n), ih]
    change vsucc (ordinalAdd (vnat (unaryOffset b n)) (a (vnat n))) = _
    rw [← vnat_naturalValue (ha _ (vnat_mem_omega n)), ordinalAdd_vnat]
    rfl

/-- **Source:** Jech, Chapter 4, comparison of unary separator predicates for equation (4.10), p.44.
**Statement:** A numeral is an internal separator exactly when the corresponding index is a numerical separator.
**Proof:** Translate the block index and its offset through the finite numeral equations.
**Formalization:** The result compares pointwise marking predicates. -/
theorem ordinalUnaryPosition_vnat {a : V → V}
    (ha : ∀ i, i ∈ˢ (omega : V) → a i ∈ˢ (omega : V)) (m : Nat) :
    OrdinalUnaryPosition a (vnat m) ↔ UnaryPosition (fun i => naturalValue (a (vnat i))) m := by
  let b := fun i : Nat => naturalValue (a (vnat i))
  have he (n : Nat) : ordinalAdd (ordinalUnaryOffset a (vnat n)) (a (vnat n)) =
      vnat (unaryOffset b n + b n) := by
    rw [ordinalUnaryOffset_vnat ha n, ← vnat_naturalValue (ha _ (vnat_mem_omega n)), ordinalAdd_vnat]
  constructor
  · rintro ⟨n, hn, hm⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    exact ⟨n, finiteOrdinal_eq_iff.mp (hm.trans (he n))⟩
  · rintro ⟨n, rfl⟩
    exact ⟨vnat n, vnat_mem_omega n, (he n).symm⟩

private theorem ordinalUnaryNext_vnat (P : V → Prop) (k : Nat) :
    ordinalUnaryNext P (vnat k) = vnat (unaryNextPosition (fun i => P (vnat i)) k) := by
  let Q := fun i : Nat => P (vnat i)
  by_cases h : ∃ m, k ≤ m ∧ Q m
  · have ho := unaryNextPosition_spec h
    have hnew : ∃ m, m ∈ˢ (omega : V) ∧ (vnat k : V) ⊆ˢ m ∧ P m :=
      ⟨vnat (unaryNextPosition Q k), vnat_mem_omega _, unary_vnat_subset_iff.mpr ho.1, ho.2.1⟩
    have hs := ordinalUnaryNext_spec hnew
    obtain ⟨j, hj⟩ := mem_omega_iff.mp hs.1
    rw [hj]
    rw [hj] at hs
    apply congrArg (vnat : Nat → V)
    exact Nat.le_antisymm (unary_vnat_subset_iff.mp
      (hs.2.2.2 _ (vnat_mem_omega _) (unary_vnat_subset_iff.mpr ho.1) ho.2.1))
      (ho.2.2 j (unary_vnat_subset_iff.mp hs.2.1) hs.2.2.1)
  · have hnew : ¬ ∃ m, m ∈ˢ (omega : V) ∧ (vnat k : V) ⊆ˢ m ∧ P m := by
      rintro ⟨m, hm, hkm, hpm⟩
      obtain ⟨m, rfl⟩ := mem_omega_iff.mp hm
      exact h ⟨m, unary_vnat_subset_iff.mp hkm, hpm⟩
    classical
    rw [ordinalUnaryNext_of_no_mark hnew, unaryNextPosition, dite_eq_right h]

private theorem ordinalUnaryStart_vnat (P : V → Prop) (n : Nat) :
    ordinalUnaryStart P (vnat n) = vnat (unaryDecodeStart (fun i => P (vnat i)) n) := by
  induction n with
  | zero => exact ordinalUnaryStart_zero P
  | succ n ih =>
    let Q := fun i : Nat => P (vnat i)
    change ordinalUnaryStart P (vsucc (vnat n)) = vsucc (vnat (unaryNextPosition Q (unaryDecodeStart Q n)))
    rw [ordinalUnaryStart_succ P (vnat_mem_omega n), ih, ordinalUnaryNext_vnat]

/-- **Source:** Jech, Chapter 4, comparison of unary run lengths for equation (4.10), p.44.
**Statement:** The internal run is the numeral of the corresponding numerical run, including when no subsequent mark exists.
**Proof:** Compare the recursively determined starts and least marks. Left cancellation identifies the internal remainder with the numeral of their difference.
**Formalization:** The numerical subtraction appears only in this comparison. -/
theorem ordinalUnaryRun_vnat (P : V → Prop) (n : Nat) :
    ordinalUnaryRun P (vnat n) = vnat (unaryRun (fun i => P (vnat i)) n) := by
  let Q := fun i : Nat => P (vnat i)
  let k := unaryDecodeStart Q n
  have hs := ordinalUnaryRun_spec P (vnat_mem_omega n)
  have he := hs.2
  rw [ordinalUnaryStart_vnat, ordinalUnaryNext_vnat] at he
  apply ordinalAdd_left_cancel (ordinal_natural (vnat_mem_omega k))
    (ordinal_natural hs.1) (ordinal_natural (vnat_mem_omega (unaryRun Q n)))
  rw [he, ordinalAdd_vnat]
  change vnat (unaryNextPosition Q k) = (vnat (k + (unaryNextPosition Q k - k)) : V)
  rw [Nat.add_sub_of_le (unaryNextPosition_ge Q k)]

end Jech.Chapter04
