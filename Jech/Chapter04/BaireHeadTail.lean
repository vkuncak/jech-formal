import Jech.Chapter04.ContinuedFractionTopology

/-!
# A first coordinate and an infinite tail

## Coding countably many copies of Baire space

Deleting the first coordinate of a Baire point leaves another Baire
point. Conversely, one natural number and one Baire point determine
a unique original point by putting that number first. The operations
below are internal function graphs, so this familiar description of
an infinite sequence is available for the actual set-theoretic carrier.

For the whole irrational line, the first coordinate will specify the
integer interval containing the real. We use the explicit enumeration
$0,-1,1,-2,2,-3,\ldots$ of the integers. The remaining coordinates
specify the irrational position within that interval by continued
fractions. Fixing the first coordinate and a finite tail prefix is
exactly fixing one longer prefix of the original Baire point.

<details class="proof" markdown="1">
<summary>Head, tail, and prefix identities</summary>

The tail graph sends position $n$ to the old value at $n+1$.
The insertion graph sends zero to the inserted head and sends $n+1$
to the old value at $n$. Evaluating at natural numerals proves both
inverse identities by graph extensionality. The same evaluation proves
the prefix correspondence, including its length-zero case.
The integer enumeration and its inverse are verified separately in
the even and odd cases.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, passage from unit-interval irrationals to all irrationals, p.42.
**Definition:** Enumerate integers by even nonnegative and odd negative natural indices.
**Rationale:** The first Baire coordinate must name each integer interval exactly once.
**Formalization:** This auxiliary numeral assignment is connected to internal heads below. -/
def signedNatural (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

/-- **Source:** Jech, Chapter 4, integer-interval indexing for the irrational line, p.42.
**Definition:** The inverse index sends a nonnegative integer n to 2n and a negative integer -n-1 to 2n+1.
**Rationale:** This specifies the inverse enumeration without a representative choice.
**Formalization:** Both branches are ordinary finite arithmetic operations. -/
def signedNaturalIndex : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- **Source:** Jech, Chapter 4, integer-interval indexing, p.42.
**Statement:** Decoding the index of any integer recovers that integer.
**Proof:** Evaluate the parity and quotient in the two integer constructors.
**Formalization:** Supplies explicit surjectivity of the signed enumeration. -/
theorem signedNatural_index (z : Int) : signedNatural (signedNaturalIndex z) = z := by
  cases z with
  | ofNat n => simp [signedNatural, signedNaturalIndex, Nat.mul_comm]
  | negSucc n => simp [signedNatural, signedNaturalIndex, Nat.mul_comm]; omega

/-- **Source:** Jech, Chapter 4, integer-interval indexing, p.42.
**Statement:** Taking the index after decoding a natural recovers the original natural.
**Proof:** Divide by two and distinguish the two possible remainders.
**Formalization:** Supplies explicit injectivity of the signed enumeration. -/
theorem signedNaturalIndex_decode (n : Nat) : signedNaturalIndex (signedNatural n) = n := by
  unfold signedNatural
  split <;> simp only [signedNaturalIndex] <;> omega

/-- **Source:** Jech, Chapter 4, uniqueness of an integer-interval index, p.42.
**Statement:** The signed natural enumeration is injective.
**Proof:** Apply its explicit inverse index.
**Formalization:** Later equality of integer strips identifies actual natural heads. -/
theorem signedNatural_injective {m n : Nat} (h : signedNatural m = signedNatural n) : m = n := by
  have he := congrArg signedNaturalIndex h
  simpa only [signedNaturalIndex_decode] using he

/-- **Source:** Jech, Chapter 4, countably many Baire-space copies, p.42.
**Definition:** The tail of a Baire point shifts every natural input by one.
**Rationale:** Its first coordinate can then independently specify an integer interval.
**Formalization:** Replacement forms an actual graph on omega. -/
noncomputable def baireTail (f : V) : V :=
  graph omega (fun n => value f (vsucc n))

/-- **Source:** Jech, Chapter 4, Baire head-and-tail decomposition, p.42.
**Statement:** The tail of a Baire point is a Baire point.
**Proof:** Natural successors are natural and the original graph takes natural values.
**Formalization:** Proves exact omega domain and codomain containment. -/
theorem baireTail_mem {f : V} (hf : f ∈ˢ (baireSpace : V)) :
    baireTail f ∈ˢ (baireSpace : V) :=
  mem_baireSpace.mpr (graph_isFunctionFrom
    (fun _ hn => function_value_mem (mem_baireSpace.mp hf) (vsucc_mem_omega hn)))

/-- **Source:** Jech, Chapter 4, tail evaluation, p.42.
**Statement:** The tail at n equals the original value at its successor.
**Proof:** Evaluate the defining graph on its omega domain.
**Formalization:** The input and successor are actual internal natural ordinals. -/
theorem baireTail_value (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (baireTail f) n = value f (vsucc n) :=
  value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 4, inserting the interval index, p.42.
**Definition:** Prepend a specified head to an infinite sequence.
**Rationale:** This is inverse to separating the first coordinate and tail.
**Formalization:** Numeral decoding defines an actual omega-domain graph. -/
noncomputable def baireCons (a f : V) : V :=
  graph omega (fun n => match naturalValue n with
    | 0 => a
    | k + 1 => value f (vnat k))

/-- **Source:** Jech, Chapter 4, insertion at the first coordinate, p.42.
**Statement:** The inserted sequence takes the specified value at zero.
**Proof:** Evaluate the graph and decode zero.
**Formalization:** The head value is not assumed natural until the membership theorem. -/
theorem baireCons_zero (a f : V) : value (baireCons a f) empty = a := by
  rw [baireCons, value_graph_on _ _ empty_mem_omega]
  change (match naturalValue (vnat 0 : V) with | 0 => a | k + 1 => value f (vnat k)) = a
  rw [naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, insertion and tail coordinates, p.42.
**Statement:** Each later coordinate of the inserted sequence is the corresponding original coordinate.
**Proof:** Evaluate at the successor numeral and decode it.
**Formalization:** Gives the exact graph-value shift used in both inverse identities. -/
theorem baireCons_succ (a f : V) (n : Nat) :
    value (baireCons a f) (vnat (n + 1)) = value f (vnat n) := by
  rw [baireCons, value_graph_on _ _ (vnat_mem_omega (n + 1)), naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, constructing a Baire point from head and tail, p.42.
**Statement:** A natural head prepended to a Baire point gives a Baire point.
**Proof:** Its zero value is the natural head and all other values are old natural values.
**Formalization:** Establishes the exact internal function carrier. -/
theorem baireCons_mem {a f : V} (ha : a ∈ˢ (omega : V)) (hf : f ∈ˢ (baireSpace : V)) :
    baireCons a f ∈ˢ (baireSpace : V) := by
  apply mem_baireSpace.mpr
  apply graph_isFunctionFrom
  intro n _
  cases naturalValue n with
  | zero => exact ha
  | succ k => exact function_value_mem (mem_baireSpace.mp hf) (vnat_mem_omega k)

/-- **Source:** Jech, Chapter 4, inverse head-and-tail operations, p.42.
**Statement:** Deleting an inserted head recovers the original Baire graph.
**Proof:** The two functions agree at every natural numeral.
**Formalization:** Uses extensional equality of actual function graphs. -/
theorem baireTail_cons {a f : V} (ha : a ∈ˢ (omega : V)) (hf : f ∈ˢ (baireSpace : V)) :
    baireTail (baireCons a f) = f := by
  have hT := mem_baireSpace.mp (baireTail_mem (baireCons_mem ha hf))
  have hF := mem_baireSpace.mp hf
  apply function_ext hT.1 hF.1 (hT.2.1.trans hF.2.1.symm)
  intro n hn
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp (hT.2.1 ▸ hn)
  rw [baireTail_value _ (vnat_mem_omega k)]
  exact baireCons_succ a f k

/-- **Source:** Jech, Chapter 4, exact Baire head-and-tail decomposition, p.42.
**Statement:** Reattaching a Baire point's head to its tail recovers the point.
**Proof:** Check zero and successor values and apply function extensionality.
**Formalization:** No new choices or encodings occur in the reconstruction. -/
theorem baireCons_head_tail {f : V} (hf : f ∈ˢ (baireSpace : V)) :
    baireCons (value f empty) (baireTail f) = f := by
  have hF := mem_baireSpace.mp hf
  have hC := mem_baireSpace.mp
    (baireCons_mem (function_value_mem hF empty_mem_omega) (baireTail_mem hf))
  apply function_ext hC.1 hF.1 (hC.2.1.trans hF.2.1.symm)
  intro n hn
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp (hC.2.1 ▸ hn)
  cases k with
  | zero => exact baireCons_zero _ _
  | succ k =>
    rw [baireCons_succ, baireTail_value _ (vnat_mem_omega k)]
    rfl

/-- **Source:** Jech, Chapter 4, cylinder neighborhoods for the whole-line coding, p.42.
**Statement:** Agreement through a successor-length prefix is exactly equal heads and agreement of the corresponding tail prefixes.
**Proof:** Separate the zero coordinate from the successor coordinates.
**Formalization:** The equivalence is stated directly for the actual cylinder sets. -/
theorem baireHeadTail_prefix {f g : V} (hf : f ∈ˢ (baireSpace : V))
    (hg : g ∈ˢ (baireSpace : V)) (n : Nat) :
    g ∈ˢ baireCylinder (bairePrefix f (vnat (n + 1))) ↔
      value g empty = value f empty ∧
      baireTail g ∈ˢ baireCylinder (bairePrefix (baireTail f) (vnat n)) := by
  rw [continuedFraction_prefix_iff_digits hf hg,
    continuedFraction_prefix_iff_digits (baireTail_mem hf) (baireTail_mem hg)]
  have hF := mem_baireSpace.mp hf
  have hG := mem_baireSpace.mp hg
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (naturalValue_injective (function_value_mem hF empty_mem_omega)
        (function_value_mem hG empty_mem_omega) (h 0 (by omega))).symm
    · intro k hk
      unfold continuedFractionDigits
      rw [baireTail_value _ (vnat_mem_omega k), baireTail_value _ (vnat_mem_omega k)]
      exact h (k + 1) (by omega)
  · rintro ⟨hh, ht⟩ k hk
    cases k with
    | zero => exact congrArg naturalValue hh.symm
    | succ k =>
      have he := ht k (by omega)
      unfold continuedFractionDigits at he
      rw [baireTail_value _ (vnat_mem_omega k), baireTail_value _ (vnat_mem_omega k)] at he
      exact he

/-- **Source:** Jech, Chapter 4, refining prefix neighborhoods, p.42.
**Statement:** Extending the prescribed prefix by one coordinate makes its cylinder smaller.
**Proof:** Restrict the coordinate-agreement assertion to fewer positions.
**Formalization:** This comparison includes the empty-prefix case. -/
theorem bairePrefixCylinder_succ_subset {f : V} (hf : f ∈ˢ (baireSpace : V)) (n : Nat) :
    baireCylinder (bairePrefix f (vnat (n + 1))) ⊆ˢ baireCylinder (bairePrefix f (vnat n)) := by
  intro g hg
  have hgB := (mem_baireCylinder.mp hg).1
  apply (continuedFraction_prefix_iff_digits hf hgB n).mpr
  have h := (continuedFraction_prefix_iff_digits hf hgB (n + 1)).mp hg
  exact fun k hk => h k (by omega)

end Jech.Chapter04
