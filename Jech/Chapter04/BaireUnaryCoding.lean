import Jech.Chapter04.UnaryCodingArithmetic

/-!
# An explicit binary model of Baire space

## The sequences with infinitely many ones

The unary block code sends an actual Baire point
$f\in{}^\omega\omega$ to the actual binary sequence

$$0^{f(0)}1\;0^{f(1)}1\;0^{f(2)}1\;\cdots.$$

Its image is precisely the binary sequences with infinitely many
ones. Each one terminates a finite block, so there are as many
completed blocks as natural input entries. Conversely, infinitely
many ones guarantee that the run-length decoder can always finish
the next block.

The carrier of this image is a Separation subset of Cantor space,
and the coding and decoding maps are graphs between the original
internal sequence sets. Finite histories on internal natural ordinals
give the block boundaries and decoder starts. Equality of the resulting
graphs is proved at every internal natural position.

<details class="proof" markdown="1">
<summary>The two inverse equations</summary>

The arithmetic decoder recovers each original natural digit from
the unary separator predicate. Re-encoding a binary point with
unbounded one positions recovers exactly those positions. Since
every binary coordinate is zero or one, agreement of one positions
is equality of all coordinates. Function extensionality turns these
coordinate equations into equality of the actual set-coded graphs.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, explicit unary coding for equation (4.10), p.44.
**Definition:** Read the natural-number value of the internal sequence at each numeral position.
**Rationale:** This passes exact coordinates to the proved finite block arithmetic.
**Formalization:** Values on the intended Baire carrier are re-encoded without loss by the natural numeral bridge. -/
noncomputable def unaryDigits (f : V) (n : Nat) : Nat := naturalValue (value f (vnat n))

/-- **Source:** Jech, Chapter 4, internal natural coordinates in the unary code, p.44.
**Statement:** Re-encoding a decoded Baire coordinate gives the original internal value.
**Proof:** Baire functionality puts each coordinate in omega, where the numeral bridge is inverse.
**Formalization:** Prevents any quotient or ambient-type substitution for internal sequence values. -/
theorem unaryDigits_value {f : V} (hf : f ∈ˢ (baireSpace : V)) (n : Nat) :
    (vnat (unaryDigits f n) : V) = value f (vnat n) :=
  vnat_naturalValue (function_value_mem (mem_baireSpace.mp hf) (vnat_mem_omega n))

/-- **Source:** Jech, Chapter 4, natural coordinates for equation (4.10), p.44.
**Definition:** Read the value of the actual input graph, using zero if it is outside omega.
**Rationale:** This gives the unary rule a natural digit at every position.
**Formalization:** On finite or infinite natural sequences, every retained value is read unchanged. -/
noncomputable def unaryOrdinalDigit (f i : V) : V := by
  classical
  exact if value f i ∈ˢ (omega : V) then value f i else empty

/-- **Source:** Jech, Chapter 4, natural coordinates for equation (4.10), p.44.
**Statement:** The totalized digit belongs to omega.
**Proof:** Both the accepted value and the fallback are natural ordinals.
**Formalization:** This supplies the range hypothesis of the internal fold. -/
theorem unaryOrdinalDigit_mem (f i : V) : unaryOrdinalDigit f i ∈ˢ (omega : V) := by
  classical
  unfold unaryOrdinalDigit
  split
  · assumption
  · exact empty_mem_omega

/-- **Source:** Jech, Chapter 4, natural coordinates for equation (4.10), p.44.
**Statement:** The totalized digit agrees with any natural value of the graph.
**Proof:** Its value passes the natural range test.
**Formalization:** Applies to retained coordinates of both finite and infinite natural sequences. -/
theorem unaryOrdinalDigit_eq {f i : V} (h : value f i ∈ˢ (omega : V)) :
    unaryOrdinalDigit f i = value f i := by
  classical
  rw [unaryOrdinalDigit, ite_eq_left h]

private theorem unaryOrdinalDigit_numeral (f : V) (i : Nat) :
    naturalValue (unaryOrdinalDigit f (vnat i)) = unaryDigits f i := by
  classical
  by_cases h : value f (vnat i) ∈ˢ (omega : V)
  · rw [unaryOrdinalDigit_eq h, unaryDigits]
  · rw [unaryOrdinalDigit, ite_eq_right h]
    change naturalValue (vnat 0 : V) = unaryDigits f i
    rw [naturalValue_vnat, unaryDigits, naturalValue,
      dite_eq_right (fun ⟨n, hn⟩ => h (hn.symm ▸ vnat_mem_omega n))]

/-- **Source:** Jech, Chapter 4, comparison for equation (4.10), p.44.
**Statement:** The internal offset for a graph at a numeral is the numeral of its numerical offset.
**Proof:** Compare the offset histories using the same graph digits at each position.
**Formalization:** The numeric interface retains its former values, including the zero fallback for malformed inputs. -/
theorem unaryOrdinalOffset_numeral (f : V) (n : Nat) :
    ordinalUnaryOffset (unaryOrdinalDigit f) (vnat n) =
      vnat (unaryOffset (unaryDigits f) n) := by
  rw [ordinalUnaryOffset_vnat (fun i _ => unaryOrdinalDigit_mem f i),
    show (fun i : Nat => naturalValue (unaryOrdinalDigit f (vnat i))) = unaryDigits f from
      funext (unaryOrdinalDigit_numeral f)]

private theorem unaryOrdinalPosition_numeral (f : V) (n : Nat) :
    OrdinalUnaryPosition (unaryOrdinalDigit f) (vnat n) ↔ UnaryPosition (unaryDigits f) n := by
  rw [ordinalUnaryPosition_vnat (fun i _ => unaryOrdinalDigit_mem f i),
    show (fun i : Nat => naturalValue (unaryOrdinalDigit f (vnat i))) = unaryDigits f from
      funext (unaryOrdinalDigit_numeral f)]

/-- **Source:** Jech, Chapter 4, unary range for equation (4.10), p.44.
**Definition:** The target carrier consists of the Cantor points with one positions arbitrarily far out in omega.
**Rationale:** These are exactly the binary sequences that can be parsed into infinitely many completed unary blocks.
**Formalization:** The carrier is bounded Separation, with all position quantifiers internal to omega. -/
noncomputable def cantorInfinitelyManyOnes : V := sep cantorSpace (fun g =>
  ∀ n, n ∈ˢ omega → ∃ m, m ∈ˢ omega ∧ n ⊆ˢ m ∧ value g m = vsucc empty)

/-- **Source:** Jech, Chapter 4, unary range membership, p.44.
**Statement:** Membership means binary functionality together with unbounded one positions.
**Proof:** Expand the defining Separation predicate.
**Formalization:** The lower position bound is inclusion of internal natural ordinals. -/
theorem mem_cantorInfinitelyManyOnes {g : V} : g ∈ˢ (cantorInfinitelyManyOnes : V) ↔
    g ∈ˢ (cantorSpace : V) ∧
      ∀ n, n ∈ˢ omega → ∃ m, m ∈ˢ omega ∧ n ⊆ˢ m ∧ value g m = vsucc empty := mem_sep

/-- **Source:** Jech, Chapter 4, unary block code supporting equation (4.10), p.44.
**Definition:** The binary graph puts one exactly at the computed block separators and zero at every other position.
**Rationale:** This realizes the concatenation of the blocks zero to the digit length, followed by one.
**Formalization:** Replacement creates one actual function graph with domain omega. -/
noncomputable def baireUnary (f : V) : V := by
  classical
  exact graph omega (fun m => if OrdinalUnaryPosition (unaryOrdinalDigit f) m
    then vsucc empty else empty)

/-- **Source:** Jech, Chapter 4, unary output values for equation (4.10), p.44.
**Statement:** At an internal natural position the unary graph is one for a separator and zero otherwise.
**Proof:** Evaluate the function graph on its exact domain.
**Formalization:** The separator calculation uses the same internal position as the graph. -/
theorem baireUnary_value_ordinal (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (baireUnary f) n =
      (by classical exact if OrdinalUnaryPosition (unaryOrdinalDigit f) n then vsucc empty else empty) := by
  classical
  rw [baireUnary, value_graph_on omega _ hn]

/-- **Source:** Jech, Chapter 4, unary output values, p.44.
**Statement:** The code at a numeral position is one exactly at a computed separator, and otherwise zero.
**Proof:** Evaluate the actual graph and decode the numeral.
**Formalization:** This connects the arithmetic code to its internal sequence graph. -/
theorem baireUnary_value (f : V) (n : Nat) :
    value (baireUnary f) (vnat n) =
      (by classical exact if UnaryPosition (unaryDigits f) n then vsucc empty else empty) := by
  classical
  rw [baireUnary_value_ordinal f (vnat_mem_omega n),
    propext (unaryOrdinalPosition_numeral f n)]

/-- **Source:** Jech, Chapter 4, unary output carrier, p.44.
**Statement:** The unary output is a Cantor point for every totalized input.
**Proof:** Each graph value is either zero or one.
**Formalization:** Exact omega domain and binary range are both proved. -/
theorem baireUnary_mem_cantor (f : V) : baireUnary f ∈ˢ (cantorSpace : V) := by
  classical
  apply mem_cantorSpace.mpr
  apply graph_isFunctionFrom
  intro n _
  by_cases h : OrdinalUnaryPosition (unaryOrdinalDigit f) n
  · rw [ite_eq_left h]
    exact mem_two_iff.mpr (Or.inr rfl)
  · rw [ite_eq_right h]
    exact mem_two_iff.mpr (Or.inl rfl)

/-- **Source:** Jech, Chapter 4, comparison of unary encoding graphs for equation (4.10), p.44.
**Statement:** The internal encoder is the same graph as the numerical separator rule over omega.
**Proof:** The coordinate comparison holds at every natural ordinal, so function extensionality gives graph equality.
**Formalization:** The comparison covers all totalized inputs. -/
theorem baireUnary_eq_numerical_graph (f : V) :
    baireUnary f = (by
      classical
      exact graph omega (fun m => if UnaryPosition (unaryDigits f) (naturalValue m)
        then vsucc empty else empty)) := by
  classical
  let F : V → V := fun m => if UnaryPosition (unaryDigits f) (naturalValue m)
    then vsucc empty else empty
  have hf := mem_cantorSpace.mp (baireUnary_mem_cantor f)
  change baireUnary f = graph omega F
  apply function_ext hf.1 (graph_isFunction _ _) (hf.2.1.trans (dom_graph _ _).symm)
  intro m hm
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp (hf.2.1 ▸ hm)
  rw [baireUnary_value, value_graph_on _ _ (vnat_mem_omega m)]
  unfold F
  rw [naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, separators in the unary graph, p.44.
**Statement:** A natural position has value one exactly when it is a separator.
**Proof:** Evaluate the binary graph and distinguish zero from one.
**Formalization:** The condition is on the actual natural position of the graph. -/
theorem baireUnary_one_iff_ordinal (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (baireUnary f) n = vsucc empty ↔ OrdinalUnaryPosition (unaryOrdinalDigit f) n := by
  classical
  rw [baireUnary_value_ordinal f hn]
  by_cases h : OrdinalUnaryPosition (unaryOrdinalDigit f) n
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun he => (vsucc_ne_empty empty he.symm).elim, fun hp => (h hp).elim⟩

/-- **Source:** Jech, Chapter 4, separators in the actual unary graph, p.44.
**Statement:** A numeral position has value one exactly when it is an arithmetic unary separator.
**Proof:** Evaluate the two branches and use that zero differs from one.
**Formalization:** Equality is with the actual internal ordinal one. -/
theorem baireUnary_one_iff (f : V) (n : Nat) :
    value (baireUnary f) (vnat n) = vsucc empty ↔ UnaryPosition (unaryDigits f) n :=
  (baireUnary_one_iff_ordinal f (vnat_mem_omega n)).trans (unaryOrdinalPosition_numeral f n)

/-- **Source:** Jech, Chapter 4, image carrier of unary coding, p.44.
**Statement:** Every unary output has infinitely many ones.
**Proof:** Each natural block index supplies a separator at or beyond that index.
**Formalization:** The bound and its witness are internal natural ordinals. -/
theorem baireUnary_mem (f : V) : baireUnary f ∈ˢ (cantorInfinitelyManyOnes : V) := by
  apply mem_cantorInfinitelyManyOnes.mpr
  refine ⟨baireUnary_mem_cantor f, ?_⟩
  intro n hn
  obtain ⟨m, hm, hnm, hpos⟩ := ordinalUnaryPosition_unbounded
    (fun i _ => unaryOrdinalDigit_mem f i) hn
  exact ⟨m, hm, hnm, (baireUnary_one_iff_ordinal f hm).mpr hpos⟩

/-- **Source:** Jech, Chapter 4, binary marks read by the unary decoder, p.44.
**Definition:** A natural position is marked when the internal graph has value one there.
**Rationale:** The decoder uses only separator locations.
**Formalization:** This is a numerical predicate read from actual internal values. -/
def binaryMarks (g : V) (n : Nat) : Prop := value g (vnat n) = vsucc empty

/-- **Source:** Jech, Chapter 4, decoder existence on the unary range, p.44.
**Statement:** A point in the target carrier has an eligible marked numeral after every starting numeral.
**Proof:** Translate its internal unboundedness witnesses through the finite-ordinal order bridge.
**Formalization:** This is the exact hypothesis of the arithmetic reconstruction theorem. -/
theorem binaryMarks_unbounded {g : V} (hg : g ∈ˢ (cantorInfinitelyManyOnes : V)) :
    ∀ n, ∃ m, n ≤ m ∧ binaryMarks g m := by
  intro n
  obtain ⟨m, hm, hnm, hmark⟩ := (mem_cantorInfinitelyManyOnes.mp hg).2 (vnat n) (vnat_mem_omega n)
  obtain ⟨m, rfl⟩ := mem_omega_iff.mp hm
  exact ⟨m, unary_vnat_subset_iff.mp hnm, hmark⟩

/-- **Source:** Jech, Chapter 4, numeral characterization of the unary range, p.44.
**Statement:** A Cantor point belongs to the unary range exactly when its marked numeral positions are unbounded.
**Proof:** Translate the internal position witnesses and inequalities in both directions through the numeral bridge.
**Formalization:** Gives an equivalent numerical test without changing the actual target carrier. -/
theorem cantorInfinitelyManyOnes_iff_marks {g : V} (hg : g ∈ˢ (cantorSpace : V)) :
    g ∈ˢ (cantorInfinitelyManyOnes : V) ↔ ∀ n, ∃ m, n ≤ m ∧ binaryMarks g m := by
  constructor
  · exact binaryMarks_unbounded
  · intro h
    apply mem_cantorInfinitelyManyOnes.mpr
    refine ⟨hg, ?_⟩
    intro n hn
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨m, hnm, hm⟩ := h n
    exact ⟨vnat m, vnat_mem_omega m, unary_vnat_subset_iff.mpr hnm, hm⟩

/-- **Source:** Jech, Chapter 4, binary marks for equation (4.10), p.44.
**Definition:** A graph marks a position when it is natural and its value is one.
**Rationale:** These are the eligible positions of the internal decoder.
**Formalization:** The domain condition rules out marks at arguments outside omega. -/
def binaryOrdinalMark (g n : V) : Prop :=
  n ∈ˢ (omega : V) ∧ value g n = vsucc empty

/-- **Source:** Jech, Chapter 4, unary prefix comparisons, p.44.
**Statement:** Two unary outputs agree at a natural position exactly when their separator predicates agree there.
**Proof:** The separator predicates say both outputs are one, or both are zero.
**Formalization:** The index is an actual member of omega. -/
theorem baireUnary_value_eq_iff_ordinal (f g : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (baireUnary f) n = value (baireUnary g) n ↔
      (OrdinalUnaryPosition (unaryOrdinalDigit f) n ↔ OrdinalUnaryPosition (unaryOrdinalDigit g) n) := by
  classical
  constructor
  · intro he
    rw [← baireUnary_one_iff_ordinal f hn, ← baireUnary_one_iff_ordinal g hn, he]
  · intro h
    rw [baireUnary_value_ordinal f hn, baireUnary_value_ordinal g hn]
    by_cases hf : OrdinalUnaryPosition (unaryOrdinalDigit f) n
    · rw [ite_eq_left hf, ite_eq_left (h.mp hf)]
    · rw [ite_eq_right hf, ite_eq_right (fun hg => hf (h.mpr hg))]

/-- **Source:** Jech, Chapter 4, unary prefix comparisons, p.44.
**Statement:** Two encoded binary values agree exactly when their separator predicates agree at that position.
**Proof:** The one-position characterizations give necessity, and the two possible binary values give sufficiency.
**Formalization:** This connects finite arithmetic prefix agreement with equality of actual internal values. -/
theorem baireUnary_value_eq_iff (f g : V) (n : Nat) :
    value (baireUnary f) (vnat n) = value (baireUnary g) (vnat n) ↔
      (UnaryPosition (unaryDigits f) n ↔ UnaryPosition (unaryDigits g) n) := by
  rw [baireUnary_value_eq_iff_ordinal f g (vnat_mem_omega n),
    unaryOrdinalPosition_numeral f n, unaryOrdinalPosition_numeral g n]

/-- **Source:** Jech, Chapter 4, actual run-length decoder for equation (4.10), p.44.
**Definition:** The decoder graph assigns each internal natural index its canonically determined run length.
**Rationale:** Successive least one positions determine the lengths between separators.
**Formalization:** The graph is total on omega even off the intended image carrier, using the stated arithmetic fallback. -/
noncomputable def cantorUnaryDecode (g : V) : V :=
  graph omega (ordinalUnaryRun (binaryOrdinalMark g))

/-- **Source:** Jech, Chapter 4, internal unary decoder values, p.44.
**Statement:** At a natural index the decoder evaluates to the internal zero-run length.
**Proof:** Evaluate the graph on omega.
**Formalization:** The run is a finite ordinal given by the exact addition remainder. -/
theorem cantorUnaryDecode_value_ordinal (g : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (cantorUnaryDecode g) n = ordinalUnaryRun (binaryOrdinalMark g) n :=
  value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 4, decoder evaluation, p.44.
**Statement:** The decoder at a numeral position is the numeral of the corresponding run length.
**Proof:** Evaluate its graph and decode the position numeral.
**Formalization:** Specifies an actual set-valued coordinate. -/
theorem cantorUnaryDecode_value (g : V) (n : Nat) :
    value (cantorUnaryDecode g) (vnat n) = vnat (unaryRun (binaryMarks g) n) := by
  rw [cantorUnaryDecode_value_ordinal g (vnat_mem_omega n), ordinalUnaryRun_vnat,
    show (fun i => binaryOrdinalMark g (vnat i)) = binaryMarks g from
      funext (fun i => propext ⟨And.right, fun h => ⟨vnat_mem_omega i, h⟩⟩)]

/-- **Source:** Jech, Chapter 4, decoder carrier, p.44.
**Statement:** The totalized decoder always returns a Baire point.
**Proof:** Every run length is a natural number and hence its numeral belongs to omega.
**Formalization:** This permits a total Cantor-space decoder when transporting a complete probability measure. -/
theorem cantorUnaryDecode_mem (g : V) : cantorUnaryDecode g ∈ˢ (baireSpace : V) :=
  mem_baireSpace.mpr (graph_isFunctionFrom
    (fun _ hn => (ordinalUnaryRun_spec (binaryOrdinalMark g) hn).1))

/-- **Source:** Jech, Chapter 4, comparison of unary decoder graphs for equation (4.10), p.44.
**Statement:** The internal decoder is the same graph as the former numerical run rule over omega.
**Proof:** The exact remainder comparison preserves every coordinate of the numerical graph.
**Formalization:** Equality also holds for inputs where the decoder uses its fallback. -/
theorem cantorUnaryDecode_eq_numerical_graph (g : V) :
    cantorUnaryDecode g = graph omega (fun n => vnat (unaryRun (binaryMarks g) (naturalValue n))) := by
  have hg := mem_baireSpace.mp (cantorUnaryDecode_mem g)
  apply function_ext hg.1 (graph_isFunction _ _) (hg.2.1.trans (dom_graph _ _).symm)
  intro n hn
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp (hg.2.1 ▸ hn)
  rw [cantorUnaryDecode_value, value_graph_on _ _ (vnat_mem_omega n), naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, numerical digits of the actual decoder, p.44.
**Statement:** The numerical digits read from the decoder are exactly the computed run lengths.
**Proof:** Decode its numeral-valued coordinates.
**Formalization:** Connects the two faithful numeral bridges without assuming extra sequence data. -/
theorem unaryDigits_decode (g : V) (n : Nat) :
    unaryDigits (cantorUnaryDecode g) n = unaryRun (binaryMarks g) n := by
  rw [unaryDigits, cantorUnaryDecode_value, naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, left inverse of the unary code, p.44.
**Statement:** Decoding the unary graph of a Baire point returns that exact point.
**Proof:** The arithmetic decoder recovers each digit, and graph extensionality recovers the internal function.
**Formalization:** Equality is equality of actual sets of ordered pairs. -/
theorem cantorUnaryDecode_encode {f : V} (hf : f ∈ˢ (baireSpace : V)) :
    cantorUnaryDecode (baireUnary f) = f := by
  have hmarks : binaryOrdinalMark (baireUnary f) = OrdinalUnaryPosition (unaryOrdinalDigit f) := by
    funext n
    apply propext
    constructor
    · exact fun h => (baireUnary_one_iff_ordinal f h.1).mp h.2
    · intro h
      have hn := ordinalUnaryPosition_mem (fun i _ => unaryOrdinalDigit_mem f i) h
      exact ⟨hn, (baireUnary_one_iff_ordinal f hn).mpr h⟩
  have hF := mem_baireSpace.mp hf
  have hD := mem_baireSpace.mp (cantorUnaryDecode_mem (baireUnary f))
  apply function_ext hD.1 hF.1 (hD.2.1.trans hF.2.1.symm)
  intro n hn
  have hnω := hD.2.1 ▸ hn
  rw [cantorUnaryDecode_value_ordinal (baireUnary f) hnω, hmarks,
    ordinalUnaryRun_encode (fun i _ => unaryOrdinalDigit_mem f i) hnω]
  exact unaryOrdinalDigit_eq (function_value_mem hF hnω)

private theorem cantorUnaryDecode_positions (g m : V) :
    OrdinalUnaryPosition (unaryOrdinalDigit (cantorUnaryDecode g)) m ↔
      OrdinalUnaryPosition (ordinalUnaryRun (binaryOrdinalMark g)) m := by
  have ha (i : V) (_ : i ∈ˢ (omega : V)) := unaryOrdinalDigit_mem (cantorUnaryDecode g) i
  have hb (i : V) (hi : i ∈ˢ (omega : V)) := (ordinalUnaryRun_spec (binaryOrdinalMark g) hi).1
  have h (i : V) (hi : i ∈ˢ (omega : V)) :
      unaryOrdinalDigit (cantorUnaryDecode g) i = ordinalUnaryRun (binaryOrdinalMark g) i := by
    rw [unaryOrdinalDigit_eq (function_value_mem (mem_baireSpace.mp (cantorUnaryDecode_mem g)) hi),
      cantorUnaryDecode_value_ordinal g hi]
  have he (n : V) (hn : n ∈ˢ (omega : V)) :
      ordinalAdd (ordinalUnaryOffset (unaryOrdinalDigit (cantorUnaryDecode g)) n)
        (unaryOrdinalDigit (cantorUnaryDecode g) n) =
      ordinalAdd (ordinalUnaryOffset (ordinalUnaryRun (binaryOrdinalMark g)) n)
        (ordinalUnaryRun (binaryOrdinalMark g) n) := by
    rw [ordinalUnaryOffset_congr ha hb hn (fun i hi => h i (omega_transitive n i hn hi)), h n hn]
  exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, h.trans (he n hn)⟩,
    fun ⟨n, hn, h⟩ => ⟨n, hn, h.trans (he n hn).symm⟩⟩

/-- **Source:** Jech, Chapter 4, right inverse of the unary code, p.44.
**Statement:** Re-encoding the decoder of an infinitely-many-ones Cantor point returns that exact binary point.
**Proof:** Reconstructed separator positions are exactly the original one positions; binary-valuedness then determines every coordinate.
**Formalization:** The infinitely-many-ones premise is explicit and is not asserted of eventual-zero sequences. -/
theorem baireUnary_decode {g : V} (hg : g ∈ˢ (cantorInfinitelyManyOnes : V)) :
    baireUnary (cantorUnaryDecode g) = g := by
  classical
  have hG := mem_cantorSpace.mp (mem_cantorInfinitelyManyOnes.mp hg).1
  have hU := mem_cantorSpace.mp (baireUnary_mem_cantor (cantorUnaryDecode g))
  have hmarks (n : V) (hn : n ∈ˢ (omega : V)) :
      ∃ m, m ∈ˢ (omega : V) ∧ n ⊆ˢ m ∧ binaryOrdinalMark g m := by
    obtain ⟨m, hm, hnm, hp⟩ := (mem_cantorInfinitelyManyOnes.mp hg).2 n hn
    exact ⟨m, hm, hnm, hm, hp⟩
  apply function_ext hU.1 hG.1 (hU.2.1.trans hG.2.1.symm)
  intro n hn
  have hnω := hU.2.1 ▸ hn
  rw [baireUnary_value_ordinal _ hnω]
  have hpos := (cantorUnaryDecode_positions g n).trans (ordinalUnaryPosition_decode hmarks hnω)
  by_cases hm : value g n = vsucc empty
  · rw [ite_eq_left (hpos.mpr ⟨hnω, hm⟩)]
    exact hm.symm
  · rw [ite_eq_right (fun h => hm (hpos.mp h).2)]
    rcases mem_two_iff.mp (function_value_mem hG hnω) with he | he
    · exact he.symm
    · exact (hm he).elim

/-- **Source:** Jech, Chapter 4, injectivity of the unary code, p.44.
**Statement:** Equal unary outputs of Baire points have equal inputs.
**Proof:** Apply the proved decoder and its left inverse equation.
**Formalization:** No coordinate or graph is identified only up to an equivalence relation. -/
theorem baireUnary_injective {f g : V} (hf : f ∈ˢ (baireSpace : V))
    (hg : g ∈ˢ (baireSpace : V)) (he : baireUnary f = baireUnary g) : f = g := by
  have h := congrArg cantorUnaryDecode he
  rwa [cantorUnaryDecode_encode hf, cantorUnaryDecode_encode hg] at h

/-- **Source:** Jech, Chapter 4, internal unary correspondence, p.44.
**Definition:** The unary map is the actual graph of the encoding assignment on Baire space.
**Rationale:** The completed graph is the witness used for topology and measure transport.
**Formalization:** Its domain is the bounded set of internal Baire functions. -/
noncomputable def baireUnaryMap : V := graph baireSpace baireUnary

/-- **Source:** Jech, Chapter 4, unary graph evaluation, p.44.
**Statement:** The unary map's value on a Baire point is its specified encoding.
**Proof:** Evaluate the graph at a member of its domain.
**Formalization:** Connects assignment-level formulas with the actual function graph. -/
theorem baireUnaryMap_value {f : V} (hf : f ∈ˢ (baireSpace : V)) :
    value baireUnaryMap f = baireUnary f := value_graph_on _ _ hf

/-- **Source:** Jech, Chapter 4, unary correspondence underlying equation (4.10), p.44.
**Statement:** The actual unary graph is a bijection from Baire space onto the binary points with infinitely many ones.
**Proof:** Its range inclusion, decoder left inverse, and decoder right inverse give the three bijection conditions.
**Formalization:** Supplies an internal graph witness, with no appeal to a general Polish-space representation theorem. -/
theorem baireUnaryMap_bijective :
    IsBijectionFrom (baireUnaryMap : V) baireSpace cantorInfinitelyManyOnes :=
  graph_isBijectionFrom (fun f _ => baireUnary_mem f) (fun _ _ hf hg he => baireUnary_injective hf hg he)
    (fun g hg => ⟨cantorUnaryDecode g, cantorUnaryDecode_mem g, baireUnary_decode hg⟩)

/-- **Source:** Jech, Chapter 4, actual inverse of unary coding, p.44.
**Statement:** The inverse unary graph evaluates to the specified run-length decoder on its target carrier.
**Proof:** The bijection's inverse equation and the decoder reconstruction equation identify that value uniquely.
**Formalization:** Exposes the exact inverse graph used by the homeomorphism definition. -/
theorem baireUnaryMap_inverse_value {g : V} (hg : g ∈ˢ (cantorInfinitelyManyOnes : V)) :
    value (Jech.Chapter01.inverse baireUnaryMap) g = cantorUnaryDecode g := by
  have h := bijection_inverse_value (baireUnaryMap_bijective (V := V)) (cantorUnaryDecode_mem g)
  rwa [baireUnaryMap_value (cantorUnaryDecode_mem g), baireUnary_decode hg] at h

end Jech.Chapter04
