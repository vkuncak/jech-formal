import Jech.Chapter02.GeometricOrders
import Jech.Chapter07.NaturalOrdinalDynamics

/-!
# Alternating parity for coalescing internal orbits

Increasing orbits that meet have the same least natural representative.
For a meeting of the original orbit and its representative, the parity
of the sum of the two meeting indices is independent of the meeting.
Advancing the original point switches that parity.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem twoColor_cases {x : V} (hx : x ∈ˢ vsucc (vsucc (empty : V))) :
    x = empty ∨ x = vsucc empty := by
  rcases mem_vsucc.mp hx with hx | hx
  · rcases mem_vsucc.mp hx with hx | hx
    · exact (not_mem_empty _ hx).elim
    · exact Or.inl hx
  · exact Or.inr hx

private theorem twoColor_other {a b c : V} (ha : a ∈ˢ vsucc (vsucc (empty : V)))
    (hb : b ∈ˢ vsucc (vsucc (empty : V))) (hc : c ∈ˢ vsucc (vsucc (empty : V)))
    (hac : a ≠ c) (hbc : b ≠ c) : a = b := by
  rcases twoColor_cases hc with rfl | rfl
  · exact ((twoColor_cases ha).resolve_left hac).trans ((twoColor_cases hb).resolve_left hbc).symm
  · exact ((twoColor_cases ha).resolve_right hac).trans ((twoColor_cases hb).resolve_right hbc).symm

private theorem parityColor_mem {i : V} (hi : i ∈ˢ (omega : V)) :
    value omegaParity i ∈ˢ vsucc (vsucc (empty : V)) :=
  function_value_mem omegaParity_isFunctionFrom hi

private theorem parity_succ_eq_iff {i j : V} (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V)) :
    value omegaParity (vsucc i) = value omegaParity (vsucc j) ↔ value omegaParity i = value omegaParity j := by
  constructor
  · intro h
    apply twoColor_other (parityColor_mem hi) (parityColor_mem hj) (parityColor_mem (vsucc_mem_omega hi))
    · exact (omegaParity_succ_ne hi).symm
    · exact fun e => omegaParity_succ_ne hj (h.symm.trans e.symm)
  · intro h
    apply twoColor_other (parityColor_mem (vsucc_mem_omega hi)) (parityColor_mem (vsucc_mem_omega hj))
      (parityColor_mem hi)
    · exact omegaParity_succ_ne hi
    · exact fun e => omegaParity_succ_ne hj (e.trans h)

private theorem parity_add_right_iff {i j k : V} (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V))
    (hk : k ∈ˢ (omega : V)) :
    value omegaParity (ordinalAdd i k) = value omegaParity (ordinalAdd j k) ↔
      value omegaParity i = value omegaParity j := by
  refine natural_induction (fun k => value omegaParity (ordinalAdd i k) =
    value omegaParity (ordinalAdd j k) ↔ value omegaParity i = value omegaParity j) ?_ ?_ hk
  · rw [ordinalAdd_zero, ordinalAdd_zero]
  · intro n hn ih
    rw [ordinalAdd_succ _ (ordinal_natural hn), ordinalAdd_succ _ (ordinal_natural hn),
      parity_succ_eq_iff (ordinalAdd_mem_omega hi hn) (ordinalAdd_mem_omega hj hn), ih]

private theorem parity_two_steps {i : V} (hi : i ∈ˢ (omega : V)) :
    value omegaParity (vsucc (vsucc i)) = value omegaParity i :=
  twoColor_other (parityColor_mem (vsucc_mem_omega (vsucc_mem_omega hi))) (parityColor_mem hi)
    (parityColor_mem (vsucc_mem_omega hi)) (omegaParity_succ_ne (vsucc_mem_omega hi)) (omegaParity_succ_ne hi).symm

private theorem parity_add_double {i j : V} (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V)) :
    value omegaParity (ordinalAdd i (ordinalAdd j j)) = value omegaParity i := by
  refine natural_induction (fun j => value omegaParity (ordinalAdd i (ordinalAdd j j)) =
    value omegaParity i) ?_ ?_ hj
  · rw [ordinalAdd_zero, ordinalAdd_zero]
  · intro k hk ih
    have hkk := ordinalAdd_mem_omega hk hk
    rw [ordinalAdd_succ _ (ordinal_natural hk), ordinalAdd_succ_left_finite k hk,
      ordinalAdd_succ _ (ordinal_natural (vsucc_mem_omega hkk)), ordinalAdd_succ _ (ordinal_natural hkk),
      parity_two_steps (ordinalAdd_mem_omega hi hkk), ih]

private theorem ordinalSum_rotate_double {i j k : V} (hi : i ∈ˢ (omega : V))
    (hj : j ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) :
    ordinalAdd (ordinalAdd i j) (ordinalAdd i k) = ordinalAdd (ordinalAdd k j) (ordinalAdd i i) := by
  have hI := ordinal_natural hi
  have hJ := ordinal_natural hj
  have hK := ordinal_natural hk
  rw [← ordinalAdd_assoc hI hJ (ordinal_add hI hK), ordinalAdd_assoc hJ hI hK,
    ordinalAdd_comm_finite hj hi, ← ordinalAdd_assoc hI hJ hK,
    ordinalAdd_assoc hI hI (ordinal_add hJ hK), ordinalAdd_comm_finite hj hk,
    ordinalAdd_comm_finite (ordinalAdd_mem_omega hi hi) (ordinalAdd_mem_omega hk hj)]

/-- **Source:** Jech, Chapter 7, orbit equivalence in Exercise 7.10, p.87.
**Definition:** Two orbits meet when some natural stages have equal values.
**Rationale:** The condition identifies orbits with a shared future.
**Formalization:** Both stages and the graph evaluations are internal. -/
def NaturalOrdinalOrbitsMeet (f n m : V) : Prop :=
  ∃ i j, i ∈ˢ (omega : V) ∧ j ∈ˢ (omega : V) ∧
    naturalOrdinalIterate f i n = naturalOrdinalIterate f j m

/-- **Source:** Jech, Chapter 7, reflexivity of orbit equivalence, p.87.
**Statement:** An orbit meets itself.
**Proof:** Use the same initial stage twice.
**Formalization:** The initial stage is the internal empty ordinal. -/
theorem NaturalOrdinalOrbitsMeet.refl (f n : V) : NaturalOrdinalOrbitsMeet f n n :=
  ⟨empty, empty, empty_mem_omega, empty_mem_omega, rfl⟩

/-- **Source:** Jech, Chapter 7, symmetry of orbit equivalence, p.87.
**Statement:** Meeting of orbits is symmetric.
**Proof:** Exchange the two stages and reverse the equality.
**Formalization:** The witnesses retain their omega memberships. -/
theorem NaturalOrdinalOrbitsMeet.symm {f n m : V} (h : NaturalOrdinalOrbitsMeet f n m) :
    NaturalOrdinalOrbitsMeet f m n := by
  obtain ⟨i, j, hi, hj, he⟩ := h
  exact ⟨j, i, hj, hi, he.symm⟩

/-- **Source:** Jech, Chapter 7, transitivity of orbit equivalence, p.87.
**Statement:** Successive meetings of three orbits yield a meeting of the outer two orbits.
**Proof:** Advance the first meeting by the middle orbit's second stage and the second meeting by its first stage.
**Formalization:** Commutativity of finite ordinal addition aligns the middle stages. -/
theorem NaturalOrdinalOrbitsMeet.trans {f n m p : V} (h : NaturalOrdinalOrbitsMeet f n m)
    (h' : NaturalOrdinalOrbitsMeet f m p) : NaturalOrdinalOrbitsMeet f n p := by
  obtain ⟨i, j, hi, hj, he⟩ := h
  obtain ⟨k, l, hk, hl, he'⟩ := h'
  refine ⟨ordinalAdd k i, ordinalAdd j l, ordinalAdd_mem_omega hk hi, ordinalAdd_mem_omega hj hl, ?_⟩
  calc
    naturalOrdinalIterate f (ordinalAdd k i) n = naturalOrdinalIterate f k (naturalOrdinalIterate f i n) :=
      naturalOrdinalIterate_add f n hk hi
    _ = naturalOrdinalIterate f k (naturalOrdinalIterate f j m) := congrArg (naturalOrdinalIterate f k) he
    _ = naturalOrdinalIterate f j (naturalOrdinalIterate f k m) := by
      rw [← naturalOrdinalIterate_add f m hk hj, ← naturalOrdinalIterate_add f m hj hk, ordinalAdd_comm_finite hk hj]
    _ = naturalOrdinalIterate f j (naturalOrdinalIterate f l p) := congrArg (naturalOrdinalIterate f j) he'
    _ = naturalOrdinalIterate f (ordinalAdd j l) p := (naturalOrdinalIterate_add f p hj hl).symm

/-- **Source:** Jech, Chapter 7, successive increasing points in Exercise 7.10, p.87.
**Statement:** The orbit of a point meets the orbit beginning at its next point.
**Proof:** Use stages one and zero.
**Formalization:** The stage-one value is read from the actual map. -/
theorem NaturalOrdinalOrbitsMeet.next (f n : V) : NaturalOrdinalOrbitsMeet f n (value f n) := by
  refine ⟨vsucc empty, empty, vsucc_mem_omega empty_mem_omega, empty_mem_omega, ?_⟩
  rw [naturalOrdinalIterate_succ _ _ empty_mem_omega, naturalOrdinalIterate_zero, naturalOrdinalIterate_zero]

/-- **Source:** Jech, Chapter 7, selecting a representative in Exercise 7.10, p.87.
**Definition:** Choose the least natural with an increasing orbit meeting the given orbit.
**Rationale:** It gives every member of an increasing class the same reference point.
**Formalization:** The choice is a least-ordinal search in omega. -/
noncomputable def naturalOrdinalOrbitRepresentative (f n : V) : V :=
  ordinalLeast omega (fun m => HasIncreasingOrdinalOrbit f m ∧ NaturalOrdinalOrbitsMeet f n m)

private theorem representative_spec {f n : V} (hn : n ∈ˢ (omega : V)) (h : HasIncreasingOrdinalOrbit f n) :
    naturalOrdinalOrbitRepresentative f n ∈ˢ (omega : V) ∧
      HasIncreasingOrdinalOrbit f (naturalOrdinalOrbitRepresentative f n) ∧
      NaturalOrdinalOrbitsMeet f n (naturalOrdinalOrbitRepresentative f n) := by
  have hs := ordinalLeast_spec ordinal_omega
    (fun m => HasIncreasingOrdinalOrbit f m ∧ NaturalOrdinalOrbitsMeet f n m)
    ⟨n, hn, h, NaturalOrdinalOrbitsMeet.refl f n⟩
  exact ⟨hs.1, hs.2.1⟩

/-- **Source:** Jech, Chapter 7, common reference points in Exercise 7.10, p.87.
**Statement:** An increasing point and its next value have the same canonical representative.
**Proof:** Both candidates meet both orbits, so their respective leastness gives inclusion in both directions.
**Formalization:** The equality compares actual least ordinal representatives. -/
theorem naturalOrdinalOrbitRepresentative_step {f n : V} (hf : IsFunctionFrom f omega omega)
    (hn : n ∈ˢ (omega : V)) (h : HasIncreasingOrdinalOrbit f n) :
    naturalOrdinalOrbitRepresentative f (value f n) = naturalOrdinalOrbitRepresentative f n := by
  have hr := representative_spec hn h
  have hs := representative_spec (function_value_mem hf hn) h.step
  apply Subset.antisymm
  · exact ordinalLeast_subset ordinal_omega _ hr.1
      ⟨hr.2.1, (NaturalOrdinalOrbitsMeet.next f n).symm.trans hr.2.2⟩
  · exact ordinalLeast_subset ordinal_omega _ hs.1
      ⟨hs.2.1, (NaturalOrdinalOrbitsMeet.next f n).trans hs.2.2⟩

/-- **Source:** Jech, Chapter 7, meeting stages in Exercise 7.10, p.87.
**Definition:** The canonical meeting is the pair of the least meeting stage and its least compatible stage in the representative's orbit.
**Rationale:** The pair records an actual meeting between the two orbits.
**Formalization:** Each search is bounded by omega and the pair is Kuratowski's internal pair. -/
noncomputable def naturalOrdinalOrbitMeeting (f n : V) : V :=
  let r := naturalOrdinalOrbitRepresentative f n
  let i := ordinalLeast omega (fun i => ∃ j, j ∈ˢ (omega : V) ∧
    naturalOrdinalIterate f i n = naturalOrdinalIterate f j r)
  kpair i (ordinalLeast omega (fun j => naturalOrdinalIterate f i n = naturalOrdinalIterate f j r))

private theorem meeting_spec {f n : V} (hn : n ∈ˢ (omega : V)) (h : HasIncreasingOrdinalOrbit f n) :
    pairFirst (naturalOrdinalOrbitMeeting f n) ∈ˢ (omega : V) ∧
      pairSecond (naturalOrdinalOrbitMeeting f n) ∈ˢ (omega : V) ∧
      naturalOrdinalIterate f (pairFirst (naturalOrdinalOrbitMeeting f n)) n =
        naturalOrdinalIterate f (pairSecond (naturalOrdinalOrbitMeeting f n)) (naturalOrdinalOrbitRepresentative f n) := by
  obtain ⟨i, j, hi, hj, he⟩ := (representative_spec hn h).2.2
  let r := naturalOrdinalOrbitRepresentative f n
  let P := fun a => ∃ b, b ∈ˢ (omega : V) ∧ naturalOrdinalIterate f a n = naturalOrdinalIterate f b r
  have hfirst := ordinalLeast_spec ordinal_omega P ⟨i, hi, j, hj, he⟩
  have hsecond := ordinalLeast_spec ordinal_omega
    (fun b => naturalOrdinalIterate f (ordinalLeast omega P) n = naturalOrdinalIterate f b r) hfirst.2.1
  simp only [naturalOrdinalOrbitMeeting, pairFirst_kpair, pairSecond_kpair]
  exact ⟨hfirst.1, hsecond.1, hsecond.2.1⟩

private theorem meeting_parity {f n r i j k l : V} (hf : IsFunctionFrom f omega omega)
    (hr : r ∈ˢ (omega : V)) (hinc : HasIncreasingOrdinalOrbit f r)
    (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) (hl : l ∈ˢ (omega : V))
    (h : naturalOrdinalIterate f i n = naturalOrdinalIterate f j r)
    (h' : naturalOrdinalIterate f k n = naturalOrdinalIterate f l r) :
    value omegaParity (ordinalAdd i j) = value omegaParity (ordinalAdd k l) := by
  have he : naturalOrdinalIterate f (ordinalAdd k j) r = naturalOrdinalIterate f (ordinalAdd i l) r := by
    calc
      _ = naturalOrdinalIterate f k (naturalOrdinalIterate f j r) := naturalOrdinalIterate_add f r hk hj
      _ = naturalOrdinalIterate f k (naturalOrdinalIterate f i n) := congrArg (naturalOrdinalIterate f k) h.symm
      _ = naturalOrdinalIterate f i (naturalOrdinalIterate f k n) := by
        rw [← naturalOrdinalIterate_add f n hk hi, ← naturalOrdinalIterate_add f n hi hk, ordinalAdd_comm_finite hk hi]
      _ = naturalOrdinalIterate f i (naturalOrdinalIterate f l r) := congrArg (naturalOrdinalIterate f i) h'
      _ = _ := (naturalOrdinalIterate_add f r hi hl).symm
  have heq := hinc.index_injective hf hr (ordinalAdd_mem_omega hk hj) (ordinalAdd_mem_omega hi hl) he
  apply (parity_add_right_iff (ordinalAdd_mem_omega hi hj) (ordinalAdd_mem_omega hk hl)
    (ordinalAdd_mem_omega hi hk)).mp
  rw [ordinalSum_rotate_double hi hj hk, ordinalAdd_comm_finite hi hk,
    ordinalSum_rotate_double hk hl hi, parity_add_double (ordinalAdd_mem_omega hk hj) hi,
    parity_add_double (ordinalAdd_mem_omega hi hl) hk, heq]

/-- **Source:** Jech, Chapter 7, increasing-orbit parity in Exercise 7.10, p.87.
**Definition:** Label an increasing point by the parity of the sum of its canonical meeting stages.
**Rationale:** A shared reference point makes the labels compatible with advancement along the orbit.
**Formalization:** The parity value and both indices are internal natural ordinals. -/
noncomputable def naturalOrdinalIncreasingParity (f n : V) : V :=
  value omegaParity (ordinalAdd (pairFirst (naturalOrdinalOrbitMeeting f n))
    (pairSecond (naturalOrdinalOrbitMeeting f n)))

/-- **Source:** Jech, Chapter 7, the two increasing-orbit colors in Exercise 7.10, p.87.
**Statement:** The parity of an increasing natural orbit belongs to the ordinal two.
**Proof:** Both meeting stages are natural, their sum is natural, and omega parity takes values in two.
**Formalization:** The two colors are actual internal ordinals. -/
theorem naturalOrdinalIncreasingParity_mem {f n : V} (hn : n ∈ˢ (omega : V))
    (h : HasIncreasingOrdinalOrbit f n) :
    naturalOrdinalIncreasingParity f n ∈ˢ vsucc (vsucc empty) := by
  have hs := meeting_spec hn h
  exact parityColor_mem (ordinalAdd_mem_omega hs.1 hs.2.1)

/-- **Source:** Jech, Chapter 7, alternating increasing-orbit parity in Exercise 7.10, p.87.
**Statement:** The parity of an increasing orbit changes after one step.
**Proof:** The representative is unchanged. Advance the second stage of a meeting once and apply parity independence and successor alternation.
**Formalization:** The proof compares the actual colors assigned by the internal parity graph. -/
theorem naturalOrdinalIncreasingParity_step {f n : V} (hf : IsFunctionFrom f omega omega)
    (hn : n ∈ˢ (omega : V)) (h : HasIncreasingOrdinalOrbit f n) :
    naturalOrdinalIncreasingParity f (value f n) ≠ naturalOrdinalIncreasingParity f n := by
  let i := pairFirst (naturalOrdinalOrbitMeeting f n)
  let j := pairSecond (naturalOrdinalOrbitMeeting f n)
  let k := pairFirst (naturalOrdinalOrbitMeeting f (value f n))
  let l := pairSecond (naturalOrdinalOrbitMeeting f (value f n))
  let r := naturalOrdinalOrbitRepresentative f n
  have hs := meeting_spec hn h
  have ht := meeting_spec (function_value_mem hf hn) h.step
  have hr := representative_spec hn h
  have hleft : naturalOrdinalIterate f k (value f n) = naturalOrdinalIterate f l r := by
    simpa only [r, k, l, naturalOrdinalOrbitRepresentative_step hf hn h] using ht.2.2
  have hright : naturalOrdinalIterate f i (value f n) = naturalOrdinalIterate f (vsucc j) r := by
    rw [naturalOrdinalIterate_step f n hs.1, naturalOrdinalIterate_succ _ _ hs.1,
      naturalOrdinalIterate_succ _ _ hs.2.1]
    exact congrArg (value f) hs.2.2
  have he := meeting_parity hf hr.1 hr.2.1 ht.1 ht.2.1 hs.1 (vsucc_mem_omega hs.2.1) hleft hright
  change value omegaParity (ordinalAdd k l) ≠ value omegaParity (ordinalAdd i j)
  rw [he, ordinalAdd_succ _ (ordinal_natural hs.2.1)]
  exact omegaParity_succ_ne (ordinalAdd_mem_omega hs.1 hs.2.1)

end Jech.Chapter07
