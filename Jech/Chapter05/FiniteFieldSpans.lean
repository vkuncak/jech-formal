import Jech.Chapter05.AdjoinFieldMap

/-!
# Finite spans in field extensions

To prove that algebraicity passes through a tower, we use finite lists of
generators over the bottom field. A sufficiently long list of points in
such a span has a nonzero linear relation. The proof eliminates one
generator at a time by combining two relations with disjoint supports.
-/

namespace Jech.Chapter05

open Lean.Grind

universe u v
variable {K : Type u} {L : Type v} [Field K] [Field L]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Membership in the span of a finite list means that the
point is a linear combination of the list over the smaller field.
**Rationale:** Recursion exposes the contribution of one generator.
**Formalization:** The recursive predicate takes a finite list of points and a coefficient embedding. -/
def inFieldSpan (f : K → L) : List L → L → Prop
  | [], x => x = 0
  | a :: s, x => ∃ c : K, ∃ y, inFieldSpan f s y ∧ x = f c * a + y

namespace inFieldSpan

variable {f : K → L} {s t : List L} {a b x y : L}

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** Every span contains zero.
**Proof:** Take every coefficient to be zero.
**Formalization:** The zero law is available for both empty and nonempty lists. -/
theorem zero (hf : FieldMap f) (s : List L) : inFieldSpan f s 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ⟨0,0,ih,by rw [hf.map_zero]; grind⟩

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** The span of a list contains its generators.
**Proof:** Assign coefficient one at a matching position and zero elsewhere.
**Formalization:** The argument uses list membership and does not require distinct generators. -/
theorem of_mem (hf : FieldMap f) (hx : x ∈ s) : inFieldSpan f s x := by
  induction s with
  | nil => cases hx
  | cons a s ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨1,0,zero hf s,by rw [hf.map_one]; grind⟩
    · exact ⟨0,x,ih hx,by rw [hf.map_zero]; grind⟩

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** A finite span is closed under addition.
**Proof:** Add the coefficients of each generator.
**Formalization:** The field map preserves coefficient addition. -/
theorem add (hf : FieldMap f) (hx : inFieldSpan f s x) (hy : inFieldSpan f s y) :
    inFieldSpan f s (x+y) := by
  induction s generalizing x y with
  | nil => simp [inFieldSpan] at hx hy ⊢; grind
  | cons a s ih =>
    obtain ⟨c,r,hr,rfl⟩ := hx
    obtain ⟨d,t,ht,rfl⟩ := hy
    exact ⟨c+d,r+t,ih hr ht,by rw [hf.map_add]; grind⟩

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** A finite span is closed under scaling by the smaller field.
**Proof:** Multiply all the coefficients by the same scalar.
**Formalization:** Use the image of the scalar under the coefficient map. -/
theorem scale (hf : FieldMap f) (c : K) (hx : inFieldSpan f s x) :
    inFieldSpan f s (f c * x) := by
  induction s generalizing x with
  | nil => simp [inFieldSpan] at hx ⊢; grind
  | cons a s ih =>
    obtain ⟨d,r,hr,rfl⟩ := hx
    exact ⟨c*d,f c*r,ih hr,by rw [hf.map_mul]; grind⟩

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** A finite span contains an entire span when it contains
that span's generators.
**Proof:** Close under scalars and sums along the generating list.
**Formalization:** The target span can have a different generating list. -/
theorem absorb (hf : FieldMap f) (h : ∀ a, a ∈ s → inFieldSpan f t a)
    (hx : inFieldSpan f s x) : inFieldSpan f t x := by
  induction s generalizing x with
  | nil =>
    have hx0 : x = 0 := hx
    rw [hx0]
    exact zero hf t
  | cons a s ih =>
    obtain ⟨c,r,hr,rfl⟩ := hx
    exact add hf (scale hf c (h a (by simp))) (ih (fun a ha => h a (by simp [ha])) hr)

omit [Field K] in
/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** Multiplying a point by an extension-field element
puts it in the span of the scaled list.
**Proof:** Distribute multiplication over the linear combination.
**Formalization:** Scaling the target generators leaves the coefficient map unchanged. -/
theorem mul_left (a : L) (hx : inFieldSpan f s x) :
    inFieldSpan f (s.map (a * ·)) (a * x) := by
  induction s generalizing x with
  | nil => simp [inFieldSpan] at hx ⊢; grind
  | cons b s ih =>
    obtain ⟨c,r,hr,rfl⟩ := hx
    exact ⟨c,a*r,ih hr,by grind⟩

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** The pairwise products of two lists span all products from
their respective spans.
**Proof idea:** First distribute over one list, then expand the coefficient
of every generator of the other list.
**Formalization:** A flat map of the two finite lists enumerates all generator products. -/
theorem mul (hf : FieldMap f) (hx : inFieldSpan f s x) (hy : inFieldSpan f t y) :
    inFieldSpan f (s.flatMap (fun a => t.map (a * ·))) (x*y) := by
  rw [CommRing.mul_comm x y]
  apply absorb hf _ (mul_left y hx)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [CommRing.mul_comm y b]
  apply absorb hf _ (mul_left b hy)
  intro z hz
  exact of_mem hf (List.mem_flatMap.mpr ⟨b,hb,hz⟩)

end inFieldSpan

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Definition:** Sum the sequence up to the given length, beginning at zero.
**Rationale:** The same operation sums coordinate relations and their values.
**Formalization:** Only natural-number recursion and addition are needed. -/
def fieldSum {F : Type u} [Zero F] [Add F] : Nat → (Nat → F) → F
  | 0, _ => 0
  | n+1, a => fieldSum n a + a n

private theorem fieldSum_zero {F : Type u} [CommRing F] (n : Nat) :
    fieldSum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fieldSum, ih, Semiring.add_zero]

private theorem fieldSum_congr {F : Type u} [Zero F] [Add F] {n : Nat} {a b : Nat → F}
    (h : ∀ i < n, a i = b i) : fieldSum n a = fieldSum n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fieldSum, fieldSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem fieldSum_delta {F : Type u} [CommRing F] (n j : Nat) (a : F) :
    fieldSum n (fun i => if i = j then a else 0) = if j < n then a else 0 := by
  induction n with
  | zero => simp [fieldSum]
  | succ n ih =>
    rw [fieldSum, ih]
    by_cases h : j < n
    · simp [h, show n ≠ j by omega, show j < n+1 by omega, Semiring.add_zero]
    · by_cases e : n = j
      · simp [e]; grind
      · simp [h, e, show ¬ j < n+1 by omega, Semiring.add_zero]

private theorem fieldSum_pair {f : K → L} (hf : FieldMap (K := K) (L := L) f)
    (n : Nat) (a c : Nat → K) (y : Nat → L) (b : L) :
    fieldSum n (fun i => f (c i) * (f (a i) * b + y i)) =
      f (fieldSum n (fun i => c i * a i)) * b + fieldSum n (fun i => f (c i) * y i) := by
  induction n with
  | zero => simp [fieldSum, hf.map_zero, Semiring.zero_mul, Semiring.add_zero]
  | succ n ih =>
    simp only [fieldSum, ih, hf.map_add, hf.map_mul]
    grind

private theorem fieldSum_combine {f : K → L} (hf : FieldMap (K := K) (L := L) f)
    (n : Nat) (c d : Nat → K) (a b : K) (x : Nat → L) :
    fieldSum n (fun i => f (a*d i + (-b)*c i) * x i) =
      f a * fieldSum n (fun i => f (d i) * x i) +
      (-(f b)) * fieldSum n (fun i => f (c i) * x i) := by
  induction n with
  | zero => simp [fieldSum, Semiring.mul_zero, Semiring.add_zero]
  | succ n ih =>
    simp only [fieldSum]
    rw [ih, hf.map_add, hf.map_mul, hf.map_mul, hf.map_neg]
    grind

private theorem dependence_block {f : K → L} (hf : FieldMap f) (s : List L)
    (x : Nat → L) (hx : ∀ i, inFieldSpan f s (x i)) (n m : Nat)
    (hm : m + 2 ^ s.length ≤ n) :
    ∃ c : Nat → K, (∀ i, i < m ∨ m + 2 ^ s.length ≤ i → c i = 0) ∧
      (∃ i, i < n ∧ c i ≠ 0) ∧ fieldSum n (fun i => f (c i) * x i) = 0 := by
  classical
  induction s generalizing x m with
  | nil =>
    refine ⟨fun i => if i = m then 1 else 0, ?_, ⟨m,by simp only [List.length_nil, Nat.pow_zero] at hm; omega,by simp [Ne.symm Field.zero_ne_one]⟩, ?_⟩
    · intro i hi
      simp only [List.length_nil, Nat.pow_zero] at hi
      exact ite_eq_right (by omega)
    · apply (fieldSum_congr (b := fun _ => (0 : L)) ?_).trans (fieldSum_zero n)
      intro i _
      have hi : x i = 0 := hx i
      rw [hi, Semiring.mul_zero]
  | cons b s ih =>
    have hx' (i : Nat) : ∃ c : K, ∃ y, inFieldSpan f s y ∧ x i = f c * b + y := hx i
    let a (i : Nat) := Classical.choose (hx' i)
    let y (i : Nat) := Classical.choose (Classical.choose_spec (hx' i))
    have hy (i : Nat) : inFieldSpan f s (y i) :=
      (Classical.choose_spec (Classical.choose_spec (hx' i))).1
    have hxy (i : Nat) : x i = f (a i) * b + y i :=
      (Classical.choose_spec (Classical.choose_spec (hx' i))).2
    have hs : 2 ^ (b :: s).length = 2 ^ s.length + 2 ^ s.length := by
      simp [Nat.pow_succ, Nat.mul_two]
    rw [hs] at hm
    have hm' : m + 2 ^ s.length + 2 ^ s.length ≤ n := by simpa only [Nat.add_assoc] using hm
    obtain ⟨c, hc0, hcw, hc⟩ := ih y hy m (Nat.le_trans (Nat.le_add_right _ _) hm')
    obtain ⟨d, hd0, hdw, hd⟩ := ih y hy (m + 2 ^ s.length) hm'
    let A := fieldSum n (fun i => c i * a i)
    let B := fieldSum n (fun i => d i * a i)
    have hc' : fieldSum n (fun i => f (c i) * x i) = f A * b := by
      calc
        _ = fieldSum n (fun i => f (c i) * (f (a i) * b + y i)) := fieldSum_congr (fun i _ => by rw [hxy i])
        _ = _ := by rw [fieldSum_pair hf, hc, Semiring.add_zero]
    have hd' : fieldSum n (fun i => f (d i) * x i) = f B * b := by
      calc
        _ = fieldSum n (fun i => f (d i) * (f (a i) * b + y i)) := fieldSum_congr (fun i _ => by rw [hxy i])
        _ = _ := by rw [fieldSum_pair hf, hd, Semiring.add_zero]
    by_cases hA : A = 0
    · refine ⟨c, fun i hi => hc0 i (by omega), hcw, ?_⟩
      rw [hc', hA, hf.map_zero, Semiring.zero_mul]
    · refine ⟨fun i => A * d i + (-B) * c i, ?_, ?_, ?_⟩
      · intro i hi
        change A * d i + (-B) * c i = 0
        rw [hc0 i (by omega), hd0 i (by omega)]
        grind
      · obtain ⟨i,hin,hdi⟩ := hdw
        have hi : m + 2 ^ s.length ≤ i := by
          apply Classical.byContradiction
          intro hn
          exact hdi (hd0 i (by omega))
        refine ⟨i,hin,?_⟩
        change A * d i + (-B) * c i ≠ 0
        rw [hc0 i (Or.inr hi), Semiring.mul_zero, Semiring.add_zero]
        intro hz
        exact (Field.of_mul_eq_zero hz).elim hA hdi
      · rw [fieldSum_combine hf, hc', hd']
        grind

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic, p. 50.
**Statement:** A sequence in a finite span satisfies a nonzero linear relation.
**Proof:** Cancel one generator at a time using relations supported on
disjoint consecutive blocks. At each step the required block length doubles.
**Formalization:** The relation keeps its actual coefficient function and a
nonzero witness in the finite summation range. -/
theorem finiteFieldSpan_dependence {f : K → L} (hf : FieldMap f) (s : List L)
    (x : Nat → L) (hx : ∀ i, inFieldSpan f s (x i)) :
    ∃ n : Nat, ∃ c : Nat → K, (∃ i, i < n ∧ c i ≠ 0) ∧
      fieldSum n (fun i => f (c i) * x i) = 0 := by
  obtain ⟨c,_,hne,h⟩ := dependence_block hf s x hx (2^s.length) 0 (by omega)
  exact ⟨_,c,hne,h⟩

end Jech.Chapter05
