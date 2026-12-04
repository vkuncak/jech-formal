import Jech.Foundations.FiniteFragment

/-!
# The conditional omega class

The ordinal comparison and least-element arguments use only the
restricted hypotheses. If a nonzero limit ordinal exists, its order
and Separation give the least nonzero limit ordinal. Otherwise every
ordinal belongs to the conditional omega class. In either case the
class contains zero, is closed under successor and admits induction
by taking a least counterexample in the successor of a given ordinal.
-/

namespace Jech.Foundations.FiniteFragment

universe u
variable {V : Type u} {m : V → V → Prop} (F : FiniteFragment V m)

/-- **Source:** Jech, Chapter 1, classes; restricted Exercise 2.4 statement.
**Definition:** A set represents a class when its members are exactly that class.
**Rationale:** The two directions distinguish a genuine representing set from a mere class bound.
**Formalization:** Uses only the fixed carrier and membership parameter. -/
def Represents (_G : FiniteFragment V m) (C : V → Prop) (A : V) : Prop :=
  ∀ x, m x A ↔ C x

/-- **Source:** Jech, Chapter 1, classes; restricted Exercise 2.4 statement.
**Definition:** A class is a set when some internal set represents it.
**Rationale:** An existential representing set is precisely the sethood assertion used in the exercise.
**Formalization:** No unbounded class collection is postulated. -/
def IsSetClass (G : FiniteFragment V m) (C : V → Prop) : Prop :=
  ∃ A, G.Represents C A

/-- **Source:** Jech, Chapters 1–2, inductive sets; Exercise 2.4(i).
**Definition:** An inductive set contains zero and is closed under successor.
**Rationale:** These two closure conditions are the source form of the Infinity assertion.
**Formalization:** Empty and successor are those derived in the restricted view. -/
def IsInductive (G : FiniteFragment V m) (I : V) : Prop :=
  m G.zero I ∧ ∀ x, m x I → m (G.successor x) I

/-- **Source:** Jech, Chapter 2, Exercise 2.4, the conditional omega definition.
**Definition:** A limit ordinal different from zero.
**Rationale:** Zero satisfies the limit definition and must be excluded when identifying the first infinite ordinal.
**Formalization:** Uses only the restricted ordinal and successor predicates. -/
def IsNonzeroLimit (G : FiniteFragment V m) (A : V) : Prop :=
  G.IsLimitOrdinal A ∧ A ≠ G.zero

/-- **Source:** Jech, Chapter 2, Exercise 2.4, the conditional omega definition.
**Definition:** A nonzero limit ordinal included in every nonzero limit ordinal.
**Rationale:** Inclusion is the non-strict comparison of ordinals.
**Formalization:** Existence of such an ordinal is proved rather than assumed. -/
def IsLeastNonzeroLimit (G : FiniteFragment V m) (A : V) : Prop :=
  G.IsNonzeroLimit A ∧ ∀ B, G.IsNonzeroLimit B → G.Subset A B

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Definition:** The members of the least nonzero limit when one exists;
otherwise, all ordinals.
**Rationale:** Preserves both branches of the exercise's omega convention.
**Formalization:** The least-limit branch is expressed by a witness; its
existence and uniqueness in the appropriate case are established below. -/
def OmegaClass (G : FiniteFragment V m) (x : V) : Prop :=
  (∃ W, G.IsLeastNonzeroLimit W ∧ m x W) ∨
    ((¬ ∃ W, G.IsNonzeroLimit W) ∧ G.IsOrdinal x)

/-- **Source:** Jech, Chapter 2, the empty ordinal, p. 20.
**Statement:** The specified empty set is an ordinal.
**Proof:** Every nontrivial premise of a membership order law requires a member.
**Formalization:** The order laws use the explicit empty-set field. -/
theorem zero_ordinal : F.IsOrdinal F.zero := by
  refine ⟨F.zero_transitive, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact (F.not_mem_zero x hx).elim
  · intro x y z hx
    exact (F.not_mem_zero x hx).elim
  · intro x y hx
    exact (F.not_mem_zero x hx).elim
  · intro B hsub hne
    obtain ⟨x, hx⟩ := hne
    exact (F.not_mem_zero x (hsub x hx)).elim

private theorem restrictWellOrder {A B : V} (hA : F.MembershipWellOrder A) (hBA : F.Subset B A) :
    F.MembershipWellOrder B where
  irrefl hx := hA.irrefl (hBA _ hx)
  trans hx hy hz := hA.trans (hBA _ hx) (hBA _ hy) (hBA _ hz)
  trichotomy hx hy := hA.trichotomy (hBA _ hx) (hBA _ hy)
  least D hD hne := hA.least D (fun x hx => hBA x (hD x hx)) hne

/-- **Source:** Jech, Chapter 2, Lemma 2.11(i), p. 20.
**Statement:** Every member of a restricted ordinal is an ordinal.
**Proof:** Transitivity puts the member and its predecessors inside the given ordinal,
where the order is transitive and restricts to a well-order.
**Formalization:** The proof only uses the local well-order of the given set. -/
theorem ordinal_of_member {A B : V} (hA : F.IsOrdinal A) (hB : m B A) : F.IsOrdinal B := by
  have hBA : F.Subset B A := fun x hx => hA.1 B x hB hx
  refine ⟨?_, F.restrictWellOrder hA.2 hBA⟩
  intro x y hx hy
  have hxA := hBA x hx
  exact hA.2.trans (hA.1 x y hxA hy) hxA hB hy hx

/-- **Source:** Jech, Chapter 2, successors of ordinals, p. 20.
**Statement:** Adding an ordinal as a greatest member gives another ordinal.
**Proof:** Extend the order by a terminal point. To find the least point of a
subset, first look among its old members, and use the terminal point if there are none.
**Formalization:** The old part of a subset is formed by restricted Separation. -/
theorem successor_ordinal {A : V} (hA : F.IsOrdinal A) : F.IsOrdinal (F.successor A) := by
  refine ⟨F.successor_transitive hA.1, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    rcases F.mem_successor.mp hx with hx | rfl
    · exact hA.2.irrefl hx
    · exact F.ordinal_not_mem_self hA
  · intro x y z _ _ hz hxy hyz
    rcases F.mem_successor.mp hz with hz | rfl
    · have hy := hA.1 z y hz hyz
      exact hA.2.trans (hA.1 y x hy hxy) hy hz hxy hyz
    · exact hA.1 y x hyz hxy
  · intro x y hx hy
    rcases F.mem_successor.mp hx with hx | rfl
    · rcases F.mem_successor.mp hy with hy | rfl
      · exact hA.2.trichotomy hx hy
      · exact Or.inl hx
    · rcases F.mem_successor.mp hy with hy | rfl
      · exact Or.inr (Or.inr hy)
      · exact Or.inr (Or.inl rfl)
  · intro B hB hne
    classical
    let D := F.sep B (fun x => m x A)
    by_cases hD : ∃ x, m x D
    · obtain ⟨a, ha, hleast⟩ := hA.2.least D (fun _ h => (F.mem_sep.mp h).2) hD
      have ⟨haB, haA⟩ := F.mem_sep.mp ha
      refine ⟨a, haB, ?_⟩
      intro x hx
      rcases F.mem_successor.mp (hB x hx) with hxA | rfl
      · exact hleast x (F.mem_sep.mpr ⟨hx, hxA⟩)
      · exact Or.inr haA
    · have heq : ∀ x, m x B → x = A := by
        intro x hx
        rcases F.mem_successor.mp (hB x hx) with hxA | he
        · exact (hD ⟨x, F.mem_sep.mpr ⟨hx, hxA⟩⟩).elim
        · exact he
      obtain ⟨a, ha⟩ := hne
      refine ⟨a, ha, ?_⟩
      exact fun x hx => Or.inl ((heq x hx).trans (heq a ha).symm)

/-- **Source:** Jech, Chapter 2, linear comparison of ordinals, p. 20.
**Statement:** Two restricted ordinals are comparable by membership or equality.
**Proof:** Their intersection is an ordinal subset of each. If it is proper in both,
it belongs to itself, which is impossible.
**Formalization:** The comparison uses only bounded Separation and the ordinal order laws. -/
theorem ordinal_trichotomy {A B : V} (hA : F.IsOrdinal A) (hB : F.IsOrdinal B) :
    m A B ∨ A = B ∨ m B A := by
  classical
  let C := F.sep A (fun x => m x B)
  have hCA : F.Subset C A := fun _ hx => (F.mem_sep.mp hx).1
  have hCB : F.Subset C B := fun _ hx => (F.mem_sep.mp hx).2
  have hC : F.IsOrdinal C := by
    refine ⟨?_, F.restrictWellOrder hA.2 hCA⟩
    intro x y hx hy
    obtain ⟨hxA, hxB⟩ := F.mem_sep.mp hx
    exact F.mem_sep.mpr ⟨hA.1 x y hxA hy, hB.1 x y hxB hy⟩
  by_cases hCAeq : C = A
  · have hAB : F.Subset A B := hCAeq ▸ hCB
    by_cases he : A = B
    · exact Or.inr (Or.inl he)
    · exact Or.inl (F.ordinal_mem_of_subset_of_ne hA hB hAB he)
  · by_cases hCBeq : C = B
    · have hBA : F.Subset B A := hCBeq ▸ hCA
      exact Or.inr (Or.inr (F.ordinal_mem_of_subset_of_ne hB hA hBA (fun he => hCAeq (hCBeq.trans he))))
    · have hmA := F.ordinal_mem_of_subset_of_ne hC hA hCA hCAeq
      have hmB := F.ordinal_mem_of_subset_of_ne hC hB hCB hCBeq
      exact (F.ordinal_not_mem_self hC (F.mem_sep.mpr ⟨hmA, hmB⟩)).elim

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** Existence of a nonzero limit ordinal gives a least nonzero limit ordinal.
**Proof:** Take the least nonzero limit below a given one whenever the bounded family
is inhabited. Otherwise the given ordinal is least.
**Formalization:** The search is a Separation inside the given ordinal. -/
theorem exists_least_nonzeroLimit {L : V} (hL : F.IsNonzeroLimit L) :
    ∃ W, F.IsLeastNonzeroLimit W := by
  classical
  let D := F.sep L F.IsNonzeroLimit
  have hLOrd := hL.1.1
  by_cases hne : ∃ x, m x D
  · obtain ⟨w, hwD, hleast⟩ := hLOrd.2.least D (fun _ h => (F.mem_sep.mp h).1) hne
    have ⟨hwL, hw⟩ := F.mem_sep.mp hwD
    refine ⟨w, hw, ?_⟩
    intro B hB
    rcases F.ordinal_trichotomy hw.1.1 hB.1.1 with h | he | h
    · exact fun x hx => hB.1.1.1 w x h hx
    · exact he.symm ▸ (fun _ hx => hx : F.Subset B B)
    · have hBL := hLOrd.1 w B hwL h
      rcases hleast B (F.mem_sep.mpr ⟨hBL, hB⟩) with he | h'
      · exact (F.ordinal_not_mem_self hw.1.1 (he ▸ h)).elim
      · exact (hLOrd.2.irrefl hwL (hLOrd.2.trans hwL hBL hwL h' h)).elim
  · refine ⟨L, hL, ?_⟩
    intro B hB
    rcases F.ordinal_trichotomy hLOrd hB.1.1 with h | he | h
    · exact fun x hx => hB.1.1.1 L x h hx
    · exact he.symm ▸ (fun _ hx => hx : F.Subset B B)
    · exact (hne ⟨B, F.mem_sep.mpr ⟨h, hB⟩⟩).elim

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** Every member of the conditional omega class is an ordinal.
**Proof:** In the least-limit branch it is a member of an ordinal.
**Formalization:** The other branch states ordinalhood directly. -/
theorem omegaClass_ordinal {x : V} (hx : F.OmegaClass x) : F.IsOrdinal x := by
  rcases hx with ⟨L, hL, hx⟩ | ⟨_, hx⟩
  · exact F.ordinal_of_member hL.1.1.1 hx
  · exact hx

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** The zero ordinal belongs to the conditional omega class.
**Proof:** If a nonzero limit exists, zero belongs to the least one.
**Formalization:** In the other branch zero qualifies as an ordinal. -/
theorem zero_omegaClass : F.OmegaClass F.zero := by
  classical
  by_cases h : ∃ L, F.IsNonzeroLimit L
  · obtain ⟨L, hL⟩ := h
    obtain ⟨W, hW⟩ := F.exists_least_nonzeroLimit hL
    exact Or.inl ⟨W, hW, F.zero_mem_ordinal hW.1.1.1 hW.1.2⟩
  · exact Or.inr ⟨h, F.zero_ordinal⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** A member of an ordinal in the conditional omega class also belongs to the class.
**Proof:** Use transitivity of the least nonzero limit or inheritance of ordinalhood.
**Formalization:** This is downward closure under internal membership. -/
theorem omegaClass_of_member {x y : V} (hy : F.OmegaClass y) (hx : m x y) : F.OmegaClass x := by
  rcases hy with ⟨L, hL, hy⟩ | ⟨h, hy⟩
  · exact Or.inl ⟨L, hL, hL.1.1.1.1 y x hy hx⟩
  · exact Or.inr ⟨h, F.ordinal_of_member hy hx⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** The conditional omega class is closed under ordinal successor.
**Proof:** The successor of a member of a nonzero limit is a proper ordinal subset.
**Formalization:** In the no-limit branch the successor is an ordinal. -/
theorem successor_omegaClass {x : V} (hx : F.OmegaClass x) : F.OmegaClass (F.successor x) := by
  have hxOrd := F.omegaClass_ordinal hx
  have hs := F.successor_ordinal hxOrd
  rcases hx with ⟨L, hL, hx⟩ | ⟨h, _⟩
  · refine Or.inl ⟨L, hL, F.ordinal_mem_of_subset_of_ne hs hL.1.1.1 ?_ (Ne.symm (hL.1.1.2 x hxOrd))⟩
    intro y hy
    rcases F.mem_successor.mp hy with hy | rfl
    · exact hL.1.1.1.1 x y hx hy
    · exact hx
  · exact Or.inr ⟨h, hs⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** Each nonzero member of the conditional omega class is an ordinal successor.
**Proof:** A nonzero limit in the class contradicts either the least limit's
minimality or the absence of nonzero limits.
**Formalization:** Its predecessor belongs to the same class. -/
theorem omegaClass_zero_or_successor {x : V} (hx : F.OmegaClass x) :
    x = F.zero ∨ ∃ y, F.OmegaClass y ∧ x = F.successor y := by
  classical
  by_cases he : x = F.zero
  · exact Or.inl he
  · have hOrd := F.omegaClass_ordinal hx
    have hs : ∃ y, F.IsOrdinal y ∧ x = F.successor y := by
      apply Classical.byContradiction
      intro h
      have hLim : F.IsNonzeroLimit x := ⟨⟨hOrd, fun y hy he' => h ⟨y, hy, he'⟩⟩, he⟩
      rcases hx with ⟨W, hW, hxW⟩ | ⟨hNo, _⟩
      · exact F.ordinal_not_mem_self hOrd (hW.2 x hLim x hxW)
      · exact hNo ⟨x, hLim⟩
    obtain ⟨y, _, hxy⟩ := hs
    exact Or.inr ⟨y, F.omegaClass_of_member hx (hxy.symm ▸ F.self_mem_successor y), hxy⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** Least-element induction holds on the conditional omega class.
**Proof:** A failed property at a point gives a nonempty set of failures inside
its successor. Take the least failure in that set.
**Formalization:** Induction uses an actual bounded set of predecessors. -/
theorem omegaClass_strong_induction (P : V → Prop)
    (step : ∀ a, F.OmegaClass a → (∀ b, m b a → P b) → P a)
    {x : V} (hx : F.OmegaClass x) : P x := by
  classical
  apply Classical.byContradiction
  intro hfail
  let D := F.sep (F.successor x) (fun a => ¬ P a)
  have hs := F.successor_ordinal (F.omegaClass_ordinal hx)
  obtain ⟨a, haD, hleast⟩ := hs.2.least D (fun _ ha => (F.mem_sep.mp ha).1)
    ⟨x, F.mem_sep.mpr ⟨F.self_mem_successor x, hfail⟩⟩
  have ⟨ha, hnot⟩ := F.mem_sep.mp haD
  apply hnot
  apply step a (F.omegaClass_of_member (F.successor_omegaClass hx) ha)
  intro b hb
  apply Classical.byContradiction
  intro hnotb
  have hb' := hs.1 a b ha hb
  rcases hleast b (F.mem_sep.mpr ⟨hb', hnotb⟩) with he | hab
  · exact hs.2.irrefl ha (he ▸ hb)
  · exact hs.2.irrefl ha (hs.2.trans ha hb' ha hab hb)

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** A property that holds at zero and is inherited by successor holds on the conditional omega class.
**Proof:** Use least-element induction and the zero-or-successor property.
**Formalization:** The step uses the actual predecessor set. -/
theorem omegaClass_induction (P : V → Prop) (hzero : P F.zero)
    (hstep : ∀ a, F.OmegaClass a → P a → P (F.successor a))
    {x : V} (hx : F.OmegaClass x) : P x := by
  apply F.omegaClass_strong_induction P _ hx
  intro a ha ih
  rcases F.omegaClass_zero_or_successor ha with rfl | ⟨b, hb, rfl⟩
  · exact hzero
  · exact hstep b hb (ih b (F.self_mem_successor b))

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** Every inductive set contains every member of the conditional omega class.
**Proof:** Apply the class induction principle to membership in the inductive set.
**Formalization:** No set representing the class is required. -/
theorem omegaClass_mem_inductive {I x : V} (hI : F.IsInductive I) (hx : F.OmegaClass x) : m x I :=
  F.omegaClass_induction (fun a => m a I) hI.1 (fun _ _ ha => hI.2 _ ha) hx

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** A set representing the conditional omega class is inductive.
**Proof:** The class contains zero and is closed under successor.
**Formalization:** Membership in the representing set is exactly the class predicate. -/
theorem represents_omegaClass_inductive {W : V} (hW : F.Represents F.OmegaClass W) : F.IsInductive W :=
  ⟨(hW _).mpr F.zero_omegaClass, fun _ ha => (hW _).mpr (F.successor_omegaClass ((hW _).mp ha))⟩

end Jech.Foundations.FiniteFragment
