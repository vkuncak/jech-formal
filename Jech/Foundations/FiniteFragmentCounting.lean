import Jech.Foundations.FiniteFragmentOrdinals

/-!
# Internal finite counting without Infinity

An injective assignment from a finite ordinal's successor to the
ordinal would produce a corresponding assignment for the preceding
step. If the new largest output occurs on the old domain, exchange it
with the output of the new largest input before restricting. The
empty case is impossible, and least-element induction gives the
finite pigeonhole principle across the conditional omega class.

An infinite set has an internal subset counted by each member of that
class. Extend a counting graph by adjoining one ordered pair whose
input is the current ordinal and whose output is a point outside the
counted subset. Finite ordinal sizes are unique, so Replacement on the
set of finite subsets collects exactly the conditional omega class.
-/

namespace Jech.Foundations.FiniteFragment

universe u
variable {V : Type u} {m : V → V → Prop} (F : FiniteFragment V m)

private def InjectiveAssignment (_F : FiniteFragment V m) (g : V → V) (A B : V) : Prop :=
  (∀ x, m x A → m (g x) B) ∧
    ∀ x y, m x A → m y A → g x = g y → x = y

private theorem successor_no_injectiveAssignment {n : V} (hn : F.OmegaClass n) :
    ¬ ∃ g, F.InjectiveAssignment g (F.successor n) n := by
  classical
  apply F.omegaClass_induction (fun k => ¬ ∃ g, F.InjectiveAssignment g (F.successor k) k) _ _ hn
  · rintro ⟨g, hg⟩
    exact F.not_mem_zero _ (hg.1 F.zero (F.self_mem_successor F.zero))
  · intro k hk ih
    rintro ⟨g, hg⟩
    let s := F.successor k
    have hs : ¬ m s s := F.ordinal_not_mem_self (F.successor_ordinal (F.omegaClass_ordinal hk))
    have hin {x : V} (hx : m x s) : m x (F.successor s) := F.mem_successor.mpr (Or.inl hx)
    have htop {x : V} (hx : m x s) : g x ≠ g s := by
      intro h
      have he := hg.2 x s (hin hx) (F.self_mem_successor s) h
      exact hs (he ▸ hx)
    have hgs := hg.1 s (F.self_mem_successor s)
    let g' (x : V) := if g x = k then g s else g x
    apply ih
    refine ⟨g', ?_, ?_⟩
    · intro x hx
      by_cases h : g x = k
      · have hsk : g s ≠ k := fun he => htop hx (h.trans he.symm)
        simpa [g', h] using (F.mem_successor.mp hgs).resolve_right hsk
      · simpa [g', h] using (F.mem_successor.mp (hg.1 x (hin hx))).resolve_right h
    · intro x y hx hy he
      by_cases hxk : g x = k
      · by_cases hyk : g y = k
        · exact hg.2 x y (hin hx) (hin hy) (hxk.trans hyk.symm)
        · have hyTop : g s = g y := by simpa [g', hxk, hyk] using he
          exact (htop hy hyTop.symm).elim
      · by_cases hyk : g y = k
        · have hxTop : g x = g s := by simpa [g', hxk, hyk] using he
          exact (htop hx hxTop).elim
        · apply hg.2 x y (hin hx) (hin hy)
          simpa [g', hxk, hyk] using he

/-- **Source:** Jech, Chapter 1, internal bijections, pp. 11–12.
**Statement:** A set has a bijection with itself.
**Proof:** The identity assignment has an internal graph and satisfies the bijection laws.
**Formalization:** Replacement takes place on the given set. -/
theorem hasBijection_refl (A : V) : F.HasBijection A A :=
  F.hasBijection_iff_assignment.mpr ⟨id, fun _ hx => hx, fun _ _ _ _ he => he,
    fun y hy => ⟨y, hy, rfl⟩⟩

/-- **Source:** Jech, Chapter 1, inverses of bijections, pp. 11–12.
**Statement:** An internal bijection can be reversed.
**Proof:** Every target point has a unique preimage, and the preimage assignment
gives a bijection in the reverse direction.
**Formalization:** Replacement on the target forms the inverse graph. -/
theorem hasBijection_symm {A B : V} (hf : F.HasBijection A B) : F.HasBijection B A := by
  classical
  obtain ⟨f, hf⟩ := hf
  let g (y : V) := if h : ∃ x, m (F.orderedPair x y) f then Classical.choose h else F.zero
  have hg (y : V) (hy : m y B) : m (F.orderedPair (g y) y) f := by
    dsimp only [g]
    rw [dite_eq_left (hf.onto y hy)]
    exact Classical.choose_spec (hf.onto y hy)
  apply F.hasBijection_iff_assignment.mpr
  refine ⟨g, ?_, ?_, ?_⟩
  · intro y hy
    exact (F.bijectionGraph_pair_typed hf (hg y hy)).1
  · intro y z hy hz he
    apply hf.singleValued (g y) y z (hg y hy)
    rw [he]
    exact hg z hz
  · intro x hx
    obtain ⟨y, hxy⟩ := hf.total x hx
    have hy := (F.bijectionGraph_pair_typed hf hxy).2
    exact ⟨y, hy, hf.injective (g y) x y (hg y hy) hxy⟩

/-- **Source:** Jech, Chapter 1, composition of bijections, pp. 11–12.
**Statement:** Internal bijections compose.
**Proof:** Evaluate the two graphs on their domains and compose those assignments.
**Formalization:** Replacement on the first carrier gives the composite graph. -/
theorem hasBijection_trans {A B C : V} (hf : F.HasBijection A B) (hg : F.HasBijection B C) :
    F.HasBijection A C := by
  obtain ⟨f, hF⟩ := F.hasBijection_iff_assignment.mp hf
  obtain ⟨g, hG⟩ := F.hasBijection_iff_assignment.mp hg
  apply F.hasBijection_iff_assignment.mpr
  refine ⟨fun x => g (f x), fun x hx => hG.1 _ (hF.1 x hx), ?_, ?_⟩
  · intro x y hx hy he
    exact hF.2.1 x y hx hy (hG.2.1 (f x) (f y) (hF.1 x hx) (hF.1 y hy) he)
  · intro z hz
    obtain ⟨y, hy, he⟩ := hG.2.2 z hz
    obtain ⟨x, hx, he'⟩ := hF.2.2 y hy
    exact ⟨x, hx, (congrArg g he').trans he⟩

private theorem ordinal_no_smaller_bijection {n A : V} (hn : F.OmegaClass n) (hA : F.IsOrdinal A)
    (hnA : m n A) (hf : F.HasBijection A n) : False := by
  apply F.successor_no_injectiveAssignment hn
  obtain ⟨g, hG⟩ := F.hasBijection_iff_assignment.mp hf
  have hsub : F.Subset (F.successor n) A := by
    intro x hx
    rcases F.mem_successor.mp hx with hx | rfl
    · exact hA.1 n x hnA hx
    · exact hnA
  exact ⟨g, fun x hx => hG.1 x (hsub x hx),
    fun x y hx hy he => hG.2.1 x y (hsub x hx) (hsub y hy) he⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4 finite cardinalities, p. 26.
**Statement:** Two members of the conditional omega class counting the same set are equal.
**Proof:** Otherwise the larger ordinal would admit a bijection to the smaller,
contrary to finite pigeonhole applied to the successor of the smaller.
**Formalization:** The counting hypotheses assert existence of internal graphs. -/
theorem omegaClass_size_unique {a b X : V} (ha : F.OmegaClass a) (hb : F.OmegaClass b)
    (hAX : F.HasBijection a X) (hBX : F.HasBijection b X) : a = b := by
  have haOrd := F.omegaClass_ordinal ha
  have hbOrd := F.omegaClass_ordinal hb
  rcases F.ordinal_trichotomy haOrd hbOrd with hab | he | hba
  · exact (F.ordinal_no_smaller_bijection ha hbOrd hab
      (F.hasBijection_trans hBX (F.hasBijection_symm hAX))).elim
  · exact he
  · exact (F.ordinal_no_smaller_bijection hb haOrd hba
      (F.hasBijection_trans hAX (F.hasBijection_symm hBX))).elim

private theorem mem_extended_pair {f a b x y : V} :
    m (F.orderedPair a b) (F.binaryUnion f (F.singleton (F.orderedPair x y))) ↔
      m (F.orderedPair a b) f ∨ (a = x ∧ b = y) := by
  rw [F.mem_binaryUnion, F.mem_singleton]
  exact ⟨fun h => h.imp id F.orderedPair_injective,
    fun h => h.imp id (fun he => by rw [he.1, he.2])⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, extending a counting graph, p. 26.
**Statement:** Adjoining a fresh input and a fresh output extends an internal bijection
by one ordered pair.
**Proof:** The original pairs give the old function and one new pair accounts for
both new points. Freshness rules out any collision.
**Formalization:** The extended graph and both extended carriers are binary unions
with singletons. -/
theorem bijectionGraph_adjoin {f A B a b : V} (hf : F.IsBijectionGraph f A B)
    (ha : ¬ m a A) (hb : ¬ m b B) :
    F.IsBijectionGraph (F.binaryUnion f (F.singleton (F.orderedPair a b)))
      (F.binaryUnion A (F.singleton a)) (F.binaryUnion B (F.singleton b)) := by
  have hiA (x : V) (hx : m x A) : m x (F.binaryUnion A (F.singleton a)) :=
    F.mem_binaryUnion.mpr (Or.inl hx)
  have hiB (y : V) (hy : m y B) : m y (F.binaryUnion B (F.singleton b)) :=
    F.mem_binaryUnion.mpr (Or.inl hy)
  have hnewA : m a (F.binaryUnion A (F.singleton a)) :=
    F.mem_binaryUnion.mpr (Or.inr (F.mem_singleton.mpr rfl))
  have hnewB : m b (F.binaryUnion B (F.singleton b)) :=
    F.mem_binaryUnion.mpr (Or.inr (F.mem_singleton.mpr rfl))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases F.mem_binaryUnion.mp hp with hp | hp
    · obtain ⟨x, hx, y, hy, he⟩ := hf.typed _ hp
      exact ⟨x, hiA x hx, y, hiB y hy, he⟩
    · exact ⟨a, hnewA, b, hnewB, F.mem_singleton.mp hp⟩
  · intro x hx
    rcases F.mem_binaryUnion.mp hx with hx | hx
    · obtain ⟨y, hxy⟩ := hf.total x hx
      exact ⟨y, F.mem_extended_pair.mpr (Or.inl hxy)⟩
    · exact ⟨b, F.mem_extended_pair.mpr (Or.inr ⟨F.mem_singleton.mp hx, rfl⟩)⟩
  · intro x y z hy hz
    rcases F.mem_extended_pair.mp hy with hy | ⟨hxa, hyb⟩
    · rcases F.mem_extended_pair.mp hz with hz | ⟨hxa, _⟩
      · exact hf.singleValued x y z hy hz
      · exact (ha (hxa ▸ (F.bijectionGraph_pair_typed hf hy).1)).elim
    · rcases F.mem_extended_pair.mp hz with hz | ⟨_, hzb⟩
      · exact (ha (hxa ▸ (F.bijectionGraph_pair_typed hf hz).1)).elim
      · exact hyb.trans hzb.symm
  · intro y hy
    rcases F.mem_binaryUnion.mp hy with hy | hy
    · obtain ⟨x, hxy⟩ := hf.onto y hy
      exact ⟨x, F.mem_extended_pair.mpr (Or.inl hxy)⟩
    · exact ⟨a, F.mem_extended_pair.mpr (Or.inr ⟨rfl, F.mem_singleton.mp hy⟩)⟩
  · intro x y z hx hy
    rcases F.mem_extended_pair.mp hx with hx | ⟨hxa, hzb⟩
    · rcases F.mem_extended_pair.mp hy with hy | ⟨_, hzb⟩
      · exact hf.injective x y z hx hy
      · exact (hb (hzb ▸ (F.bijectionGraph_pair_typed hf hx).2)).elim
    · rcases F.mem_extended_pair.mp hy with hy | ⟨hya, _⟩
      · exact (hb (hzb ▸ (F.bijectionGraph_pair_typed hf hy).2)).elim
      · exact hxa.trans hya.symm

/-- **Source:** Jech, Chapter 2, Exercise 2.4 and the definition of finite, pp. 20, 26.
**Definition:** A set is finite if some member of the conditional omega class
admits an internal counting bijection onto it.
**Rationale:** Finiteness uses the exercise's conditional omega convention.
**Formalization:** The ordinal size and the graph are internal sets. -/
def FiniteSet (G : FiniteFragment V m) (X : V) : Prop :=
  ∃ n, G.OmegaClass n ∧ G.HasBijection n X

/-- **Source:** Jech, Chapter 2, Exercise 2.4(ii), p. 26.
**Definition:** An infinite set has no finite counting bijection.
**Rationale:** Infinitude is expressed as failure of the actual finite counting condition.
**Formalization:** This negates the internal graph-based finite predicate. -/
def InfiniteSet (G : FiniteFragment V m) (X : V) : Prop := ¬ G.FiniteSet X

/-- **Source:** Jech, Chapter 2, Exercise 2.4(ii) implies (iii), p. 26.
**Statement:** Every member of the conditional omega class counts a subset of any infinite set.
**Proof:** Induct on the class ordinal. The empty graph counts the empty set, and
infinitude supplies a fresh output with which to extend the counting graph.
**Formalization:** The induction ranges over internal ordinals and produces actual subsets and graphs. -/
theorem infinite_has_counted_subset {X n : V} (hX : F.InfiniteSet X) (hn : F.OmegaClass n) :
    ∃ Y, F.Subset Y X ∧ F.HasBijection n Y := by
  classical
  apply F.omegaClass_induction (fun k => ∃ Y, F.Subset Y X ∧ F.HasBijection k Y) _ _ hn
  · exact ⟨F.zero, fun x hx => (F.not_mem_zero x hx).elim, F.hasBijection_refl _⟩
  · intro k hk ih
    obtain ⟨Y, hYX, f, hf⟩ := ih
    have hFresh : ∃ x, m x X ∧ ¬ m x Y := by
      apply Classical.byContradiction
      intro hn
      have he : Y = X := F.subset_antisymm hYX (fun x hx => Classical.byContradiction fun h => hn ⟨x, hx, h⟩)
      exact hX ⟨k, hk, ⟨f, he ▸ hf⟩⟩
    obtain ⟨x, hx, hnot⟩ := hFresh
    have hnoSelf := F.ordinal_not_mem_self (F.omegaClass_ordinal hk)
    refine ⟨F.binaryUnion Y (F.singleton x), ?_, _, F.bijectionGraph_adjoin hf hnoSelf hnot⟩
    intro y hy
    rcases F.mem_binaryUnion.mp hy with hy | hy
    · exact hYX y hy
    · exact (F.mem_singleton.mp hy).symm ▸ hx

/-- **Source:** Jech, Chapter 2, Exercise 2.4 hint, p. 26.
**Definition:** Assign a finite set the class ordinal that counts it.
**Rationale:** Finite counting proves that this ordinal is uniquely determined.
**Formalization:** The assignment defaults to the empty set on inputs that are not finite. -/
noncomputable def finiteOrdinalSize (X : V) : V := by
  classical
  exact if h : F.FiniteSet X then Classical.choose h else F.zero

/-- **Source:** Jech, Chapter 2, Exercise 2.4 hint, p. 26.
**Statement:** The assigned size of a finite set is a conditional omega ordinal counting that set.
**Proof:** Evaluate the branch with a finite counting graph.
**Formalization:** Its size and an associated bijection are internal. -/
theorem finiteOrdinalSize_spec {X : V} (hX : F.FiniteSet X) :
    F.OmegaClass (F.finiteOrdinalSize X) ∧ F.HasBijection (F.finiteOrdinalSize X) X := by
  classical
  unfold finiteOrdinalSize
  rw [dite_eq_left hX]
  exact Classical.choose_spec hX

/-- **Source:** Jech, Chapter 2, Exercise 2.4 hint, p. 26.
**Statement:** The size assignment returns any class ordinal that counts its input.
**Proof:** Both the selected and supplied ordinals count the same set, so uniqueness applies.
**Formalization:** The conclusion identifies the actual ordinal set. -/
theorem finiteOrdinalSize_eq {n X : V} (hn : F.OmegaClass n) (h : F.HasBijection n X) :
    F.finiteOrdinalSize X = n := by
  have hs := F.finiteOrdinalSize_spec ⟨n, hn, h⟩
  exact F.omegaClass_size_unique hs.1 hn hs.2 h

/-- **Source:** Jech, Chapter 2, Exercise 2.4 hint, p. 26.
**Definition:** The set of finite subsets of a given set.
**Rationale:** Power Set bounds the family before Separation is applied.
**Formalization:** The finite predicate uses internal counting graphs. -/
def finiteSubsets (X : V) : V := F.sep (F.power X) F.FiniteSet

/-- **Source:** Jech, Chapter 2, Exercise 2.4 hint, p. 26.
**Definition:** Collect the actual ordinal sizes of the finite subsets of a set.
**Rationale:** An infinite set realizes every size in the conditional omega class.
**Formalization:** Replacement is applied to the internal set of finite subsets. -/
noncomputable def finiteSubsetSizes (X : V) : V :=
  F.image F.finiteOrdinalSize (F.finiteSubsets X)

/-- **Source:** Jech, Chapter 2, Exercise 2.4(ii) implies (iii), p. 26.
**Statement:** The sizes of the finite subsets of an infinite set represent exactly the
conditional omega class.
**Proof:** Every size selected by Replacement belongs to the class, and every class
ordinal counts some subset of the infinite set.
**Formalization:** A chosen size equals the exhibited actual ordinal by uniqueness. -/
theorem finiteSubsetSizes_represents_omegaClass {X : V} (hX : F.InfiniteSet X) :
    F.Represents F.OmegaClass (F.finiteSubsetSizes X) := by
  intro z
  constructor
  · intro hz
    obtain ⟨Y, hY, rfl⟩ := F.mem_image.mp hz
    exact (F.finiteOrdinalSize_spec (F.mem_sep.mp hY).2).1
  · intro hz
    obtain ⟨Y, hYX, hY⟩ := F.infinite_has_counted_subset hX hz
    exact F.mem_image.mpr ⟨Y, F.mem_sep.mpr ⟨F.mem_power.mpr hYX, z, hz, hY⟩,
      (F.finiteOrdinalSize_eq hz hY).symm⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4(i) implies (ii), p. 26.
**Statement:** An inductive set is infinite.
**Proof:** If an ordinal counts the inductive set, the inverse counting map restricts
to an injection from its successor into itself, contradicting finite pigeonhole.
**Formalization:** Members of the successor belong to the inductive set by internal class induction. -/
theorem inductive_infinite {I : V} (hI : F.IsInductive I) : F.InfiniteSet I := by
  rintro ⟨n, hn, hbij⟩
  obtain ⟨g, hg⟩ := F.hasBijection_iff_assignment.mp (F.hasBijection_symm hbij)
  have hsub : F.Subset (F.successor n) I := fun x hx =>
    F.omegaClass_mem_inductive hI (F.omegaClass_of_member (F.successor_omegaClass hn) hx)
  exact F.successor_no_injectiveAssignment hn
    ⟨g, fun x hx => hg.1 x (hsub x hx), fun x y hx hy he => hg.2.1 x y (hsub x hx) (hsub y hy) he⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26.
**Statement:** In the restricted fragment, existence of an inductive set,
existence of an infinite set, and sethood of the conditional omega class are equivalent.
**Proof:** An inductive set cannot have finite size. An infinite set yields a
representative of the class by Replacement on its finite subsets. A representative
of the class is itself inductive.
**Formalization:** The proof uses restricted set constructors and the order of actual ordinals.
**Axiom note:** No Infinity, Regularity or universe tower occurs in the restricted statement
or proof. The Separation and Replacement fields accept semantic predicates and assignments. -/
theorem infinity_equivalences_without_infinity :
    ((∃ I, F.IsInductive I) ↔ ∃ X, F.InfiniteSet X) ∧
    ((∃ I, F.IsInductive I) ↔ F.IsSetClass F.OmegaClass) := by
  have hi : (∃ I, F.IsInductive I) → ∃ X, F.InfiniteSet X := fun ⟨I, hI⟩ => ⟨I, F.inductive_infinite hI⟩
  have hx : (∃ X, F.InfiniteSet X) → F.IsSetClass F.OmegaClass := fun ⟨X, hX⟩ =>
    ⟨F.finiteSubsetSizes X, F.finiteSubsetSizes_represents_omegaClass hX⟩
  have hw : F.IsSetClass F.OmegaClass → ∃ I, F.IsInductive I := fun ⟨W, hW⟩ =>
    ⟨W, F.represents_omegaClass_inductive hW⟩
  exact ⟨⟨hi, fun h => hw (hx h)⟩, ⟨fun h => hx (hi h), hw⟩⟩

end Jech.Foundations.FiniteFragment
