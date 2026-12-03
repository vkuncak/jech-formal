import Jech.Chapter07.FiniteBooleanExtensions

/-!
# Finite partial Boolean isomorphisms

## Actual graphs between finite subalgebras

A partial Boolean isomorphism must have more structure than a
finite matching. Its domain and range are subalgebras, containing
zero and one and closed under the three Boolean operations. We
record its finite domain and its embedding into the ambient target;
the range is then automatically a finite subalgebra, and the graph
is an isomorphism onto that range.

Unlike the empty matching used for dense orders, the initial Boolean
matching already sends zero to zero and one to one. These two
members form a subalgebra in every nontrivial Boolean algebra.
Inverting a finite partial Boolean isomorphism gives one in the
opposite direction. Consequently the preceding one-element
extension theorem can be used alternately on the graph and on its
inverse.

<details class="proof" markdown="1">
<summary>The invariant and its first extension</summary>

The two-element subalgebra is closed by the zero, unit, and
complement identities. Its prescribed map is injective because
the target constants are distinct. For an arbitrary finite partial
isomorphism, the range is covered by its finite domain and is
therefore finite. The inverse is a Boolean isomorphism between
that range and the original domain; including the latter in its
ambient carrier gives the required reversed partial embedding.

To include a prescribed new source member, apply the finite
extension theorem to the actual domain subalgebra. The theorem
retains the old graph and yields a finite enlarged domain containing
the new member. Its injective homomorphism again has a finite
subalgebra as its range.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {A B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, back-and-forth invariant for Exercise 7.22, p.87.
**Definition:** An internal graph whose finite domain is a subalgebra and which embeds that subalgebra into the target.
**Rationale:** Its actual range is automatically another finite subalgebra.
**Formalization:** Both the domain and embedding are properties of the actual graph, not of an external finite map. -/
structure IsFinitePartialBooleanIso
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop where
  domain_subalgebra : IsBooleanSubalgebra (dom f) B b0 b1 bj bm bn
  finite_domain : FiniteSet (dom f)
  embedding : IsBooleanEmbedding (domain_subalgebra.booleanAlgebra hB) hC f

/-- **Source:** Jech, Chapter 7, finite partial graphs in Exercise 7.22, p.87.
**Statement:** An embedding with a finite subalgebra as its exact domain is a finite partial Boolean isomorphism.
**Proof:** Rewrite the supplied carrier using the function's exact domain equation.
**Formalization:** Proof irrelevance identifies the inherited Boolean structure. -/
theorem finitePartialBooleanIso_of_embedding
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) (hfin : FiniteSet A)
    {f : V} (hf : IsBooleanEmbedding (hA.booleanAlgebra hB) hC f) :
    IsFinitePartialBooleanIso hB hC f := by
  have hd := hf.1.function.2.1
  have hdom : IsBooleanSubalgebra (dom f) B b0 b1 bj bm bn := hd.symm ▸ hA
  refine ⟨hdom, hd.symm ▸ hfin, ?_⟩
  simpa only [hd] using hf

/-- **Source:** Jech, Chapter 7, finiteness of partial ranges in Exercise 7.22, p.87.
**Statement:** The actual range of a finite partial Boolean isomorphism is finite.
**Proof:** The finite domain covers the range by the graph's value assignment.
**Formalization:** Uses internal finite-image closure, without a choice of range representatives. -/
theorem IsFinitePartialBooleanIso.finite_range {f : V}
    (hf : IsFinitePartialBooleanIso hB hC f) : FiniteSet (ran f) := by
  apply finiteSet_of_cover hf.finite_domain (value f)
  intro y hy
  obtain ⟨x, hxy⟩ := mem_ran.mp hy
  exact ⟨x, mem_dom.mpr ⟨y, hxy⟩, value_eq_of_pair hf.embedding.1.function.1 hxy⟩

/-- **Source:** Jech, Chapter 7, reversing a finite stage in Exercise 7.22, p.87.
**Statement:** The inverse graph is a finite partial Boolean isomorphism in the opposite direction.
**Proof:** Invert the isomorphism onto the range and include the old domain in its ambient algebra.
**Formalization:** The inverse has exactly the old range as its actual domain. -/
theorem IsFinitePartialBooleanIso.inverse {f : V}
    (hf : IsFinitePartialBooleanIso hB hC f) :
    IsFinitePartialBooleanIso hC hB (Jech.Chapter01.inverse f) := by
  have hi := hf.embedding.toRange.inverse
  have hif : IsFunctionFrom (Jech.Chapter01.inverse f) (ran f) B :=
    ⟨hi.1.function.1, hi.1.function.2.1,
      Subset.trans hi.1.function.2.2 hf.domain_subalgebra.subset⟩
  have hie : IsBooleanEmbedding
      (hf.embedding.1.range_subalgebra.booleanAlgebra hC) hB
      (Jech.Chapter01.inverse f) :=
    ⟨⟨hif, hi.1.map_zero, hi.1.map_one, hi.1.map_join, hi.1.map_meet, hi.1.map_neg⟩,
      hi.2.2.1⟩
  exact finitePartialBooleanIso_of_embedding (hB := hC)
    hf.embedding.1.range_subalgebra hf.finite_range hie

/-- **Source:** Jech, Chapter 7, coding finite stages in Exercise 7.22, p.87.
**Statement:** Every finite partial Boolean isomorphism is a finite subset of the actual source-target product.
**Proof:** Every pair is uniquely determined by a domain member; the domain is finite and both coordinates have their required types.
**Formalization:** This supplies membership in the internal carrier of finite candidate graphs. -/
theorem IsFinitePartialBooleanIso.finite_graph {f : V}
    (hf : IsFinitePartialBooleanIso hB hC f) : f ∈ˢ finiteSubsets (prod B C) := by
  apply mem_finiteSubsets.mpr
  constructor
  · intro p hp
    obtain ⟨x, y, rfl⟩ := hf.embedding.1.function.1.1 p hp
    exact kpair_mem_prod.mpr ⟨hf.domain_subalgebra.subset x (mem_dom.mpr ⟨y, hp⟩),
      hf.embedding.1.function.2.2 y (mem_ran.mpr ⟨x, hp⟩)⟩
  · apply finiteSet_of_cover hf.finite_domain (fun x => kpair x (value f x))
    intro p hp
    obtain ⟨x, y, rfl⟩ := hf.embedding.1.function.1.1 p hp
    exact ⟨x, mem_dom.mpr ⟨y, hp⟩,
      congrArg (kpair x) (value_eq_of_pair hf.embedding.1.function.1 hp)⟩

/-- **Source:** Jech, Chapter 7, first stage of Exercise 7.22, p.87.
**Statement:** Zero and one form a subalgebra of every nontrivial Boolean algebra.
**Proof:** Check the two possible members using the zero, unit, and complement identities.
**Formalization:** The carrier is the actual unordered pair of the two distinct constants. -/
theorem booleanTrivialSubalgebra
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) :
    IsBooleanSubalgebra (upair b0 b1) B b0 b1 bj bm bn := by
  have hsub : upair b0 b1 ⊆ˢ B := by
    intro x hx
    rcases mem_upair.mp hx with rfl | rfl
    · exact hB.zero_mem
    · exact hB.one_mem
  refine ⟨hsub, mem_upair.mpr (Or.inl rfl), mem_upair.mpr (Or.inr rfl), ?_, ?_, ?_⟩
  · intro x y hx hy
    rcases mem_upair.mp hx with rfl | rfl
    · rw [hB.zero_join (hsub y hy)]
      exact hy
    · rw [hB.one_join (hsub y hy)]
      exact mem_upair.mpr (Or.inr rfl)
  · intro x y hx hy
    rcases mem_upair.mp hx with rfl | rfl
    · rw [hB.zero_meet (hsub y hy)]
      exact mem_upair.mpr (Or.inl rfl)
    · rw [hB.one_meet (hsub y hy)]
      exact hy
  · intro x hx
    rcases mem_upair.mp hx with rfl | rfl
    · rw [hB.neg_zero]
      exact mem_upair.mpr (Or.inr rfl)
    · rw [hB.neg_one]
      exact mem_upair.mpr (Or.inl rfl)

/-- **Source:** Jech, Chapter 7, initial matching for Exercise 7.22, p.87.
**Definition:** The actual two-point graph sending source zero to target zero and source one to target one.
**Rationale:** Boolean partial maps start with both constants already matched.
**Formalization:** The graph is formed on the actual pair carrier. -/
noncomputable def booleanInitialMap (b0 b1 c0 c1 : V) : V := by
  classical
  exact graph (upair b0 b1) (fun x => if x = b0 then c0 else c1)

/-- **Source:** Jech, Chapter 7, the initial finite invariant in Exercise 7.22, p.87.
**Statement:** The specified two-point graph is a finite partial Boolean isomorphism.
**Proof:** Its constant values are distinct; checking the two input possibilities proves all operation equations.
**Formalization:** Establishes the actual graph, exact finite domain, and injectivity. -/
theorem booleanInitialMap_spec
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) :
    IsFinitePartialBooleanIso hB hC (booleanInitialMap b0 b1 c0 c1) := by
  classical
  let F := fun x : V => if x = b0 then c0 else c1
  have hzero : F b0 = c0 := ite_eq_left rfl
  have hone : F b1 = c1 := ite_eq_right (Ne.symm hB.zero_ne_one)
  have hmap : ∀ x, x ∈ˢ upair b0 b1 → F x ∈ˢ C := by
    intro x hx
    rcases mem_upair.mp hx with rfl | rfl
    · exact hzero.symm ▸ hC.zero_mem
    · exact hone.symm ▸ hC.one_mem
  have hfun : IsFunctionFrom (booleanInitialMap b0 b1 c0 c1) (upair b0 b1) C :=
    graph_isFunctionFrom hmap
  have hv : ∀ x, x ∈ˢ upair b0 b1 → value (booleanInitialMap b0 b1 c0 c1) x = F x :=
    fun x hx => value_graph_on _ _ hx
  have hhom : IsBooleanHomomorphism ((booleanTrivialSubalgebra hB).booleanAlgebra hB) hC
      (booleanInitialMap b0 b1 c0 c1) := by
    refine ⟨hfun, (hv _ (mem_upair.mpr (Or.inl rfl))).trans hzero,
      (hv _ (mem_upair.mpr (Or.inr rfl))).trans hone, ?_, ?_, ?_⟩
    · intro x y hx hy
      rw [hv _ ((booleanTrivialSubalgebra hB).join_closed hx hy), hv _ hx, hv _ hy]
      rcases mem_upair.mp hx with rfl | rfl <;> rcases mem_upair.mp hy with rfl | rfl
      all_goals simp only [hB.zero_join hB.zero_mem, hB.zero_join hB.one_mem,
        hB.join_zero hB.one_mem, hB.join_one hB.one_mem, hzero, hone,
        hC.zero_join hC.zero_mem, hC.zero_join hC.one_mem,
        hC.join_zero hC.one_mem, hC.join_one hC.one_mem]
    · intro x y hx hy
      rw [hv _ ((booleanTrivialSubalgebra hB).meet_closed hx hy), hv _ hx, hv _ hy]
      rcases mem_upair.mp hx with rfl | rfl <;> rcases mem_upair.mp hy with rfl | rfl
      all_goals simp only [hB.zero_meet hB.zero_mem, hB.zero_meet hB.one_mem,
        hB.meet_zero hB.one_mem, hB.meet_one hB.one_mem, hzero, hone,
        hC.zero_meet hC.zero_mem, hC.zero_meet hC.one_mem,
        hC.meet_zero hC.one_mem, hC.meet_one hC.one_mem]
    · intro x hx
      rw [hv _ ((booleanTrivialSubalgebra hB).neg_closed hx), hv _ hx]
      rcases mem_upair.mp hx with rfl | rfl
      all_goals simp only [hB.neg_zero, hB.neg_one, hzero, hone, hC.neg_zero, hC.neg_one]
  have hinj : IsInjective (booleanInitialMap b0 b1 c0 c1) := by
    apply graph_isInjective
    intro x y hx hy he
    rcases mem_upair.mp hx with rfl | rfl <;> rcases mem_upair.mp hy with rfl | rfl
    · rfl
    · exact (hC.zero_ne_one (hzero.symm.trans (he.trans hone))).elim
    · exact (hC.zero_ne_one (hzero.symm.trans (he.symm.trans hone))).elim
    · rfl
  have hfin : FiniteSet (upair b0 b1) := by
    apply finiteSet_subset (finiteSet_binUnion (finiteSet_singleton b0) (finiteSet_singleton b1))
    intro x hx
    rcases mem_upair.mp hx with rfl | rfl
    · exact mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl))
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  exact finitePartialBooleanIso_of_embedding (hB := hB) (booleanTrivialSubalgebra hB)
    hfin ⟨hhom, hinj⟩

/-- **Source:** Jech, Chapter 7, one-point extension of finite stages in Exercise 7.22, p.87.
**Statement:** A finite partial isomorphism into an enumerated atomless algebra can be extended to include any prescribed source member.
**Proof:** Apply the finite embedding extension to its actual domain subalgebra.
**Formalization:** Both graph inclusion and membership in the enlarged actual domain are asserted. -/
theorem IsFinitePartialBooleanIso.extend {f e u : V}
    (hf : IsFinitePartialBooleanIso hB hC f)
    (hatomless : IsAtomlessBooleanAlgebra hC) (he : IsFunctionOnto e omega C)
    (hu : u ∈ˢ B) :
    ∃ g, IsFinitePartialBooleanIso hB hC g ∧ f ⊆ˢ g ∧ u ∈ˢ dom g := by
  obtain ⟨g, hg, hfg, hfin⟩ := finiteBooleanEmbedding_extend (hB := hB)
    hf.domain_subalgebra hf.finite_domain hf.embedding hatomless he hu
  refine ⟨g, finitePartialBooleanIso_of_embedding (hB := hB)
    (booleanAdjoin_isSubalgebra (hB := hB) hf.domain_subalgebra hu) hfin hg, hfg, ?_⟩
  rw [hg.1.function.2.1]
  exact mem_booleanAdjoin_self (hB := hB) hf.domain_subalgebra hu

end Jech.Chapter07
