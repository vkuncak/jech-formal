import Jech.Chapter06.Rank
import Jech.Chapter03.CardinalRelations

/-!
# Minimum-rank representatives and Collection

## Turning a class of equivalent objects into a set

A class can be too large to be an element of another class or set.
This creates a problem for the usual equivalence-class construction:
the collection of every object equivalent to a given object may be a
proper class. Rank supplies a canonical bounded substitute, often
called **Scott's trick**.

For any class $C$, retain exactly its objects of the smallest rank:

$$\widehat C=\{x\in C:(\forall z\in C)\,
  \operatorname{rank}(x)\leq\operatorname{rank}(z)\}.\tag{6.4}$$

If $C$ is nonempty, its attained ranks have a least ordinal $\alpha$.
All retained objects lie in the one set $V_{\alpha+1}$, so Separation
makes $\widehat C$ a set. It is nonempty because the minimum rank is
attained. If $C$ is empty, the representative is empty as well.

This construction does not choose a single member of each class. It
keeps **all** members of the least rank. The resulting set is uniquely
determined and may itself contain many objects; this is why the argument
does not require the Axiom of Choice.

For an equivalence relation on a class, apply the construction to each
equivalence class. Two objects receive the same representative set
exactly when they are equivalent. The quotient is then a class of
actual sets, even if some original equivalence classes were proper.
In particular, equinumerosity receives canonical set representatives
without requiring every set to be well-orderable. These Scott cardinals
record size; they are not being identified with initial ordinals in the
absence of Choice.
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, minimum-rank construction (6.4), p. 65.
**Definition:** The minimum class rank is the least ordinal attained
as the rank of a class member, with the least-description default for
an empty class.
**Rationale:** Its successor stage bounds every minimum-rank representative.
**Formalization:** Leastness makes this a determined class-to-set operation. -/
noncomputable def minimumClassRank (C : V → Prop) : V :=
  leastOrdinalWith (fun a => ∃ x, C x ∧ setRank x = a)

/-- **Source:** Jech, Chapter 6, proof of equation (6.4), p. 65.
**Statement:** For a nonempty class, its minimum rank is an attained
ordinal no larger than any member rank.
**Proof:** Apply least ordinal description to its class of attained ranks.
**Formalization:** No class range is assumed to form a set. -/
theorem minimumClassRank_spec {C : V → Prop} (hne : ∃ x, C x) :
    IsOrdinal (minimumClassRank C) ∧
      (∃ x, C x ∧ setRank x = minimumClassRank C) ∧
      ∀ x, C x → minimumClassRank C ⊆ˢ setRank x := by
  obtain ⟨x, hx⟩ := hne
  have h : ∃ a, IsOrdinal a ∧ ∃ y, C y ∧ setRank y = a :=
    ⟨setRank x, setRank_ordinal x, x, hx, rfl⟩
  have hs := leastOrdinalWith_spec h
  exact ⟨hs.1, hs.2.1, fun y hy => hs.2.2 _ (setRank_ordinal y) ⟨y, hy, rfl⟩⟩

/-- **Source:** Jech, Chapter 6, equation (6.4), p. 65.
**Definition:** The Scott representative is the set of class members
of minimum rank, separated inside the successor stage of that rank.
**Rationale:** This bounds a potentially proper class without selecting
an arbitrary representative member.
**Formalization:** The result is one actual set in V for every class predicate. -/
noncomputable def scottRepresentative (C : V → Prop) : V :=
  sep (cumulativeHierarchy (vsucc (minimumClassRank C)))
    (fun x => C x ∧ setRank x = minimumClassRank C)

/-- **Source:** Jech, Chapter 6, minimum-rank representatives, p. 65.
**Statement:** Membership in the Scott set means class membership and
equality with its minimum rank.
**Proof:** One direction reads Separation; the other uses the rank-stage
equivalence to place the object inside the bounding successor stage.
**Formalization:** The bound introduces no extra membership restriction. -/
theorem mem_scottRepresentative_iff_rank {C : V → Prop} {x : V} :
    x ∈ˢ scottRepresentative C ↔ C x ∧ setRank x = minimumClassRank C := by
  constructor
  · intro hx
    exact (mem_sep.mp hx).2
  · rintro ⟨hx, he⟩
    have hm := (minimumClassRank_spec ⟨x, hx⟩).1
    apply mem_sep.mpr
    refine ⟨?_, hx, he⟩
    apply (mem_cumulativeHierarchy_iff_rank hm.succ).mpr
    exact he.symm ▸ self_mem_vsucc (minimumClassRank C)

/-- **Source:** Jech, Chapter 6, equation (6.4), p. 65.
**Statement:** A Scott representative contains exactly those class
members whose ranks are no larger than every class member's rank.
**Proof:** Minimum rank gives the forward bound; compare a proposed
minimum with an attained minimum to obtain the reverse equality.
**Formalization:** This is the exact source comprehension, realized as a set. -/
theorem mem_scottRepresentative {C : V → Prop} {x : V} :
    x ∈ˢ scottRepresentative C ↔ C x ∧ ∀ z, C z → setRank x ⊆ˢ setRank z := by
  constructor
  · intro hx
    obtain ⟨hxC, he⟩ := mem_scottRepresentative_iff_rank.mp hx
    exact ⟨hxC, fun z hz => he.symm ▸ (minimumClassRank_spec ⟨x, hxC⟩).2.2 z hz⟩
  · rintro ⟨hx, hmin⟩
    have hs := minimumClassRank_spec ⟨x, hx⟩
    obtain ⟨z, hz, he⟩ := hs.2.1
    apply mem_scottRepresentative_iff_rank.mpr
    exact ⟨hx, Subset.antisymm (he ▸ hmin z hz) (hs.2.2 x hx)⟩

/-- **Source:** Jech, Chapter 6, nonemptiness after equation (6.4),
p. 65. **Statement:** The Scott set is inhabited exactly when the
original class is inhabited.
**Proof:** An attained minimum supplies a representative; any representative
is itself a class member. **Formalization:** No individual choice function
on a family of classes is asserted. -/
theorem scottRepresentative_nonempty_iff (C : V → Prop) :
    (∃ x, x ∈ˢ scottRepresentative C) ↔ ∃ x, C x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (mem_scottRepresentative.mp hx).1⟩
  · intro hne
    obtain ⟨x, hx, he⟩ := (minimumClassRank_spec hne).2.1
    exact ⟨x, mem_scottRepresentative_iff_rank.mpr ⟨hx, he⟩⟩

/-- **Source:** Jech, Chapter 6, uniformity of Scott representatives,
p. 65. **Statement:** Equal class predicates produce the same Scott set.
**Proof:** Their pointwise equivalence gives equality by class extensionality.
**Formalization:** This supports replacement of equivalence classes by their
canonical set representatives. -/
theorem scottRepresentative_congr {C D : V → Prop} (h : ∀ x, C x ↔ D x) :
    scottRepresentative C = scottRepresentative D := by
  have he : C = D := funext (fun x => propext (h x))
  exact congrArg scottRepresentative he

/-- **Source:** Jech, Chapter 6, equivalence relations on classes,
p. 65. **Definition:** An equivalence relation on a class is reflexive,
symmetric, and transitive on its members.
**Rationale:** No set-sizedness is imposed on the carrier or its classes.
**Formalization:** The relation is a semantic predicate on V. -/
structure IsClassEquivalence (E : V → V → Prop) (C : V → Prop) : Prop where
  refl : ∀ x, C x → E x x
  symm : ∀ x, C x → ∀ y, C y → E x y → E y x
  trans : ∀ x, C x → ∀ y, C y → ∀ z, C z → E x y → E y z → E x z

/-- **Source:** Jech, Chapter 6, class-equivalence representatives after
equation (6.4), p. 65. **Definition:** The representative of x is the
Scott set of its equivalence class inside C.
**Rationale:** It is a set even when the full equivalence class is proper.
**Formalization:** The source orientation is y equivalent to x. -/
noncomputable def scottClass (E : V → V → Prop) (C : V → Prop) (x : V) : V :=
  scottRepresentative (fun y => C y ∧ E y x)

/-- **Source:** Jech, Chapter 6, class quotients via minimum-rank
representatives, p. 65. **Statement:** Two carrier points have equal
Scott-class representatives exactly when they are equivalent.
**Proof:** Equivalent points have the same equivalence class. Conversely,
a member of the common nonempty Scott set links the two points by symmetry
and transitivity. **Formalization:** The equality is between actual V-sets. -/
theorem scottClass_eq_iff {E : V → V → Prop} {C : V → Prop}
    (h : IsClassEquivalence E C) {x y : V} (hx : C x) (hy : C y) :
    scottClass E C x = scottClass E C y ↔ E x y := by
  constructor
  · intro he
    obtain ⟨z, hz⟩ := (scottRepresentative_nonempty_iff
      (fun z => C z ∧ E z x)).mpr ⟨x, hx, h.refl x hx⟩
    change z ∈ˢ scottClass E C x at hz
    have hzx := (mem_scottRepresentative.mp hz).1
    have hzy := (mem_scottRepresentative.mp (he ▸ hz)).1
    exact h.trans x hx z hzx.1 y hy (h.symm z hzx.1 x hx hzx.2) hzy.2
  · intro hxy
    apply scottRepresentative_congr
    intro z
    constructor
    · rintro ⟨hz, hzx⟩
      exact ⟨hz, h.trans z hz x hx y hy hzx hxy⟩
    · rintro ⟨hz, hzy⟩
      exact ⟨hz, h.trans z hz y hy x hx hzy (h.symm x hx y hy hxy)⟩

/-- **Source:** Jech, Chapter 6, class quotient construction, p. 65.
**Definition:** The Scott quotient is the image class of representative
sets of carrier objects.
**Rationale:** Its elements are actual sets, even if it is itself a proper class.
**Formalization:** No set of all equivalence classes is postulated. -/
def ScottQuotient (E : V → V → Prop) (C : V → Prop) (q : V) : Prop :=
  ∃ x, C x ∧ scottClass E C x = q

/-- **Source:** Jech, Chapter 6, cardinal representatives without Choice,
p. 65. **Definition:** A Scott cardinal is the minimum-rank representative
set of all objects equinumerous with the given set.
**Rationale:** Equinumerosity need not have an initial-ordinal representative
without Choice, but it always has this set representative.
**Formalization:** Equinumerosity is witnessed by actual internal bijections. -/
noncomputable def scottCardinal (X : V) : V :=
  scottClass (fun A B : V => EquinumerousSets A B) (fun _ => True) X

/-- **Source:** Jech, Chapter 6, cardinal-number application of Scott's
trick, p. 65. **Statement:** Scott cardinals are equal exactly when the
underlying sets are equinumerous.
**Proof:** Internal bijections make equinumerosity an equivalence relation;
apply the general Scott-class equality theorem.
**Formalization:** No well-orderability or Axiom of Choice hypothesis occurs. -/
theorem scottCardinal_eq_iff (X Y : V) :
    scottCardinal X = scottCardinal Y ↔ EquinumerousSets X Y := by
  have h : IsClassEquivalence (fun A B : V => EquinumerousSets A B) (fun _ => True) :=
    ⟨fun A _ => EquinumerousSets.refl A,
      fun _ _ _ _ hAB => hAB.symm,
      fun _ _ _ _ _ _ hAB hBC => hAB.trans hBC⟩
  exact scottClass_eq_iff h True.intro True.intro

/-!
## Collection

The **Collection Principle** says that witnesses for a set of inputs
can all be found inside one set, even when an input has many possible
witnesses:

$$\forall X\,\exists Y\,\forall u\in X\,
  ((\exists v\,\varphi(u,v))\Rightarrow
    \exists v\in Y\,\varphi(u,v)).\tag{6.5}$$

An input with no witness imposes no condition. For an input with
witnesses, Collection asks that at least one be present in $Y$; it
does not require a function selecting one witness for each input.

<details class="proof" markdown="1">
<summary>Proof from minimum-rank witness sets</summary>

For each $u\in X$, let $C_u=\{v:\varphi(u,v)\}$. Its Scott set
$\widehat C_u$ is uniquely determined and is nonempty exactly when
$C_u$ is nonempty. Replacement collects the sets $\widehat C_u$,
and their union is a suitable $Y$. An inhabited fibre contributes
its nonempty set of all minimum-rank witnesses. No single representative
has to be selected from each fibre.

Conversely, Collection yields Replacement for a single-valued relation.
First obtain a bound $Y$ containing a witness for every defined input.
If $v$ is the unique output at such an input, it equals the bounded
witness and hence lies in $Y$. Separation inside $Y$ then retains
exactly the outputs. For a class assignment $F$, Collection similarly
bounds its values on $X$, and its graph is the bounded separated class
$F\cap(X\times Y)$.

</details>

These are semantic schema instances with an external predicate as
parameter. They do not purport to formalize syntax or prove a
metatheoretic equivalence of first-order axiom systems.
-/

/-- **Source:** Jech, Chapter 6, witness set in the proof of Collection,
p. 65. **Definition:** Collect the Scott sets of witness fibres over X
and take their union.
**Rationale:** Every inhabited fibre contributes witnesses without a choice
of one distinguished witness.
**Formalization:** Replacement acts on a uniquely defined set-valued operation. -/
noncomputable def collectionSet (R : V → V → Prop) (X : V) : V :=
  sUnion (image (fun u => scottRepresentative (R u)) X)

/-- **Source:** Jech, Chapter 6, displayed witness-set description below
equation (6.5), p. 65. **Statement:** A collected object is a minimum-rank
witness for some input in X.
**Proof:** Unpack the union of Scott fibre sets and use their exact
membership characterization.
**Formalization:** This gives the full membership law of the actual bound. -/
theorem mem_collectionSet {R : V → V → Prop} {X v : V} :
    v ∈ˢ collectionSet R X ↔
      ∃ u, u ∈ˢ X ∧ R u v ∧ ∀ w, R u w → setRank v ⊆ˢ setRank w := by
  constructor
  · intro hv
    obtain ⟨A, hA, hvA⟩ := mem_sUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hA
    obtain ⟨huv, hmin⟩ := mem_scottRepresentative.mp hvA
    exact ⟨u, hu, huv, hmin⟩
  · rintro ⟨u, hu, huv, hmin⟩
    exact mem_sUnion.mpr ⟨scottRepresentative (R u), mem_image.mpr ⟨u, hu, rfl⟩,
      mem_scottRepresentative.mpr ⟨huv, hmin⟩⟩

/-- **Source:** Jech, Chapter 6, equation (6.5), p. 65.
**Statement:** Every inhabited witness fibre over X has a witness in
the constructed collection set.
**Proof:** Its Scott set is nonempty and is one of the sets in the union.
**Formalization:** Undefined fibres are allowed, and no simultaneous
element-selection function is constructed. -/
theorem collectionSet_collects (R : V → V → Prop) (X : V) {u : V}
    (hu : u ∈ˢ X) (hne : ∃ v, R u v) :
    ∃ v, v ∈ˢ collectionSet R X ∧ R u v := by
  obtain ⟨v, hv⟩ := (scottRepresentative_nonempty_iff (R u)).mpr hne
  exact ⟨v, mem_sUnion.mpr
    ⟨scottRepresentative (R u), mem_image.mpr ⟨u, hu, rfl⟩, hv⟩,
    (mem_scottRepresentative.mp hv).1⟩

/-- **Source:** Jech, Chapter 6, Collection Principle (6.5), p. 65.
**Definition:** The semantic Collection principle bounds witnesses for
any class relation over any internal input set.
**Rationale:** It includes fibres with multiple or no witnesses.
**Formalization:** This is a proposition about the existing semantic
universe, not a new primitive axiom. -/
def CollectionPrinciple : Prop :=
  ∀ R : V → V → Prop, ∀ X : V, ∃ Y : V,
    ∀ u, u ∈ˢ X → (∃ v, R u v) → ∃ v, v ∈ˢ Y ∧ R u v

/-- **Source:** Jech, Chapter 6, Collection Principle (6.5), p. 65.
**Statement:** Collection holds in the stipulated set universe.
**Proof:** The union of minimum-rank witness sets supplies each requested
bound. **Formalization:** The principle is proved from the existing
foundations; no new axiom or Choice assumption is introduced. -/
theorem collection_principle : CollectionPrinciple (V := V) :=
  fun R X => ⟨collectionSet R X, fun _ hu hne => collectionSet_collects R X hu hne⟩

/-- **Source:** Jech, Chapter 6, Collection implies Replacement,
p. 65. **Statement:** Collection yields the exact image set for a
partial single-valued class relation over an internal domain.
**Proof:** Bound witnesses by Collection; uniqueness forces every actual
output into that bound, and Separation removes all other objects.
**Formalization:** The converse proof uses the stated Collection premise
and bounded Separation, allowing undefined inputs. -/
theorem replacement_from_collection (hC : CollectionPrinciple (V := V))
    (R : V → V → Prop) (hR : Jech.Foundations.SingleValued R) (X : V) :
    ∃ Y : V, ∀ v, v ∈ˢ Y ↔ ∃ u, u ∈ˢ X ∧ R u v := by
  obtain ⟨B, hB⟩ := hC R X
  refine ⟨sep B (fun v => ∃ u, u ∈ˢ X ∧ R u v), ?_⟩
  intro v
  constructor
  · intro hv
    exact (mem_sep.mp hv).2
  · rintro ⟨u, hu, huv⟩
    obtain ⟨w, hw, huw⟩ := hB u hu ⟨v, huv⟩
    have he : v = w := hR u v w huv huw
    exact mem_sep.mpr ⟨he.symm ▸ hw, u, hu, huv⟩

/-- **Source:** Jech, Chapter 6, final displayed graph construction
following Collection, p. 65.
**Statement:** A class assignment on X has a set bound Y for its values,
and its graph is precisely Separation inside X times Y.
**Proof:** Apply Collection to the functional value relation, then compare
the pair-membership conditions of the graph and the bounded separation.
**Formalization:** This realizes the source's class-graph intersection
as an actual internal function graph. -/
theorem graph_from_collection (hC : CollectionPrinciple (V := V))
    (F : V → V) (X : V) :
    ∃ Y : V, (∀ x, x ∈ˢ X → F x ∈ˢ Y) ∧
      graph X F = sep (prod X Y) (fun p => ∃ x, x ∈ˢ X ∧ p = kpair x (F x)) := by
  obtain ⟨Y, hY⟩ := hC (fun x y => y = F x) X
  have hbound : ∀ x, x ∈ˢ X → F x ∈ˢ Y := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hY x hx ⟨F x, rfl⟩
    exact he ▸ hy
  refine ⟨Y, hbound, ?_⟩
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_graph.mp hp
    exact mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hx, hbound x hx⟩, x, hx, rfl⟩
  · intro hp
    exact mem_graph.mpr (mem_sep.mp hp).2

end Jech.Chapter06
