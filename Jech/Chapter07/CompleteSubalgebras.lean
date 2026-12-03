import Jech.Chapter07.BooleanCompletionUniqueness

/-!
# Complete subalgebras preserve the ambient bounds

## Completeness depends on the inclusion

A subalgebra $A$ of a complete Boolean algebra $B$ is a
**complete subalgebra** when the sum and product computed in
$B$ of every family $F\subseteq A$ still belong to $A$.
Those ambient bounds then have the same universal properties
inside $A$. Conversely, any bound computed inside $A$ must
equal the ambient bound. Thus the inclusion preserves all sums
and products, and $A$ is itself complete.

The requirement concerns the inclusion, not just the abstract
algebra $A$. An element of $B$ outside $A$ can be an upper
bound smaller than every upper bound available in $A$. Merely
knowing that $A$ has a least upper bound among its own members
does not exclude this possibility. This is why the source warns
against confusing the two notions.

Our definition records closure under the universal properties
of actual ambient bounds. The conclusions below assume ambient
completeness explicitly. This also makes the closure definition
useful before existence of every ambient bound is available.

<details class="proof" markdown="1">
<summary>Proof of agreement of the two kinds of bounds</summary>

An ambient supremum that belongs to $A$ bounds its family and
lies below every upper bound in $A$, since those are also bounds
in $B$. Thus it is a supremum in $A$. If a supremum has already
been specified in $A$, take the ambient supremum supplied by
completeness. Closure puts it in $A$, and uniqueness there
identifies the two. Reverse the inequalities for infima.

</details>

## Complete generation by intersection

Any intersection of complete subalgebras is again a complete
subalgebra. A family contained in the intersection is contained
in each component, so its ambient sum and product belong to
every component. We bound the intersection by $B$; an empty
intersection is therefore $B$ itself.

For $X\subseteq B$, intersect all complete subalgebras containing
$X$. They form an actual subset of the power set of $B$.
The result is the **complete subalgebra completely generated
by $X$**. It contains $X$ and is contained in every complete
subalgebra containing $X$. This is an exact internal set
construction, with the same leastness pattern as ordinary
Boolean generation.

<details class="proof" markdown="1">
<summary>Proof of intersection and complete generation</summary>

The already proved intersection theorem gives the constants
and finite operation laws. To check closure under an ambient
supremum, put the family into each member of the intersection
and apply its closure property. The infimum argument is the
same. For generation, the whole algebra supplies a candidate;
every generator belongs to every candidate, and membership
in the intersection implies membership in any specified one.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {A B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, complete subalgebras, p.83.
**Definition:** A subalgebra is closed under every existing ambient
supremum and infimum of its own internal subfamilies.
**Rationale:** The condition retains how the algebra sits in its ambient algebra.
**Formalization:** Ambient completeness is stated separately in theorems
that infer existence of every bound in the subalgebra. -/
structure IsCompleteBooleanSubalgebra
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (A : V) : Prop where
  subalgebra : IsBooleanSubalgebra A B zero one join meet neg
  sup_closed : ∀ {F a}, F ⊆ˢ A → IsBooleanSupremum hB F a → a ∈ˢ A
  inf_closed : ∀ {F a}, F ⊆ˢ A → IsBooleanInfimum hB F a → a ∈ˢ A

/-- **Source:** Jech, Chapter 7, inherited ambient suprema, p.83.
**Statement:** An ambient supremum that belongs to a subalgebra is a supremum there.
**Proof:** Restrict the competing upper bounds to the smaller carrier.
**Formalization:** Existence and membership of the bound are explicit. -/
theorem IsBooleanSubalgebra.restrict_supremum
    (hA : IsBooleanSubalgebra A B zero one join meet neg) {F a : V}
    (hF : F ⊆ˢ A) (ha : a ∈ˢ A) (hs : IsBooleanSupremum hB F a) :
    IsBooleanSupremum (hA.booleanAlgebra hB) F a :=
  ⟨hF, ha, hs.2.2.1, fun b hb hu => hs.2.2.2 b (hA.subset b hb) hu⟩

/-- **Source:** Jech, Chapter 7, inherited ambient infima, p.83.
**Statement:** An ambient infimum belonging to a subalgebra is its infimum there.
**Proof:** Restrict the competing lower bounds.
**Formalization:** Uses the same actual internal family in both carriers. -/
theorem IsBooleanSubalgebra.restrict_infimum
    (hA : IsBooleanSubalgebra A B zero one join meet neg) {F a : V}
    (hF : F ⊆ˢ A) (ha : a ∈ˢ A) (hs : IsBooleanInfimum hB F a) :
    IsBooleanInfimum (hA.booleanAlgebra hB) F a :=
  ⟨hF, ha, hs.2.2.1, fun b hb hl => hs.2.2.2 b (hA.subset b hb) hl⟩

/-- **Source:** Jech, Chapter 7, agreement of sums in a complete subalgebra, p.83.
**Statement:** In a complete ambient algebra, a complete subalgebra has
exactly the same suprema for its families.
**Proof:** Restrict an ambient bound; conversely construct that bound,
use closure, and identify it with the internal bound by uniqueness.
**Formalization:** Does not infer preservation merely from abstract completeness of A. -/
theorem IsCompleteBooleanSubalgebra.supremum_iff
    (hA : IsCompleteBooleanSubalgebra hB A) (hcomplete : IsCompleteBooleanAlgebra hB)
    {F a : V} (hF : F ⊆ˢ A) :
    IsBooleanSupremum (hA.subalgebra.booleanAlgebra hB) F a ↔
      IsBooleanSupremum hB F a := by
  constructor
  · intro hs
    obtain ⟨b, hb⟩ := (hcomplete F (Subset.trans hF hA.subalgebra.subset)).1
    have he := hs.unique (hA.subalgebra.restrict_supremum hF (hA.sup_closed hF hb) hb)
    exact he.symm ▸ hb
  · intro hs
    exact hA.subalgebra.restrict_supremum hF (hA.sup_closed hF hs) hs

/-- **Source:** Jech, Chapter 7, agreement of products in a complete subalgebra, p.83.
**Statement:** A complete subalgebra of a complete ambient algebra has the same infima.
**Proof:** Apply ambient existence, closure, restriction, and uniqueness of infima.
**Formalization:** Includes the empty family, whose product is the shared unit. -/
theorem IsCompleteBooleanSubalgebra.infimum_iff
    (hA : IsCompleteBooleanSubalgebra hB A) (hcomplete : IsCompleteBooleanAlgebra hB)
    {F a : V} (hF : F ⊆ˢ A) :
    IsBooleanInfimum (hA.subalgebra.booleanAlgebra hB) F a ↔
      IsBooleanInfimum hB F a := by
  constructor
  · intro hs
    obtain ⟨b, hb⟩ := (hcomplete F (Subset.trans hF hA.subalgebra.subset)).2
    have he := hs.unique (hA.subalgebra.restrict_infimum hF (hA.inf_closed hF hb) hb)
    exact he.symm ▸ hb
  · intro hs
    exact hA.subalgebra.restrict_infimum hF (hA.inf_closed hF hs) hs

/-- **Source:** Jech, Chapter 7, a complete subalgebra is complete, p.83.
**Statement:** Closure under ambient bounds in a complete algebra supplies
every internal supremum and infimum.
**Proof:** Construct the two ambient bounds and apply their restriction theorems.
**Formalization:** The conclusion uses the inherited algebra on the actual carrier A. -/
theorem IsCompleteBooleanSubalgebra.complete
    (hA : IsCompleteBooleanSubalgebra hB A) (hcomplete : IsCompleteBooleanAlgebra hB) :
    IsCompleteBooleanAlgebra (hA.subalgebra.booleanAlgebra hB) := by
  intro F hF
  obtain ⟨⟨s, hs⟩, ⟨p, hp⟩⟩ := hcomplete F (Subset.trans hF hA.subalgebra.subset)
  exact ⟨⟨s, (hA.supremum_iff hcomplete hF).mpr hs⟩,
    ⟨p, (hA.infimum_iff hcomplete hF).mpr hp⟩⟩

/-- **Source:** Jech, Chapter 7, ambient algebra as a complete-subalgebra candidate, p.83.
**Statement:** An algebra is closed under its own existing bounds.
**Proof:** The bound's universal property already includes carrier membership.
**Formalization:** Supplies the candidate used for complete generation. -/
theorem completeBooleanSubalgebra_self (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsCompleteBooleanSubalgebra hB B :=
  ⟨hB.subalgebra_self, fun _ hs => hs.2.1, fun _ hi => hi.2.1⟩

/-- **Source:** Jech, Chapter 7, intersections of complete subalgebras, p.83.
**Statement:** The carrier-bounded intersection of any family of complete subalgebras
is a complete subalgebra.
**Proof:** Ambient bounds of a family in the intersection belong to every component.
**Formalization:** The empty family gives B, with no nonempty-family assumption. -/
theorem completeBooleanSubalgebra_intersection {F : V}
    (hF : ∀ A, A ∈ˢ F → IsCompleteBooleanSubalgebra hB A) :
    IsCompleteBooleanSubalgebra hB (familyInter B F) := by
  refine ⟨booleanSubalgebra_intersection hB (fun A hA => (hF A hA).subalgebra), ?_, ?_⟩
  · intro G a hG ha
    refine mem_familyInter.mpr ⟨ha.2.1, ?_⟩
    intro A hA
    exact (hF A hA).sup_closed (fun x hx => (mem_familyInter.mp (hG x hx)).2 A hA) ha
  · intro G a hG ha
    refine mem_familyInter.mpr ⟨ha.2.1, ?_⟩
    intro A hA
    exact (hF A hA).inf_closed (fun x hx => (mem_familyInter.mp (hG x hx)).2 A hA) ha

/-- **Source:** Jech, Chapter 7, complete generation, p.83.
**Definition:** Intersect all complete subalgebras containing the generator set.
**Rationale:** Gives the smallest ambient-bound-preserving algebra containing those generators.
**Formalization:** The candidate family is bounded by the actual power set of B. -/
noncomputable def generatedCompleteBooleanSubalgebra
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (X : V) : V :=
  familyInter B (sep (power B) (fun A => IsCompleteBooleanSubalgebra hB A ∧ X ⊆ˢ A))

/-- **Source:** Jech, Chapter 7, complete generation by intersection, p.83.
**Statement:** Membership is carrier membership and membership in every complete
subalgebra containing the generators.
**Proof:** Unpack Separation and the bounded intersection.
**Formalization:** Quantifies over actual set subcarriers. -/
theorem mem_generatedCompleteBooleanSubalgebra {X x : V} :
    x ∈ˢ generatedCompleteBooleanSubalgebra hB X ↔
      x ∈ˢ B ∧ ∀ A, IsCompleteBooleanSubalgebra hB A → X ⊆ˢ A → x ∈ˢ A := by
  constructor
  · intro hx
    have hh := mem_familyInter.mp hx
    exact ⟨hh.1, fun A hA hXA => hh.2 A
      (mem_sep.mpr ⟨mem_power.mpr hA.subalgebra.subset, hA, hXA⟩)⟩
  · rintro ⟨hx, hh⟩
    exact mem_familyInter.mpr ⟨hx, fun A hA =>
      hh A (mem_sep.mp hA).2.1 (mem_sep.mp hA).2.2⟩

/-- **Source:** Jech, Chapter 7, existence of the completely generated subalgebra, p.83.
**Statement:** The constructed carrier is a complete subalgebra.
**Proof:** Apply the complete-subalgebra intersection theorem to the candidates.
**Formalization:** Proves ambient-bound closure of the actual constructed set. -/
theorem generatedCompleteBooleanSubalgebra_isComplete (X : V) :
    IsCompleteBooleanSubalgebra hB (generatedCompleteBooleanSubalgebra hB X) :=
  completeBooleanSubalgebra_intersection (fun _ hA => (mem_sep.mp hA).2.1)

/-- **Source:** Jech, Chapter 7, complete generation contains its generators, p.83.
**Statement:** Every carrier generator belongs to the completely generated subalgebra.
**Proof:** Every candidate contains that generator.
**Formalization:** Retains the necessary generator-carrier bound. -/
theorem subset_generatedCompleteBooleanSubalgebra {X : V} (hX : X ⊆ˢ B) :
    X ⊆ˢ generatedCompleteBooleanSubalgebra hB X :=
  fun x hx => mem_generatedCompleteBooleanSubalgebra.mpr ⟨hX x hx, fun _ _ hXA => hXA x hx⟩

/-- **Source:** Jech, Chapter 7, least completely generated subalgebra, p.83.
**Statement:** Every complete subalgebra containing X contains its complete generation.
**Proof:** Test intersection membership against the specified candidate.
**Formalization:** This is the exact leastness property, not a chosen abstract closure. -/
theorem generatedCompleteBooleanSubalgebra_minimal {X : V}
    (hA : IsCompleteBooleanSubalgebra hB A) (hXA : X ⊆ˢ A) :
    generatedCompleteBooleanSubalgebra hB X ⊆ˢ A :=
  fun _ hx => (mem_generatedCompleteBooleanSubalgebra.mp hx).2 A hA hXA

/-- **Source:** Jech, Chapter 7, complete generation of an already complete subalgebra, p.83.
**Statement:** Complete generation fixes a complete subalgebra.
**Proof:** Combine containment of generators with leastness.
**Formalization:** Gives equality of the actual internal carriers. -/
theorem IsCompleteBooleanSubalgebra.generated_eq (hA : IsCompleteBooleanSubalgebra hB A) :
    generatedCompleteBooleanSubalgebra hB A = A :=
  Subset.antisymm (generatedCompleteBooleanSubalgebra_minimal hA (Subset.refl _))
    (subset_generatedCompleteBooleanSubalgebra hA.subalgebra.subset)

/-- **Source:** Jech, Chapter 7, complete generation enlarges ordinary generation, p.83.
**Statement:** Every finite Boolean combination of the generators lies in the completely
generated subalgebra.
**Proof:** Its complete generation is a subalgebra containing the generators.
**Formalization:** Uses the exact ordinary-generation universal property. -/
theorem generatedBooleanSubalgebra_subset_complete {X : V} (hX : X ⊆ˢ B) :
    generatedBooleanSubalgebra B zero one join meet neg X ⊆ˢ
      generatedCompleteBooleanSubalgebra hB X :=
  generatedBooleanSubalgebra_minimal (generatedCompleteBooleanSubalgebra_isComplete X).subalgebra
    (subset_generatedCompleteBooleanSubalgebra hX)

/-- **Source:** Jech, Chapter 7, complete embeddings after (7.26), p.83.
**Definition:** A complete embedding is an injective complete Boolean homomorphism.
**Rationale:** It preserves arbitrary existing bounds as well as the finite operations.
**Formalization:** Injectivity belongs to the actual internal graph. -/
def IsCompleteBooleanEmbedding {C c0 c1 : V}
    {cj cm : V → V → V} {cn : V → V}
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop :=
  IsCompleteBooleanHomomorphism hB hC f ∧ IsInjective f

/-- **Source:** Jech, Chapter 7, inclusion of a Boolean subalgebra, pp.79,83.
**Statement:** The actual identity graph on a subalgebra is a Boolean embedding into its ambient algebra.
**Proof:** Its values are unchanged and each inherited operation stays in the subcarrier.
**Formalization:** The source and target carriers remain distinct in the function assertion. -/
theorem IsBooleanSubalgebra.inclusion_embedding
    (hA : IsBooleanSubalgebra A B zero one join meet neg) :
    IsBooleanEmbedding (hA.booleanAlgebra hB) hB (identityOrderMap A) := by
  refine ⟨⟨graph_isFunctionFrom (fun x hx => hA.subset x hx), ?_, ?_, ?_, ?_, ?_⟩,
    (identityOrderMap_bijective A).2.1⟩
  · exact value_identityOrderMap hA.zero_mem
  · exact value_identityOrderMap hA.one_mem
  · intro x y hx hy
    rw [value_identityOrderMap (hA.join_closed hx hy), value_identityOrderMap hx,
      value_identityOrderMap hy]
  · intro x y hx hy
    rw [value_identityOrderMap (hA.meet_closed hx hy), value_identityOrderMap hx,
      value_identityOrderMap hy]
  · intro x hx
    rw [value_identityOrderMap (hA.neg_closed hx), value_identityOrderMap hx]

/-- **Source:** Jech, Chapter 7, the family image under an inclusion, p.83.
**Statement:** The internal inclusion graph fixes the image of each subcarrier family.
**Proof:** Every graph value is its argument on the specified domain.
**Formalization:** Gives an exact equality of internal image sets for (7.26). -/
theorem booleanInclusion_image {F : V} (hF : F ⊆ˢ A) :
    image (value (identityOrderMap A)) F = F := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := mem_image.mp hx
    rw [value_identityOrderMap (hF y hy)] at he
    exact he.symm ▸ hy
  · intro hx
    exact mem_image.mpr ⟨x, hx, (value_identityOrderMap (hF x hx)).symm⟩

/-- **Source:** Jech, Chapter 7, complete-subalgebra inclusions preserve (7.26), p.83.
**Statement:** In a complete ambient algebra, inclusion of a complete subalgebra is a complete embedding.
**Proof:** The two bound-agreement theorems identify the source bounds with ambient bounds,
and the inclusion fixes their values and image families.
**Formalization:** Packages the result as an actual injective graph with all preservation laws. -/
theorem IsCompleteBooleanSubalgebra.inclusion_complete
    (hA : IsCompleteBooleanSubalgebra hB A) (hcomplete : IsCompleteBooleanAlgebra hB) :
    IsCompleteBooleanEmbedding (hA.subalgebra.booleanAlgebra hB) hB (identityOrderMap A) := by
  have hinc := hA.subalgebra.inclusion_embedding (hB := hB)
  refine ⟨⟨hinc.1, ?_, ?_⟩, hinc.2⟩
  · intro F a hs
    rw [booleanInclusion_image hs.1, value_identityOrderMap hs.2.1]
    exact (hA.supremum_iff hcomplete hs.1).mp hs
  · intro F a hi
    rw [booleanInclusion_image hi.1, value_identityOrderMap hi.2.1]
    exact (hA.infimum_iff hcomplete hi.1).mp hi

end Jech.Chapter07
