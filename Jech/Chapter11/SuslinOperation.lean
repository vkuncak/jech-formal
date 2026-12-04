import Jech.Chapter11.AnalyticPreimages
import Jech.Chapter04.SequentialTrees

/-!
# The Suslin operation

## Following one branch through a scheme

A **scheme** assigns a subset $A_s$ of a fixed space $X$ to every
finite natural sequence $s$. For a Baire point $a$, its finite prefixes
give the chain $A_{a\restriction 0},A_{a\restriction 1},\ldots$.
The Suslin operation keeps a point when at least one branch keeps it
at every finite stage:

$$\mathcal A(A_s)=\bigcup_{a\in\mathcal N}
  \bigcap_{n\in\omega} A_{a\restriction n}. \tag{11.9}$$

Every intersection here is relative to $X$. The empty prefix is one
of the tests, so the root value can restrict the entire result. The
scheme is an actual function graph on the previously constructed
set of finite sequences. The branch family, each intersection, and
the outer union are actual sets as well.

This operation combines an existential infinite description with
countably many checks. A point need not survive along every branch;
one successful branch suffices. This is the same witness pattern
that appeared in analytic projections.

## Making later tests strengthen earlier ones

It is convenient to arrange that extending a finite sequence can
only shrink its assigned set:

$$s\subseteq t\quad\Longrightarrow\quad A_t\subseteq A_s. \tag{11.10}$$

Any scheme can be put in this form. Replace its value at $s$ by the
intersection of the original values at all prefixes of $s$, including
the empty prefix and $s$ itself. There are only $\operatorname{length}(s)+1$
such prefixes. These are finite intersections, so closed schemes
remain closed and Borel schemes remain Borel. Along each complete
branch the new intersection is exactly the old one; consequently the
Suslin value does not change.

<details class="proof" markdown="1">
<summary>Proof of normalization</summary>

Every finite prefix of $s$ is its restriction to the prefix's own
domain, a natural ordinal no greater than the domain of $s$. This
identifies the prefix family with the image of the finite ordinal
$\operatorname{length}(s)+1$. If $s\subseteq t$, every prefix of
$s$ is a prefix of $t$, so the normalized intersection at $t$ includes
all the tests at $s$.

For a fixed infinite branch, each normalized test is an intersection
of original tests already lying on that branch. A point passing every
original test therefore passes all normalized tests. Conversely, the
test at a prefix includes that prefix itself, so passing every
normalized test implies passing every original test. Taking the union
over branches proves equality of the two Suslin values.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the branch intersection in (11.9), p.143.
**Definition:** Intersect the scheme values along all natural prefixes
of one specified Baire branch, relative to the ambient carrier.
**Rationale:** Separates the countable tests along a branch from the later existential choice of a branch.
**Formalization:** Replacement forms the actual family of prefix values. -/
noncomputable def suslinBranchIntersection (X F a : V) : V :=
  familyInter X (image (fun n => value F (bairePrefix a n)) omega)

/-- **Source:** Jech, exact branch membership in (11.9), p.143.
**Statement:** A point lies in a branch intersection precisely when it
lies in the carrier and passes every natural-prefix test.
**Proof:** Expand the relative intersection and its image-indexed family.
**Formalization:** Includes the test at natural zero. -/
theorem mem_suslinBranchIntersection {X F a x : V} :
    x ∈ˢ suslinBranchIntersection X F a ↔ x ∈ˢ X ∧
      ∀ n, n ∈ˢ (omega : V) → x ∈ˢ value F (bairePrefix a n) := by
  constructor
  · intro hx
    obtain ⟨hxX, h⟩ := mem_familyInter.mp hx
    exact ⟨hxX, fun n hn => h _ (mem_image.mpr ⟨n, hn, rfl⟩)⟩
  · rintro ⟨hxX, h⟩
    refine mem_familyInter.mpr ⟨hxX, ?_⟩
    intro A hA
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact h n hn

/-- **Source:** Jech, the Suslin operation (11.9), p.143.
**Definition:** Take the union of all branch intersections of the given scheme.
**Rationale:** Membership means that at least one Baire branch passes every finite test.
**Formalization:** The outer union is indexed by the actual internal Baire-space set. -/
noncomputable def suslinOperation (X F : V) : V :=
  sUnion (image (suslinBranchIntersection X F) baireSpace)

/-- **Source:** Jech, membership form of (11.9), p.143.
**Statement:** Suslin membership is carrier membership together with a
Baire branch satisfying every prefix test.
**Proof:** Unpack the outer union and the preceding branch-membership law.
**Formalization:** All point, branch, and natural-index quantifiers are bounded by actual sets. -/
theorem mem_suslinOperation {X F x : V} : x ∈ˢ suslinOperation X F ↔
    x ∈ˢ X ∧ ∃ a, a ∈ˢ (baireSpace : V) ∧
      ∀ n, n ∈ˢ (omega : V) → x ∈ˢ value F (bairePrefix a n) := by
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    obtain ⟨hxX, h⟩ := mem_suslinBranchIntersection.mp hxB
    exact ⟨hxX, a, ha, h⟩
  · rintro ⟨hxX, a, ha, h⟩
    exact mem_sUnion.mpr ⟨suslinBranchIntersection X F a,
      mem_image.mpr ⟨a, ha, rfl⟩, mem_suslinBranchIntersection.mpr ⟨hxX, h⟩⟩

/-- **Source:** Jech, the ambient space of the Suslin operation, p.143.
**Statement:** Every Suslin value is a subset of its ambient carrier.
**Proof:** Each branch uses a relative intersection in that carrier.
**Formalization:** This bound holds even before a scheme's range is classified. -/
theorem suslinOperation_subset (X F : V) : suslinOperation X F ⊆ˢ X :=
  fun _ hx => (mem_suslinOperation.mp hx).1

/-- **Source:** Jech, comparison of Suslin schemes, p.143.
**Statement:** Pointwise inclusion of scheme values gives inclusion of their Suslin values.
**Proof:** Retain the same branch and enlarge every test along it.
**Formalization:** Only finite-natural-sequence arguments need the inclusion hypothesis. -/
theorem suslinOperation_mono {X F G : V}
    (hFG : ∀ s, s ∈ˢ finiteSequences (omega : V) → value F s ⊆ˢ value G s) :
    suslinOperation X F ⊆ˢ suslinOperation X G := by
  intro x hx
  obtain ⟨hxX, a, ha, h⟩ := mem_suslinOperation.mp hx
  exact mem_suslinOperation.mpr ⟨hxX, a, ha,
    fun n hn => hFG _ (bairePrefix_mem ha hn) x (h n hn)⟩

/-- **Source:** Jech, the finite prefix intersections preceding (11.10), p.143.
**Definition:** The family of all finite natural sequences contained in the specified graph.
**Rationale:** These are exactly the prefix tests accumulated by normalization.
**Formalization:** Separation bounds this family by the existing finite-sequence carrier. -/
noncomputable def finiteSequencePrefixes (s : V) : V :=
  sep (finiteSequences omega) (fun t => t ⊆ˢ s)

/-- **Source:** Jech, prefixes used in (11.10), p.143.
**Statement:** Prefix-family membership is exactly finite-sequence membership and graph inclusion.
**Proof:** Apply Separation membership.
**Formalization:** The condition is inclusion of actual function graphs. -/
theorem mem_finiteSequencePrefixes {s t : V} : t ∈ˢ finiteSequencePrefixes s ↔
    t ∈ˢ finiteSequences (omega : V) ∧ t ⊆ˢ s := mem_sep

/-- **Source:** Jech, the finite intersections preceding (11.10), p.143.
**Statement:** The prefixes of a finite sequence are exactly its restrictions
to natural lengths at most its own length.
**Proof:** A finite subgraph is recovered by restricting to its domain;
conversely every indicated restriction is a finite subgraph.
**Formalization:** The indexing set is the actual successor of the sequence's finite domain. -/
theorem finiteSequencePrefixes_eq_image {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    finiteSequencePrefixes s = image (fun n => restrict s n) (vsucc (dom s)) := by
  obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hs
  apply ext
  intro t
  constructor
  · intro ht
    obtain ⟨htS, hts⟩ := mem_finiteSequencePrefixes.mp ht
    obtain ⟨n, hn, htn⟩ := mem_finiteSequences.mp htS
    have hnm : n ⊆ˢ m := by
      simpa only [htn.2.1, hsm.2.1] using dom_mono hts
    have hnM : n ∈ˢ vsucc (dom s) := by
      rw [hsm.2.1]
      rcases ((ordinal_natural hn).subset_iff (ordinal_natural hm)).mp hnm with he | hlt
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl hlt)
    exact mem_image.mpr ⟨n, hnM, by
      simpa only [htn.2.1] using (finiteSequence_eq_restrict htS hs hts).symm⟩
  · intro ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    have hnω : n ∈ˢ (omega : V) := ordinal_omega.transitive _ _
      (hsm.2.1.symm ▸ vsucc_mem_omega hm) hn
    exact mem_finiteSequencePrefixes.mpr ⟨finiteSequence_restrict hs hnω, restrict_subset s n⟩

/-- **Source:** Jech, finite normalization of a scheme, p.143.
**Statement:** The family of prefixes of a finite sequence is finite.
**Proof:** It is the image of the finite natural successor of its domain.
**Formalization:** Connects the source's finite intersection to the canonical finite-set predicate. -/
theorem finiteSequencePrefixes_finite {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) : FiniteSet (finiteSequencePrefixes s) := by
  obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hs
  rw [finiteSequencePrefixes_eq_image hs, hsm.2.1]
  exact finiteSet_image (natural_finiteSet (vsucc_mem_omega hm)) _

/-- **Source:** Jech, normalized schemes satisfying (11.10), p.143.
**Definition:** A normalized scheme is an actual finite-sequence-indexed
family of carrier subsets, decreasing when its index is extended.
**Rationale:** Later branch arguments may then use each later test as a strengthening of all earlier tests.
**Formalization:** Graph inclusion is the source's prefix order. -/
def IsNormalizedSuslinScheme (X F : V) : Prop :=
  IsFunctionFrom F (finiteSequences omega) (power X) ∧
    ∀ s, s ∈ˢ finiteSequences omega → ∀ t, t ∈ˢ finiteSequences omega →
      s ⊆ˢ t → value F t ⊆ˢ value F s

/-- **Source:** Jech, normalization preceding (11.10), p.143.
**Definition:** Assign to a node the intersection of all original values at its prefixes.
**Rationale:** Accumulates every earlier test without changing successful infinite branches.
**Formalization:** The normalized scheme is an actual graph of finite relative intersections. -/
noncomputable def suslinNormalize (X F : V) : V :=
  graph (finiteSequences omega) (fun s => familyInter X (image (value F) (finiteSequencePrefixes s)))

/-- **Source:** Jech, exact normalized values in (11.10), p.143.
**Statement:** The normalized value at a finite sequence is the relative intersection of its prefix values.
**Proof:** Evaluate its defining internal graph.
**Formalization:** Retains the required domain membership witness. -/
theorem value_suslinNormalize {X F s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (suslinNormalize X F) s = familyInter X (image (value F) (finiteSequencePrefixes s)) :=
  value_graph_on _ _ hs

/-- **Source:** Jech, normalized membership in (11.10), p.143.
**Statement:** A normalized test retains a point precisely when every prefix test retains it.
**Proof:** Expand the relative intersection and the actual prefix image.
**Formalization:** Includes the node itself and the empty prefix. -/
theorem mem_suslinNormalize_value {X F s x : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    x ∈ˢ value (suslinNormalize X F) s ↔ x ∈ˢ X ∧
      ∀ t, t ∈ˢ finiteSequences (omega : V) → t ⊆ˢ s → x ∈ˢ value F t := by
  rw [value_suslinNormalize hs]
  constructor
  · intro hx
    obtain ⟨hxX, h⟩ := mem_familyInter.mp hx
    exact ⟨hxX, fun t ht hts => h _
      (mem_image.mpr ⟨t, mem_finiteSequencePrefixes.mpr ⟨ht, hts⟩, rfl⟩)⟩
  · rintro ⟨hxX, h⟩
    refine mem_familyInter.mpr ⟨hxX, ?_⟩
    intro A hA
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hA
    exact h t (mem_finiteSequencePrefixes.mp ht).1 (mem_finiteSequencePrefixes.mp ht).2

/-- **Source:** Jech, the decreasing-prefix condition (11.10), p.143.
**Statement:** The constructed normalization is a normalized scheme for every original graph.
**Proof:** Every value is a carrier subset, and extension only adds prefix tests.
**Formalization:** The exact internal function domain and all monotonicity hypotheses are proved. -/
theorem suslinNormalize_isNormalized (X F : V) : IsNormalizedSuslinScheme X (suslinNormalize X F) := by
  refine ⟨graph_isFunctionFrom (fun _ _ => mem_power.mpr (familyInter_subset _ _)), ?_⟩
  intro s hs t ht hst x hx
  obtain ⟨hxX, h⟩ := (mem_suslinNormalize_value ht).mp hx
  exact (mem_suslinNormalize_value hs).mpr ⟨hxX, fun r hr hrs => h r hr (Subset.trans hrs hst)⟩

/-- **Source:** Jech, branch equality in the normalization preceding (11.10), p.143.
**Statement:** Normalization leaves each complete branch intersection unchanged.
**Proof:** Every finite prefix of a branch prefix is another prefix of the
same branch; conversely each normalized test contains its own original test.
**Formalization:** Uses the exact finite-prefix graph reconstruction, without choosing any new branch. -/
theorem suslinBranchIntersection_normalize {X F a : V} (ha : a ∈ˢ (baireSpace : V)) :
    suslinBranchIntersection X (suslinNormalize X F) a = suslinBranchIntersection X F a := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, h⟩ := mem_suslinBranchIntersection.mp hx
    exact mem_suslinBranchIntersection.mpr ⟨hxX, fun n hn =>
      ((mem_suslinNormalize_value (bairePrefix_mem ha hn)).mp (h n hn)).2 _
        (bairePrefix_mem ha hn) (Subset.refl _)⟩
  · intro hx
    obtain ⟨hxX, h⟩ := mem_suslinBranchIntersection.mp hx
    refine mem_suslinBranchIntersection.mpr ⟨hxX, ?_⟩
    intro n hn
    refine (mem_suslinNormalize_value (bairePrefix_mem ha hn)).mpr ⟨hxX, ?_⟩
    intro t ht htp
    obtain ⟨m, hm, htm⟩ := mem_finiteSequences.mp ht
    have he := bairePrefix_eq_of_subset htm ha hm (Subset.trans htp (restrict_subset a n))
    exact he ▸ h m hm

/-- **Source:** Jech, equality of the two Suslin values preceding (11.10), p.143.
**Statement:** Normalizing a scheme does not change its Suslin value.
**Proof:** The branch intersections agree for every Baire branch, so their image families and unions agree.
**Formalization:** Equality is of the actual sets defined by (11.9). -/
theorem suslinOperation_normalize (X F : V) :
    suslinOperation X (suslinNormalize X F) = suslinOperation X F := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    rw [suslinBranchIntersection_normalize ha] at hxB
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨a, ha, rfl⟩, hxB⟩
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
    rw [← suslinBranchIntersection_normalize ha] at hxB
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨a, ha, rfl⟩, hxB⟩

/-- **Source:** Jech, closed schemes and normalization in Lemma 11.7, pp.143–144.
**Statement:** Normalization preserves closed scheme values.
**Proof:** Each normalized value is an intersection of closed subsets of the carrier.
**Formalization:** Supplies the exact closed-family range of the normalized graph. -/
theorem suslinNormalize_closed {T X F : V} (hT : IsTopologyOn T X)
    (hF : IsFunctionFrom F (finiteSequences omega) (closedSets T X)) :
    IsFunctionFrom (suslinNormalize X F) (finiteSequences omega) (closedSets T X) := by
  apply graph_isFunctionFrom
  intro s _
  apply mem_closedSets.mpr
  apply hT.closed_familyInter
  intro A hA
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hA
  exact mem_closedSets.mp (function_value_mem hF (mem_finiteSequencePrefixes.mp ht).1)

/-- **Source:** Jech, Borel schemes and the normalization used in Exercise 11.2, pp.143,152.
**Statement:** Normalization preserves Borel scheme values.
**Proof:** Its prefix family is finite; the Borel algebra is closed under
the resulting finite intersection of Borel values.
**Formalization:** Finiteness is proved for the actual internal prefix family. -/
theorem suslinNormalize_borel {T X F : V}
    (hF : IsFunctionFrom F (finiteSequences omega) (borelSets T X)) :
    IsFunctionFrom (suslinNormalize X F) (finiteSequences omega) (borelSets T X) := by
  apply graph_isFunctionFrom
  intro s hs
  apply (borel_isSigmaAlgebra T X).toIsSetAlgebra.finite_inter_mem
    (finiteSet_image (finiteSequencePrefixes_finite hs) (value F))
  intro A hA
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hA
  exact function_value_mem hF (mem_finiteSequencePrefixes.mp ht).1

end Jech.Chapter11
