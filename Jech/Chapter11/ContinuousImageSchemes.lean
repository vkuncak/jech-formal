import Jech.Chapter11.SuslinClosed

/-!
# Recovering a continuous image from its finite observations

## The singleton intersections in (11.11)

Let $f:\mathcal N\to X$ be continuous, where $X$ is Hausdorff.
For each finite sequence $s$, record the possible images of branches
extending $s$, namely $f(O(s))$. Their closures give a closed scheme.
Longer prefixes restrict the possible branches, so both schemes are
decreasing under extension.

Fix one branch $a$. Continuity says that sufficiently long initial
information about $a$ forces its image into any specified neighborhood
of $f(a)$. Consequently the only point surviving every prefix image,
and even every closure of a prefix image, is $f(a)$:

$$\bigcap_{n\in\omega}f(O(a\restriction n))
  =\bigcap_{n\in\omega}\overline{f(O(a\restriction n))}
  =\{f(a)\}. \tag{11.11}$$

Taking the union over branches recovers the exact range of $f$ from
either scheme. This is also the cylinder-image representation used
later in formula (11.16). Closing each finite observation does not
add an extra point to any completed branch.

<details class="proof" markdown="1">
<summary>Proof of the singleton intersections</summary>

The value $f(a)$ belongs to every prefix image and hence to every
closure. Suppose another point $x$ belonged to all those closures.
Choose disjoint open neighborhoods of $x$ and $f(a)$. By continuity,
the neighborhood of $f(a)$ has an open inverse image containing $a$,
so some prefix cylinder of $a$ maps entirely into it. But membership
of $x$ in the closure of that cylinder image forces the other open
neighborhood to meet the image. The meeting point would lie in both
disjoint neighborhoods, a contradiction.

The intersection of the unclosed images is contained in the
intersection of their closures and already contains $f(a)$, so it
has the same singleton value. The outer union then gives exactly
the range, using the original function graph as the witness.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the cylinder-image scheme in (11.11) and (11.16), pp.144,150.
**Definition:** At a finite sequence, record the images of all Baire points extending it.
**Rationale:** Describes the possible outputs compatible with a finite observation of the input.
**Formalization:** The scheme and each value are actual internal graphs and Replacement images. -/
noncomputable def baireImageScheme (f : V) : V :=
  graph (finiteSequences omega) (fun s => image (value f) (baireCylinder s))

/-- **Source:** Jech, exact cylinder-image values in (11.11), p.144.
**Statement:** The image scheme evaluates to the image of the specified cylinder.
**Proof:** Evaluate its internal graph.
**Formalization:** Retains finite-sequence domain membership. -/
theorem value_baireImageScheme {f s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (baireImageScheme f) s = image (value f) (baireCylinder s) :=
  value_graph_on _ _ hs

/-- **Source:** Jech, cylinder-image carrier bounds in (11.11), p.144.
**Statement:** A Baire function into the carrier gives a scheme of actual carrier subsets.
**Proof:** Every cylinder element lies in the Baire domain, so its image lies in the target.
**Formalization:** Proves the exact function domain and power-set range bound. -/
theorem baireImageScheme_function {f X : V} (hf : IsFunctionFrom f baireSpace X) :
    IsFunctionFrom (baireImageScheme f) (finiteSequences omega) (power X) := by
  apply graph_isFunctionFrom
  intro s _
  apply mem_power.mpr
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact function_value_mem hf (mem_baireCylinder.mp ha).1

/-- **Source:** Jech, the decreasing cylinder-image scheme in Lemma 11.7, p.144.
**Statement:** The image scheme is normalized whenever its graph is a Baire function into the carrier.
**Proof:** Extending a prefix shrinks the cylinder and hence its image.
**Formalization:** Prefix order and image containment are exact internal set inclusions. -/
theorem baireImageScheme_normalized {f X : V} (hf : IsFunctionFrom f baireSpace X) :
    IsNormalizedSuslinScheme X (baireImageScheme f) := by
  refine ⟨baireImageScheme_function hf, ?_⟩
  intro s hs t ht hst
  rw [value_baireImageScheme hs, value_baireImageScheme ht]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨a, baireCylinder_antitone hst a ha, rfl⟩

/-- **Source:** Jech, the closed cylinder-image scheme in (11.11) and (11.16), pp.144,150.
**Definition:** Close every cylinder image in the specified target space.
**Rationale:** Produces the closed observations needed for the converse direction of Lemma 11.7.
**Formalization:** Closure is the already constructed actual topological operation. -/
noncomputable def baireClosureScheme (T X f : V) : V :=
  graph (finiteSequences omega) (fun s => topologicalClosure T X (image (value f) (baireCylinder s)))

/-- **Source:** Jech, exact closed cylinder-image values in (11.11), p.144.
**Statement:** The closure scheme evaluates to the closure of the specified cylinder image.
**Proof:** Evaluate its defining graph.
**Formalization:** Both the image and its closure retain their actual set representations. -/
theorem value_baireClosureScheme {T X f s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    value (baireClosureScheme T X f) s =
      topologicalClosure T X (image (value f) (baireCylinder s)) := value_graph_on _ _ hs

/-- **Source:** Jech, the closed scheme in Lemma 11.7, p.144.
**Statement:** The closure scheme has closed values at every finite sequence.
**Proof:** Each value is a topological closure in the given topology.
**Formalization:** Proves membership in the actual family of closed subsets. -/
theorem baireClosureScheme_function {T X : V} (hT : IsTopologyOn T X) (f : V) :
    IsFunctionFrom (baireClosureScheme T X f) (finiteSequences omega) (closedSets T X) :=
  graph_isFunctionFrom (fun _ _ => mem_closedSets.mpr (hT.closure_closed _))

/-- **Source:** Jech, the normalized closed scheme in Lemma 11.7, p.144.
**Statement:** The closed cylinder-image scheme decreases under prefix extension.
**Proof:** Cylinder inclusion gives image inclusion, and closure preserves inclusion.
**Formalization:** Its carrier-subset range follows directly from relative closure. -/
theorem baireClosureScheme_normalized {T X : V} (hT : IsTopologyOn T X) (f : V) :
    IsNormalizedSuslinScheme X (baireClosureScheme T X f) := by
  refine ⟨graph_isFunctionFrom (fun _ _ => mem_power.mpr (topologicalClosure_subset _ _ _)), ?_⟩
  intro s hs t ht hst
  rw [value_baireClosureScheme hs, value_baireClosureScheme ht]
  apply topologicalClosure_mono hT
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨a, baireCylinder_antitone hst a ha, rfl⟩

/-- **Source:** Jech, the closed-image singleton intersection in (11.11), p.144.
**Statement:** Along a Baire branch, the intersection of all closed cylinder
images of a continuous map into a Hausdorff space is exactly its value's singleton.
**Proof:** A distinct candidate can be separated from the value; continuity
provides a prefix image in the value's neighborhood, contradicting closure at the candidate.
**Formalization:** Uses actual open neighborhoods and the proved Baire-prefix basis theorem. -/
theorem baireClosureScheme_branch_singleton {T X f a : V}
    (hT : IsTopologyOn T X) (hHaus : IsHausdorffSpace T X)
    (hf : IsContinuousFrom f baireSpace baireTopology X T)
    (ha : a ∈ˢ (baireSpace : V)) :
    suslinBranchIntersection X (baireClosureScheme T X f) a = sing (value f a) := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, h⟩ := mem_suslinBranchIntersection.mp hx
    apply mem_sing.mpr
    apply Classical.byContradiction
    intro hne
    obtain ⟨U, W, hU, hW, hxU, hfaW, hdisj⟩ :=
      hHaus x hxX (value f a) (function_value_mem hf.1 ha) hne
    obtain ⟨n, hn, hcyl⟩ := baire_open_prefix (hf.2 W hW)
      ((preimage_mem_iff hf.1).mpr ⟨ha, hfaW⟩)
    have hxcl := h n hn
    rw [value_baireClosureScheme (bairePrefix_mem ha hn)] at hxcl
    obtain ⟨y, hyU, hyI⟩ := ((mem_topologicalClosure hT).mp hxcl).2 U hU hxU
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hyI
    have hfbW := ((preimage_mem_iff hf.1).mp (hcyl b hb)).2
    exact not_mem_empty _ (hdisj ▸ mem_inter.mpr ⟨hyU, hfbW⟩)
  · intro hx
    have he := mem_sing.mp hx
    rw [he]
    refine mem_suslinBranchIntersection.mpr ⟨function_value_mem hf.1 ha, ?_⟩
    intro n hn
    rw [value_baireClosureScheme (bairePrefix_mem ha hn)]
    have hbound := mem_power.mp (function_value_mem (baireImageScheme_function hf.1)
      (bairePrefix_mem ha hn))
    rw [value_baireImageScheme (bairePrefix_mem ha hn)] at hbound
    apply subset_topologicalClosure hT hbound
    exact mem_image.mpr ⟨a, bairePrefix_self_mem ha, rfl⟩

/-- **Source:** Jech, the unclosed-image singleton intersection in (11.11), p.144.
**Statement:** Along a branch, the intersection of the original cylinder
images is also exactly the image value's singleton.
**Proof:** It contains that value and is contained in the already proved singleton intersection of closures.
**Formalization:** Establishes both equalities displayed in the source. -/
theorem baireImageScheme_branch_singleton {T X f a : V}
    (hT : IsTopologyOn T X) (hHaus : IsHausdorffSpace T X)
    (hf : IsContinuousFrom f baireSpace baireTopology X T)
    (ha : a ∈ˢ (baireSpace : V)) :
    suslinBranchIntersection X (baireImageScheme f) a = sing (value f a) := by
  apply Subset.antisymm
  · intro x hx
    rw [← baireClosureScheme_branch_singleton hT hHaus hf ha]
    obtain ⟨hxX, h⟩ := mem_suslinBranchIntersection.mp hx
    refine mem_suslinBranchIntersection.mpr ⟨hxX, ?_⟩
    intro n hn
    have hprefix := bairePrefix_mem ha hn
    have hbound := mem_power.mp (function_value_mem (baireImageScheme_function hf.1) hprefix)
    rw [value_baireImageScheme hprefix] at hbound
    rw [value_baireClosureScheme hprefix]
    apply subset_topologicalClosure hT hbound
    simpa only [value_baireImageScheme hprefix] using h n hn
  · intro x hx
    rw [mem_sing.mp hx]
    refine mem_suslinBranchIntersection.mpr ⟨function_value_mem hf.1 ha, ?_⟩
    intro n hn
    rw [value_baireImageScheme (bairePrefix_mem ha hn)]
    exact mem_image.mpr ⟨a, bairePrefix_self_mem ha, rfl⟩

private theorem scheme_range_from_singletons {X F f : V}
    (hf : IsFunctionFrom f baireSpace X)
    (hbranch : ∀ a, a ∈ˢ (baireSpace : V) →
      suslinBranchIntersection X F a = sing (value f a)) :
    suslinOperation X F = ran f := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, a, ha, h⟩ := mem_suslinOperation.mp hx
    have hxbranch := mem_suslinBranchIntersection.mpr ⟨hxX, h⟩
    rw [hbranch a ha] at hxbranch
    rw [mem_sing.mp hxbranch]
    exact value_mem_ran hf.1 (hf.2.1.symm ▸ ha)
  · intro hx
    obtain ⟨a, hax⟩ := mem_ran.mp hx
    have ha : a ∈ˢ (baireSpace : V) := hf.2.1 ▸ mem_dom.mpr ⟨x, hax⟩
    have hxbranch : x ∈ˢ suslinBranchIntersection X F a := by
      rw [hbranch a ha]
      exact mem_sing.mpr (value_eq_of_pair hf.1 hax).symm
    exact mem_suslinOperation.mpr ⟨hf.2.2 x hx, a, ha,
      (mem_suslinBranchIntersection.mp hxbranch).2⟩

/-- **Source:** Jech, the cylinder-image Suslin representation in (11.11) and (11.16), pp.144,150.
**Statement:** The Suslin value of a continuous map's image scheme is its exact range.
**Proof:** Every branch intersection is its image value's singleton; their union is the range.
**Formalization:** The range and every branch value are computed from the same internal graph. -/
theorem baireImageScheme_suslin_range {T X f : V}
    (hT : IsTopologyOn T X) (hHaus : IsHausdorffSpace T X)
    (hf : IsContinuousFrom f baireSpace baireTopology X T) :
    suslinOperation X (baireImageScheme f) = ran f :=
  scheme_range_from_singletons hf.1 (fun _ ha => baireImageScheme_branch_singleton hT hHaus hf ha)

/-- **Source:** Jech, the closed-image Suslin representation in (11.11) and (11.16), pp.144,150.
**Statement:** The Suslin value of the closure scheme of a continuous Baire map is its exact range.
**Proof:** Apply the closed-image singleton intersection at every branch and take the union.
**Formalization:** This supplies a normalized closed scheme without choosing a separate representation at each node. -/
theorem baireClosureScheme_suslin_range {T X f : V}
    (hT : IsTopologyOn T X) (hHaus : IsHausdorffSpace T X)
    (hf : IsContinuousFrom f baireSpace baireTopology X T) :
    suslinOperation X (baireClosureScheme T X f) = ran f :=
  scheme_range_from_singletons hf.1 (fun _ ha => baireClosureScheme_branch_singleton hT hHaus hf ha)

end Jech.Chapter11
