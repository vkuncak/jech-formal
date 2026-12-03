import Jech.Chapter11.BorelSections

/-!
# A universal open set in Baire space

## Coding an open set by a sequence of basic neighborhoods

A Baire point is itself a sequence of natural numbers. We can use
that sequence as a list of instructions naming basic open sets.
Fix a sequence $G_0,G_1,\ldots$ of open sets that includes every
finite-prefix cylinder, and arrange that $G_0=\varnothing$. Define

$$U=\{(x,y):\text{for some }n\in\omega,\ x\in G_{y(n)}\}.$$

For a fixed parameter $y$, its section is the union of the open sets
listed by $y$. Conversely, every open subset of Baire space is a
union of cylinders and hence can be described in this way. The empty
entry is useful: a code can skip an unwanted basic set by writing zero,
and the constant-zero parameter describes the empty open set.

The product set $U$ is open. If $x\in G_{y(n)}$ witnesses membership,
keep $x$ inside that open set and keep the single coordinate $y(n)$
unchanged. Those two conditions give an open rectangle contained in
$U$. Only finitely much information about the parameter is needed to
verify a particular membership witness.

<details class="proof" markdown="1">
<summary>Proof of the basis enumeration and universal property</summary>

The finite sequences of naturals have an actual bijection with
$\omega$. Use it to enumerate their cylinders and shift these entries
one place to reserve index zero for the empty set. For an open set
$A$, define its code at position $n$ to be $n$ if $G_n\subseteq A$
and zero otherwise. Every listed set is then contained in $A$.
Every point of $A$ belongs to a basic cylinder contained in $A$,
and that cylinder occurs in the enumeration, so the code's section
contains the point. This code is a specified graph; no countable
choice of neighborhoods is made.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, basis enumeration preceding equation (11.5), p.141.
**Statement:** There is an actual natural sequence of Baire-open sets with
empty zeroth term which includes every prefix cylinder.
**Proof:** Enumerate finite natural sequences by the proved internal bijection,
take their cylinders, and shift the enumeration to reserve zero.
**Formalization:** Both the sequence graph and each index witness are internal.
**Axiom note:** One fixed bijection suffices; no CountableChoice premise is used. -/
theorem baire_open_basis_sequence : ∃ G : V,
    IsFunctionFrom G omega baireTopology ∧ value G empty = empty ∧
      ∀ s, s ∈ˢ finiteSequences (omega : V) →
        ∃ n, n ∈ˢ (omega : V) ∧ value G n = baireCylinder s := by
  classical
  obtain ⟨H, hH⟩ := (finiteSequences_omega_countable (V := V)).symm
  let G := graph omega (fun n => if n = empty then empty else baireCylinder (value H (sUnion n)))
  have hG : IsFunctionFrom G omega baireTopology := by
    apply graph_isFunctionFrom
    intro n hn
    by_cases hz : n = empty
    · rw [ite_eq_left hz]
      exact baire_isTopology.empty_mem
    · rw [ite_eq_right hz]
      obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hz
      rw [(ordinal_omega.mem hm).union_succ]
      exact baireCylinder_open (function_value_mem hH.1 hm)
  refine ⟨G, hG, ?_, ?_⟩
  · rw [show G = graph omega (fun n => if n = empty then empty else
      baireCylinder (value H (sUnion n))) from rfl,
      value_graph_on _ _ empty_mem_omega, ite_eq_left rfl]
  · intro s hs
    obtain ⟨n, hn, he⟩ := surjection_value_surjective ⟨hH.1, hH.2.2⟩ hs
    refine ⟨vsucc n, vsucc_mem_omega hn, ?_⟩
    rw [show G = graph omega (fun n => if n = empty then empty else
      baireCylinder (value H (sUnion n))) from rfl,
      value_graph_on _ _ (vsucc_mem_omega hn), ite_eq_right (vsucc_ne_empty n),
      (ordinal_omega.mem hn).union_succ, he]

/-- **Source:** Jech, coordinate neighborhoods in the proof of (11.5), p.141.
**Statement:** Fixing one natural coordinate of a Baire point is an open condition.
**Proof:** Use the proved equality of the Baire topology with its finite-observation topology.
**Formalization:** The prescribed index and value are both actual naturals. -/
theorem baire_coordinate_open {n k : V} (hn : n ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) :
    observationCell baireSpace value n k ∈ˢ (baireTopology : V) := by
  rw [baireTopology_eq_observation]
  exact observationCell_open hn hk

/-- **Source:** Jech, equation (11.5), p.141.
**Definition:** A product point is accepted if its first coordinate lies in
one of the open sets indexed by its second coordinate's entries.
**Rationale:** One product set will encode every open Baire subset.
**Formalization:** Separation on the actual Baire square. -/
noncomputable def universalOpenSet (G : V) : V :=
  sep (prod baireSpace baireSpace) (fun p =>
    ∃ n, n ∈ˢ (omega : V) ∧ pairFirst p ∈ˢ value G (value (pairSecond p) n))

/-- **Source:** Jech, exact membership formula (11.5), p.141.
**Statement:** A pair belongs to the proposed universal open set exactly when
both coordinates are Baire points and one listed neighborhood contains the first.
**Proof:** Unfold Separation and decode the ordered pair.
**Formalization:** All three membership bounds are retained. -/
theorem kpair_mem_universalOpenSet {G x y : V} :
    kpair x y ∈ˢ universalOpenSet G ↔
      x ∈ˢ (baireSpace : V) ∧ y ∈ˢ (baireSpace : V) ∧
        ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ value G (value y n) := by
  rw [universalOpenSet, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]
  exact and_assoc

/-- **Source:** Jech, openness of equation (11.5), p.141.
**Statement:** An open-valued enumeration gives an open proposed universal set.
**Proof:** Keep its witnessing neighborhood and the one parameter coordinate fixed.
**Formalization:** Constructs an actual local rectangle in the product topology. -/
theorem universalOpenSet_open {G : V} (hG : IsFunctionFrom G omega baireTopology) :
    universalOpenSet G ∈ˢ productTopology (baireTopology : V) baireSpace baireTopology baireSpace := by
  refine mem_productTopology.mpr ⟨sep_subset, ?_⟩
  intro p hp
  obtain ⟨hpN, n, hn, hpn⟩ := mem_sep.mp hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hpN
  rw [pairFirst_kpair, pairSecond_kpair] at hpn
  have hyn := function_value_mem (mem_baireSpace.mp hy) hn
  let B := observationCell baireSpace value n (value y n)
  refine ⟨value G (value y n), B, function_value_mem hG hyn,
    baire_coordinate_open hn hyn, kpair_mem_prod.mpr ⟨hpn, mem_observationCell.mpr ⟨hy, rfl⟩⟩, ?_⟩
  intro q hq
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_prod.mp hq
  obtain ⟨hwN, hwn⟩ := mem_observationCell.mp hw
  apply kpair_mem_universalOpenSet.mpr
  exact ⟨baire_isTopology.open_subset (function_value_mem hG hyn) z hz, hwN,
    n, hn, hwn.symm ▸ hz⟩

/-- **Source:** Jech, open-set codes in the proof of Lemma 11.2, p.141.
**Definition:** Retain an index when its listed open set is contained in A,
and write zero otherwise.
**Rationale:** Gives a specified code for the union of all listed neighborhoods inside A.
**Formalization:** A natural-valued graph is formed by Separation-tested membership conditions. -/
noncomputable def openSetCode (G A : V) : V := by
  classical
  exact graph omega (fun n => if value G n ⊆ˢ A then n else empty)

/-- **Source:** Jech, parameters in the universal open set, p.141.
**Statement:** Every prescribed open-set code is a Baire point.
**Proof:** Each output is either its natural index or zero.
**Formalization:** The domain is exactly the internal omega. -/
theorem openSetCode_mem (G A : V) : openSetCode G A ∈ˢ (baireSpace : V) := by
  classical
  apply mem_baireSpace.mpr
  apply graph_isFunctionFrom
  intro n hn
  by_cases h : value G n ⊆ˢ A
  · simpa only [ite_eq_left h] using hn
  · simpa only [ite_eq_right h] using (empty_mem_omega (V := V))

/-- **Source:** Jech, the section calculation for (11.5), p.141.
**Statement:** A basis-containing open enumeration with empty zeroth term
represents every open set by the specified code's section.
**Proof:** Each retained term lies in the open set; a basic neighborhood of
any point appears at some retained index. The zero fallback contributes nothing.
**Formalization:** Gives an equality of the actual target and section sets. -/
theorem openSetCode_section {G A : V} (hzero : value G empty = empty)
    (hbasis : ∀ s, s ∈ˢ finiteSequences (omega : V) →
      ∃ n, n ∈ˢ (omega : V) ∧ value G n = baireCylinder s)
    (hA : A ∈ˢ (baireTopology : V)) :
    A = horizontalSection baireSpace (universalOpenSet G) (openSetCode G A) := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB, hBA⟩ := baire_isBasis.2.2 A hA x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hB
    obtain ⟨n, hn, hGn⟩ := hbasis s hs
    have hsub : value G n ⊆ˢ A := hGn.symm ▸ hBA
    refine mem_horizontalSection.mpr ⟨baire_isTopology.open_subset hA x hx,
      kpair_mem_universalOpenSet.mpr ⟨baire_isTopology.open_subset hA x hx,
        openSetCode_mem G A, n, hn, ?_⟩⟩
    rw [openSetCode, value_graph_on _ _ hn, ite_eq_left hsub, hGn]
    exact hxB
  · intro hx
    obtain ⟨_, hp⟩ := mem_horizontalSection.mp hx
    obtain ⟨_, _, n, hn, hxG⟩ := kpair_mem_universalOpenSet.mp hp
    rw [openSetCode, value_graph_on _ _ hn] at hxG
    by_cases hsub : value G n ⊆ˢ A
    · rw [ite_eq_left hsub] at hxG
      exact hsub x hxG
    · rw [ite_eq_right hsub, hzero] at hxG
      exact (not_mem_empty x hxG).elim

/-- **Source:** Jech, Lemma 11.2 at rank one and equations (11.4)–(11.5), pp.140–141.
**Statement:** Baire space has an actual universal Sigma-zero-one set.
**Proof:** Construct the basis enumeration, its open product set, and the
explicit code for every open section.
**Formalization:** This is existence, not a conditional universal-property wrapper.
**Axiom note:** The initial universal set requires no CountableChoice premise. -/
theorem universalBorelSigma_one : ∃ U : V,
    IsUniversalBorelSigma baireTopology baireSpace (vsucc empty) U := by
  obtain ⟨G, hG, hz, hb⟩ := baire_open_basis_sequence (V := V)
  refine ⟨universalOpenSet G, ?_, ?_⟩
  · rw [borelSigma_one]
    exact universalOpenSet_open hG
  · intro A hA
    rw [borelSigma_one] at hA
    exact ⟨openSetCode G A, openSetCode_mem G A, openSetCode_section hz hb hA⟩

/-- **Source:** Jech, Corollary 11.3 at rank one, p.141.
**Statement:** There is a Sigma-zero-one Baire set that is not Pi-zero-one.
**Proof:** Apply the diagonal argument to the constructed universal open set.
**Formalization:** The resulting witness is an actual open set with a proved failure of closedness. -/
theorem borel_strict_one : ∃ A : V,
    A ∈ˢ borelSigma baireTopology baireSpace (vsucc empty) ∧
      ¬ A ∈ˢ borelPi baireTopology baireSpace (vsucc empty) := by
  obtain ⟨U, hU⟩ := universalBorelSigma_one (V := V)
  exact ⟨diagonalSection baireSpace U, universalBorelSigma_diagonal baire_isTopology ordinal_empty.succ hU⟩

end Jech.Chapter11
