import Jech.Chapter11.BorelOperations
import Jech.Chapter11.BaireProperty
import Jech.Chapter11.PolishBaireCategory

/-!
# Baire approximations and regular open sets

## Exercise 11.5

**Statement.** If $A$ has the Baire property, there is a $G_\delta$ set
$G$ and an $F_\sigma$ set $F$ with $G\subseteq A\subseteq F$ and $F\setminus G$
meager.

<details class="proof" markdown="1">
<summary>Solution: closed nowhere dense covers</summary>

Enlarge the meager error of an open approximation to the union of the
closures of its nowhere dense pieces. This is a meager $F_\sigma$ set.
Add it to the open approximation, which is $F_\sigma$ in a Polish space.
This gives the required upper approximation. Apply the same construction
to the complement and take the complement of that upper approximation
to obtain the lower one.

</details>

## Exercise 11.6

**Statement.** A set with the Baire property has a unique regular open
representative modulo meager sets. An open set is regular when it equals
the interior of its closure.

<details class="proof" markdown="1">
<summary>Solution: regularize the open representative</summary>

Take the interior of the closure of an open approximation. Its difference
with the original open set lies in the nowhere dense boundary. The two
open sets have the same closure, so the enlarged open set is regular.
If two open sets agree modulo a meager set, neither can have a point
outside the closure of the other. Such a point would lie in a nonempty
open subset of the meager difference. In a Baire space this is impossible.
Equal closures give equal regular open representatives.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, the hint in Exercise 11.5, p.152.
**Statement:** Each meager set is contained in a meager F-sigma set.
**Proof:** Take the closure of each nowhere dense piece of its internal decomposition and form their union.
**Formalization:** The same omega graph supplies both the closed and nowhere dense descriptions. -/
theorem firstCategory_fSigma_superset {T X A : V} (hT : IsTopologyOn T X) (hA : IsFirstCategory T X A) :
    ∃ C, IsFSigma T X C ∧ IsFirstCategory T X C ∧ A ⊆ˢ C := by
  obtain ⟨F, hF, hd, he⟩ := hA
  let G := graph omega (fun n => topologicalClosure T X (value F n))
  have hG : IsFunctionFrom G omega (closedSets T X) := graph_isFunctionFrom (fun _ _ =>
    mem_closedSets.mpr (hT.closure_closed _))
  have hGX : IsFunctionFrom G omega (power X) := ⟨hG.1, hG.2.1,
    fun C hC => mem_power.mpr (mem_closedSets.mp (hG.2.2 C hC)).1⟩
  refine ⟨sUnion (ran G), ⟨G, hG, rfl⟩, ⟨G, hGX, ?_, rfl⟩, ?_⟩
  · intro n hn
    change IsNowhereDense T X (value (graph omega (fun i => topologicalClosure T X (value F i))) n)
    rw [value_graph_on _ _ hn]
    refine ⟨topologicalClosure_subset _ _ _, ?_⟩
    rw [closure_eq_of_closed hT (hT.closure_closed _)]
    exact (hd n hn).2
  · intro x hx
    obtain ⟨n, hn, hxF⟩ := (mem_sequenceSup hF.1).mp (he ▸ hx)
    have hnω := hF.2.1 ▸ hn
    refine (mem_sequenceSup hG.1).mpr ⟨n, hG.2.1.symm ▸ hnω, ?_⟩
    change x ∈ˢ value (graph omega (fun i => topologicalClosure T X (value F i))) n
    rw [value_graph_on _ _ hnω]
    exact subset_topologicalClosure hT (mem_power.mp (function_value_mem hF hnω)) x hxF

private theorem fSigma_binUnion (hCC : CountableChoice V) {T X A B : V} (hT : IsTopologyOn T X)
    (hA : IsFSigma T X A) (hB : IsFSigma T X B) : IsFSigma T X (binUnion A B) := by
  let E := binUnion (sing A) (sing B)
  have hc := atMostCountable_binUnion (Or.inl (finiteSet_singleton A)) (Or.inl (finiteSet_singleton B))
  have hf := countableChoice_fSigma_family_union hCC hT hc (fun C hC =>
    (mem_binUnion.mp hC).elim (fun h => (mem_sing.mp h).symm ▸ hA) (fun h => (mem_sing.mp h).symm ▸ hB))
  have he : sUnion E = binUnion A B := by
    apply ext
    intro x
    rw [mem_sUnion, mem_binUnion]
    constructor
    · rintro ⟨C, hC, hx⟩
      exact (mem_binUnion.mp hC).elim (fun h => Or.inl (mem_sing.mp h ▸ hx))
        (fun h => Or.inr (mem_sing.mp h ▸ hx))
    · intro hx
      rcases hx with hx | hx
      · exact ⟨A, mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl)), hx⟩
      · exact ⟨B, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hx⟩
  exact he ▸ hf

private theorem baireProperty_fSigma_superset (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : HasBaireProperty T X A) :
    ∃ C, IsFSigma T X C ∧ A ⊆ˢ C ∧ IsFirstCategory T X (diff C A) := by
  obtain ⟨_, U, hU, hErr⟩ := hA
  obtain ⟨C, hCf, hCm, hEC⟩ := firstCategory_fSigma_superset hP.1 hErr
  refine ⟨binUnion U C, fSigma_binUnion hCC hP.1 (polish_open_isFSigma hP hU) hCf, ?_, ?_⟩
  · intro x hx
    by_cases hxU : x ∈ˢ U
    · exact mem_binUnion.mpr (Or.inl hxU)
    · exact mem_binUnion.mpr (Or.inr (hEC x (mem_symmDiff.mpr (Or.inl ⟨hx, hxU⟩))))
  · apply firstCategory_subset hP.1 hCm
    intro x hx
    obtain ⟨hxUC, hxA⟩ := mem_diff.mp hx
    exact (mem_binUnion.mp hxUC).elim (fun hxU => hEC x (mem_symmDiff.mpr (Or.inr ⟨hxU, hxA⟩))) id

/-- **Source:** Jech, Chapter 11, Exercise 11.5, p.152.
**Statement:** A Baire-property set in a Polish space lies between a G-delta subset and an F-sigma superset whose difference is meager.
**Proof:** Construct the F-sigma approximation both for the set and for its complement, using a meager F-sigma hull of each open-approximation error.
**Formalization:** Both approximants use their actual internal countable graphs. -/
theorem exercise_11_5 (hCC : CountableChoice V) {T X A : V} (hP : IsPolishSpace T X)
    (hA : HasBaireProperty T X A) : ∃ G F, IsGDelta T X G ∧ IsFSigma T X F ∧
      G ⊆ˢ A ∧ A ⊆ˢ F ∧ IsFirstCategory T X (diff F G) := by
  classical
  obtain ⟨F, hF, hAF, hFm⟩ := baireProperty_fSigma_superset hCC hP hA
  have hcompl := (lemma_11_15 hP.1 hCC).1.complement_mem (mem_bairePropertySets.mpr hA)
  obtain ⟨D, hD, hAD, hDm⟩ := baireProperty_fSigma_superset hCC hP (mem_bairePropertySets.mp hcompl)
  let G := diff X D
  refine ⟨G, F, hD.complement, hF, ?_, hAF, ?_⟩
  · intro x hx
    obtain ⟨hxX, hxD⟩ := mem_diff.mp hx
    exact Classical.byContradiction (fun hxA => hxD (hAD x (mem_diff.mpr ⟨hxX, hxA⟩)))
  · apply firstCategory_subset hP.1 (firstCategory_binUnion hP.1 hCC hFm hDm)
    intro x hx
    obtain ⟨hxF, hxG⟩ := mem_diff.mp hx
    by_cases hxA : x ∈ˢ A
    · have hxD : x ∈ˢ D := Classical.byContradiction (fun hxD => hxG (mem_diff.mpr ⟨hA.1 x hxA, hxD⟩))
      exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hxD, fun hxAD => (mem_diff.mp hxAD).2 hxA⟩))
    · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hxF, hxA⟩))

/-- **Source:** Jech, Chapter 11, regular open sets in Exercise 11.6, p.152.
**Definition:** An open set is regular open if it is the interior of its closure.
**Rationale:** This equalizes open sets with the same closure while keeping the representative open.
**Formalization:** Both topological operations are relative to the actual carrier and topology. -/
def IsRegularOpenOn (T X U : V) : Prop := U ∈ˢ T ∧ topologicalInterior T (topologicalClosure T X U) = U

private theorem meager_symmDiff_trans (hCC : CountableChoice V) {T X A B C : V} (hT : IsTopologyOn T X)
    (hAB : IsFirstCategory T X (symmDiff A B)) (hBC : IsFirstCategory T X (symmDiff B C)) :
    IsFirstCategory T X (symmDiff A C) := by
  classical
  apply firstCategory_subset hT (firstCategory_binUnion hT hCC hAB hBC)
  intro x hx
  simp only [mem_symmDiff, mem_binUnion] at hx ⊢
  grind

private theorem meager_symmDiff_comm {T X A B : V} (h : IsFirstCategory T X (symmDiff A B)) :
    IsFirstCategory T X (symmDiff B A) := by
  have he : symmDiff A B = symmDiff B A := by
    apply ext
    intro x
    simp only [mem_symmDiff, or_comm]
  exact he ▸ h

private theorem regularize_open {T X U : V} (hT : IsTopologyOn T X) (hU : U ∈ˢ T) :
    let R := topologicalInterior T (topologicalClosure T X U)
    IsRegularOpenOn T X R ∧ IsFirstCategory T X (symmDiff U R) := by
  let C := topologicalClosure T X U
  let R := topologicalInterior T C
  have hUC : U ⊆ˢ C := subset_topologicalClosure hT (hT.open_subset hU)
  have hUR : U ⊆ˢ R := open_subset_interior hU hUC
  have hRC : R ⊆ˢ C := topologicalInterior_subset _ _
  have hC := hT.closure_closed U
  have hRCeq : topologicalClosure T X R = C :=
    Subset.antisymm (topologicalClosure_minimal hT hRC hC) (topologicalClosure_mono hT hUR)
  refine ⟨⟨hT.interior_open _, congrArg (topologicalInterior T) hRCeq⟩, ?_⟩
  have he : diff C U = inter C (diff X U) := by
    apply ext
    intro x
    rw [mem_diff, mem_inter, mem_diff]
    exact ⟨fun h => ⟨h.1, hC.1 x h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hclosed : IsClosed T X (diff C U) := he.symm ▸ hT.closed_inter hC (hT.closed_complement hU)
  have hbound : IsNowhereDense T X (diff C U) := by
    refine ⟨hclosed.1, ?_⟩
    rw [closure_eq_of_closed hT hclosed]
    apply eq_empty
    intro x hx
    have hI := hT.interior_open (diff C U)
    have hxCU := mem_diff.mp (topologicalInterior_subset T (diff C U) x hx)
    obtain ⟨y, hy, hyU⟩ := (mem_topologicalClosure hT).mp hxCU.1 |>.2 _ hI hx
    exact (mem_diff.mp (topologicalInterior_subset T (diff C U) y hy)).2 hyU
  apply firstCategory_subset hT (nowhereDense_firstCategory hbound)
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨hxU, hxNR⟩ | ⟨hxR, hxNU⟩
  · exact (hxNR (hUR x hxU)).elim
  · exact mem_diff.mpr ⟨hRC x hxR, hxNU⟩

private theorem open_subset_closure_of_meager_diff {T X U W : V} (hT : IsTopologyOn T X)
    (hspace : ∀ O, O ∈ˢ T → O ≠ empty → ¬ IsFirstCategory T X O)
    (hU : U ∈ˢ T) (hW : W ∈ˢ T) (hm : IsFirstCategory T X (symmDiff U W)) :
    U ⊆ˢ topologicalClosure T X W := by
  intro x hx
  apply Classical.byContradiction
  intro hxW
  let O := inter U (diff X (topologicalClosure T X W))
  have hxO : x ∈ˢ O := mem_inter.mpr ⟨hx, mem_diff.mpr ⟨hT.open_subset hU x hx, hxW⟩⟩
  apply hspace O (hT.inter_mem hU (hT.closure_closed W).2) (fun he => not_mem_empty x (he ▸ hxO))
  apply firstCategory_subset hT hm
  intro y hy
  obtain ⟨hyU, hyC⟩ := mem_inter.mp hy
  exact mem_symmDiff.mpr (Or.inl ⟨hyU, fun hyW =>
    (mem_diff.mp hyC).2 (subset_topologicalClosure hT (hT.open_subset hW) y hyW)⟩)

/-- **Source:** Jech, Chapter 11, Exercise 11.6, p.152.
**Statement:** On a space whose nonempty open sets are nonmeager, every Baire-property set has exactly one regular open representative modulo meager sets.
**Proof:** Regularize an open representative by taking the interior of its closure. Any other regular open representative has the same closure, since an open piece outside the other's closure would be meager.
**Formalization:** Gives the actual internal regular open set and uniqueness in the original carrier. -/
theorem baireProperty_regularOpen_representative (hCC : CountableChoice V) {T X A : V}
    (hT : IsTopologyOn T X) (hspace : ∀ U, U ∈ˢ T → U ≠ empty → ¬ IsFirstCategory T X U)
    (hA : HasBaireProperty T X A) : ∃ U, IsRegularOpenOn T X U ∧ IsFirstCategory T X (symmDiff A U) ∧
      ∀ W, IsRegularOpenOn T X W → IsFirstCategory T X (symmDiff A W) → W = U := by
  obtain ⟨_, O, hO, hAO⟩ := hA
  obtain ⟨hR, hOR⟩ := regularize_open hT hO
  have hAR := meager_symmDiff_trans hCC hT hAO hOR
  refine ⟨_, hR, hAR, ?_⟩
  intro W hW hAW
  have hWR := meager_symmDiff_trans hCC hT (meager_symmDiff_comm hAW) hAR
  have hWR' := open_subset_closure_of_meager_diff hT hspace hW.1 hR.1 hWR
  have hRW' := open_subset_closure_of_meager_diff hT hspace hR.1 hW.1 (meager_symmDiff_comm hWR)
  have hEq := Subset.antisymm (topologicalClosure_minimal hT hWR' (hT.closure_closed _))
    (topologicalClosure_minimal hT hRW' (hT.closure_closed _))
  exact hW.2.symm.trans ((congrArg (topologicalInterior T) hEq).trans hR.2)

/-- **Source:** Jech, Chapter 11, Exercise 11.6, p.152.
**Statement:** In a Polish space, each set with the Baire property has a unique regular open representative modulo the meager ideal.
**Proof:** Apply the regular-open theorem using the Polish Baire category theorem.
**Formalization:** Uses the topology and meager ideal of the original Polish carrier. -/
theorem exercise_11_6 (hCC : CountableChoice V) {T X A : V} (hP : IsPolishSpace T X)
    (hA : HasBaireProperty T X A) :
    ∃ U, IsRegularOpenOn T X U ∧ IsFirstCategory T X (symmDiff A U) ∧
      ∀ W, IsRegularOpenOn T X W → IsFirstCategory T X (symmDiff A W) → W = U :=
  baireProperty_regularOpen_representative hCC hP.1 (fun _ => polish_open_nonmeager hP) hA

end Jech.Chapter11
