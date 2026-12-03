import Jech.Chapter08.Solovay
import Jech.Chapter08.NormalFilters
import Jech.Chapter07.Ultrafilters

/-!
# Stationary sets with stationary complements

The club filter is not an ultrafilter under Choice. There is a
subset $S\subseteq\kappa$ such that both $S$ and its
complement are stationary. Neither side can contain a club,
because that club would be avoided by the other stationary side.
Consequently the club filter cannot decide this subset.

When two different infinite regular cardinals $\lambda$ and
$\mu$ lie below $\kappa$, the disjoint stationary classes
$E^\kappa_\lambda$ and $E^\kappa_\mu$ already give such
an example. In particular this is the source's argument above
$\omega_1$, where the cofinalities $\omega$ and $\omega_1$
are available. At $\kappa=\omega_1$ that pair is unavailable;
Solovay's splitting theorem supplies two disjoint stationary
pieces instead. The latter argument works uniformly at every
regular uncountable cardinal.

<details class="proof" markdown="1">
<summary>Proof</summary>

If stationary sets $S$ and $T$ are disjoint, then $T$ is
contained in $\kappa\setminus S$. Stationarity passes upward,
so the complement of $S$ is stationary. Apply this first to
distinct cofinality classes, or to the zero-th and first pieces
of a stationary partition of the whole cardinal.

If an ultrafilter contained exactly the club-filter members, it
would contain either $S$ or its complement. In either case a
club inside that chosen side would have to meet the other
stationary side, contradicting disjointness.

The source's relative-consistency remarks about omitting Choice
are references to later set-theoretic results. No consistency
claim is being inferred from these formal theorems.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, stationary examples preceding Lemma 8.8, p.94.
**Statement:** If a stationary set is disjoint from another stationary set, the first has stationary complement.
**Proof:** The second stationary set is included in that complement, so use upward preservation of stationarity.
**Formalization:** Disjointness is exact emptiness of the internal intersection. -/
theorem stationary_complement_of_disjoint {k S T : V}
    (hT : IsStationary k T) (hdis : inter S T = empty) : IsStationary k (diff k S) := by
  apply hT.mono ?_ sep_subset
  intro x hx
  refine mem_diff.mpr ⟨hT.subset x hx, ?_⟩
  intro hxS
  exact not_mem_empty x (hdis ▸ mem_inter.mpr ⟨hxS, hx⟩)

/-- **Source:** Jech, Chapter 8, two cofinality classes above omega one, p.94.
**Statement:** When two distinct infinite regular cofinalities lie below the ambient regular cardinal, either cofinality class has stationary complement.
**Proof:** The other cofinality class is stationary and disjoint from it.
**Formalization:** The regularity hypotheses are explicit, so this consequence requires no added Choice premise of its own. -/
theorem cofinalityClass_stationary_complement {k l m : V} (hk : IsRegularCardinal k)
    (hl : IsRegularCardinal l) (hm : IsRegularCardinal m)
    (hlk : l ∈ˢ k) (hmk : m ∈ˢ k) (hne : l ≠ m) :
    IsStationary k (cofinalityClass k l) ∧ IsStationary k (diff k (cofinalityClass k l)) :=
  ⟨isStationary_cofinalityClass hk hl hlk,
    stationary_complement_of_disjoint (isStationary_cofinalityClass hk hm hmk)
      (cofinalityClass_disjoint hne)⟩

/-- **Source:** Jech, Chapter 8, applying splitting to the whole cardinal, pp.94–95.
**Statement:** A positive limit ordinal is stationary in itself.
**Proof:** Every club is unbounded, hence has a point above zero in the ambient carrier.
**Formalization:** States the stronger limit-ordinal scope rather than adding unnecessary regularity. -/
theorem isStationary_whole {k : V} (hk : IsLimitOrdinal k) (hkn : k ≠ empty) :
    IsStationary k k := by
  refine ⟨Subset.refl k, ?_⟩
  intro C hC
  obtain ⟨x, hx, _⟩ := (cofinalSubset_iff_above hk.1 hC.subset).mp hC.unbounded empty
    (hk.1.zero_mem_iff.mpr hkn)
  exact ⟨x, hC.subset x hx, hx⟩

/-- **Source:** Jech, Chapter 8, stationary costationary sets before Lemma 8.8, p.94; follows uniformly from Theorem 8.10.
**Statement:** Under Choice every regular uncountable cardinal has a stationary subset with stationary complement.
**Proof:** Take two distinct stationary pieces of Solovay's exact partition of the whole cardinal; the second lies in the first's complement.
**Formalization:** Uses the explicit zero and successor-zero indices of the internal partition graph. -/
theorem stationary_costationary_exists (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    ∃ S, IsStationary k S ∧ IsStationary k (diff k S) := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  obtain ⟨P, hP⟩ := solovay_stationary_partition hAC hk hu
    (isStationary_whole hlim (ne_empty_of_mem hu))
  have hzero : (empty : V) ∈ˢ k := hk.2.1 empty empty_mem_omega
  have hone : vsucc (empty : V) ∈ˢ k := hk.2.1 _ (vsucc_mem_omega empty_mem_omega)
  have hne : (empty : V) ≠ vsucc empty := by
    intro he
    have h := self_mem_vsucc (empty : V)
    rw [← he] at h
    exact not_mem_empty empty h
  exact ⟨value P empty, hP.stationary empty hzero,
    stationary_complement_of_disjoint (hP.stationary _ hone) (hP.disjoint empty hzero _ hone hne)⟩

/-- **Source:** Jech, Chapter 8, club filter is not an ultrafilter under AC, p.94.
**Statement:** Under Choice the club filter of a regular uncountable cardinal is not an ultrafilter.
**Proof:** An ultrafilter decision for a stationary costationary set would put a club in one side, contradicting stationarity of the other.
**Formalization:** Uses the shared proper-ultrafilter structure and actual included club witnesses. -/
theorem clubFilter_not_ultrafilter (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    ¬ IsUltrafilterOn (clubFilter k) k := by
  intro hU
  obtain ⟨S, hS, hc⟩ := stationary_costationary_exists hAC hk hu
  rcases hU.decides hS.subset with h | h
  · obtain ⟨_, C, hC, hCS⟩ := mem_clubFilter.mp h
    obtain ⟨x, hx, hxC⟩ := hc.meets C hC
    exact (mem_diff.mp hx).2 (hCS x hxC)
  · obtain ⟨_, C, hC, hCcomp⟩ := mem_clubFilter.mp h
    obtain ⟨x, hx, hxC⟩ := hS.meets C hC
    exact (mem_diff.mp (hCcomp x hxC)).2 hx

end Jech.Chapter08
