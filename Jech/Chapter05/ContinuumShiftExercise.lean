import Jech.Chapter05.ContinuumLimits
import Jech.Chapter03.CofinalityExamples

/-!
# Exercise 5.15: a uniform shift must be finite

**Statement.** Suppose an ordinal $\beta$ satisfies
$2^{\aleph_\alpha}=\aleph_{\alpha+\beta}$ for every
ordinal $\alpha$. Prove $\beta<\omega$.

The addition in the index is **ordinal addition**. The same
$\beta$ must work at every index, including singular limit
indices. That uniformity lets a plateau below one carefully chosen
singular cardinal contradict the proposed value at the cardinal
itself. No assumption about which finite shifts are consistent is
part of the conclusion.

<details class="proof" markdown="1">
<summary>Solution following the source hint</summary>

Suppose $\beta\geq\omega$. Choose the least ordinal
$\alpha$ such that $\alpha+\beta>\beta$; the candidate
$\beta$ itself shows that such an ordinal exists. It is positive,
and every $\xi<\alpha$ satisfies $\xi+\beta=\beta$.
Also $1+\beta=\beta$: write $\beta=\omega+\gamma$
and use $1+\omega=\omega$. Consequently $\alpha$ cannot
be a successor, since a successor step before adding $\beta$
would be absorbed. Thus $\alpha$ is a nonzero limit.

Put $\kappa=\aleph_{\alpha+\alpha}$. Normality of
ordinal addition and of the aleph function gives
$\operatorname{cf}\kappa=\operatorname{cf}\alpha
\leq\alpha<\kappa$, so $\kappa$ is singular. Every
aleph between $\aleph_\alpha$ and $\kappa$ has index
$\alpha+\xi$ for some $\xi<\alpha$. The proposed law
therefore assigns the same continuum value to all of them:

$$2^{\aleph_{\alpha+\xi}}
 =\aleph_{\alpha+(\xi+\beta)}
 =\aleph_{\alpha+\beta}.$$

Corollary 5.17 carries this plateau to $\kappa$. But the proposed
law at $\kappa$ gives $\aleph_{\alpha+\alpha+\beta}$,
which is strictly larger: $\beta<\alpha+\beta$, and
addition on the right of a fixed ordinal is strictly increasing.
This contradiction proves that $\beta$ is finite.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 5, Exercise 5.15 and its hint, p.60.
**Statement:** An ordinal shift giving the continuum at every aleph by the same ordinal-index addition must be finite.
**Proof:** Choose the least left summand moving an infinite shift, prove that summand is a positive limit, and use the resulting continuum plateau below a singular aleph to contradict strict increase at its endpoint.
**Formalization:** Uses ordinal class leastness, actual aleph cofinalities, and the proved singular plateau theorem; no continuum hypothesis is assumed. -/
theorem exercise_5_15 (hAC : AxiomOfChoice V) {b : V} (hb : IsOrdinal b)
    (hshift : ∀ a, IsOrdinal a → continuum hAC (aleph a) = aleph (ordinalAdd a b)) :
    b ∈ˢ (omega : V) := by
  classical
  apply Classical.byContradiction
  intro hnfinite
  have hωb : (omega : V) ⊆ˢ b := by
    rcases hb.trichotomy ordinal_omega with h | he | h
    · exact False.elim (hnfinite h)
    · exact he.symm ▸ Subset.refl omega
    · exact hb.subset_of_mem h
  have hbn : b ≠ empty := ne_empty_of_mem (hωb _ empty_mem_omega)
  have h1 : IsOrdinal (vnat 1 : V) := ordinal_natural (vnat_mem_omega 1)
  have hone : ordinalAdd (vnat 1) b = b := by
    obtain ⟨d, hd, he, _⟩ := ordinalAdd_remainder ordinal_omega hb hωb
    rw [← he, ordinalAdd_assoc h1 ordinal_omega hd,
      ordinalAdd_nat_omega (vnat_mem_omega 1)]
  obtain ⟨a, ⟨ha, hgrow⟩, hleast⟩ := ordinal_class_least
    (fun a => IsOrdinal a ∧ b ∈ˢ ordinalAdd a b) (fun _ h => h.1)
    ⟨b, hb, ordinalAdd_lt_of_ne_zero hb hb hbn⟩
  have han : a ≠ empty := by
    intro he
    rw [he, ordinalAdd_zero_left hb] at hgrow
    exact hb.not_mem_self hgrow
  have habsorbed : ∀ c, c ∈ˢ a → ordinalAdd c b = b := by
    intro c hca
    have hc := ha.mem hca
    rcases (hb.subset_iff (ordinal_add hc hb)).mp (ordinalAdd_right_subset hc hb) with he | h
    · exact he.symm
    · rcases hleast c ⟨hc, h⟩ with he | hac
      · exact False.elim (ha.not_mem_self (he ▸ hca))
      · exact False.elim (ha.mem_asymm hca hac)
  have hal : IsLimitOrdinal a := by
    refine ⟨ha, ?_⟩
    intro c hc he
    have hca : c ∈ˢ a := he.symm ▸ self_mem_vsucc c
    have hs : ordinalAdd a b = b := by
      rw [he]
      change ordinalAdd (vsucc c) b = b
      rw [← ordinalAdd_one c]
      change ordinalAdd (ordinalAdd c (vnat 1)) b = b
      rw [← ordinalAdd_assoc hc h1 hb]
      change ordinalAdd c (ordinalAdd (vnat 1) b) = b
      rw [hone, habsorbed c hca]
    rw [hs] at hgrow
    exact hb.not_mem_self hgrow
  let d := ordinalAdd a a
  have hd : IsOrdinal d := ordinal_add ha ha
  have hdl : IsLimitOrdinal d := (ordinalAdd_normal ha).map_limit hal han
  have hdn : d ≠ empty := (ordinalAdd_normal ha).map_ne_zero ha han
  have had : a ∈ˢ d := ordinalAdd_lt_of_ne_zero ha ha han
  have hak : a ∈ˢ aleph d := aleph_extensive hd _ had
  have hcf : cofinality (aleph d) = cofinality a := by
    rw [cofinality_aleph_limit hdl hdn]
    exact cofinality_normal_image (ordinalAdd_normal ha) hal han
  have hk : IsSingularCardinal (aleph d) := by
    refine ⟨aleph_cardinal hd, omega_subset_aleph hd, ?_⟩
    rw [hcf]
    exact ordinal_le_lt_mem (cofinality_isCardinal hal han).ordinal ha (aleph_ordinal hd)
      (cofinality_le hal han) hak
  have hplateau : continuum hAC (aleph d) = aleph (ordinalAdd a b) := by
    apply continuum_eventually_constant_value hAC hk
    refine ⟨aleph a, aleph_cardinal ha, aleph_strict ha hd had, ?_⟩
    intro n hn hnk hanN
    have hωn : (omega : V) ⊆ˢ n := Subset.trans (omega_subset_aleph ha) hanN
    obtain ⟨c, hc, rfl⟩ := infinite_cardinal_is_aleph hn hωn
    have hcd : c ∈ˢ d := (aleph_mem_iff hc hd).mp hnk
    have hac : a ⊆ˢ c := by
      rcases ha.trichotomy hc with h | he | h
      · exact hc.subset_of_mem h
      · exact he ▸ Subset.refl a
      · exact False.elim ((aleph_ordinal hc).not_mem_self (hanN _ (aleph_strict hc ha h)))
    rcases (mem_ordinalAdd_iff ha ha).mp hcd with hca | ⟨x, hxa, he⟩
    · exact False.elim (hc.not_mem_self (hac _ hca))
    · rw [hshift c hc, he, ← ordinalAdd_assoc ha (ha.mem hxa) hb, habsorbed x hxa]
  have hstrict : aleph (ordinalAdd a b) ∈ˢ aleph (ordinalAdd d b) := by
    have h := ordinalAdd_strictMono ha (ordinal_add ha hb) hgrow
    rw [ordinalAdd_assoc ha ha hb] at h
    exact aleph_strict (ordinal_add ha hb) (ordinal_add hd hb) h
  rw [← hshift d hd, hplateau] at hstrict
  exact (aleph_ordinal (ordinal_add ha hb)).not_mem_self hstrict

end Jech.Chapter05
