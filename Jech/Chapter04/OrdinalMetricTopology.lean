import Jech.Chapter04.RealOrdinalMetricCompleteness

/-!
# Topologies from native real-valued metric graphs

Balls and the topology they induce are bounded families of internal
subsets. The triangle inequality and subtraction of real cuts give
a positive ball about each point of an open ball. These definitions
use the native ordinal-real metric interface on arbitrary carriers.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

local notation "R" => (realOrdinalSet : V)

/-- **Source:** Jech, Chapter 4, metric balls, pp. 40–44.
**Definition:** The ball consists of carrier points whose distance to the center lies strictly below the radius.
**Rationale:** Balls give the local neighborhoods of a metric graph.
**Formalization:** Separation bounds the ball by the carrier and evaluates the ordinal real distance graph. -/
noncomputable def ordinalMetricBall (d X x e : V) : V :=
  sep X (fun y => CutLT (ordinalMetricDistance d x y) e)

/-- **Source:** Jech, Chapter 4, metric-ball membership, pp. 40–44.
**Statement:** Membership in a native metric ball is carrier membership together with the strict distance bound.
**Proof:** Expand Separation.
**Formalization:** Both the distance and the bound are real cuts in the intended applications. -/
theorem mem_ordinalMetricBall {d X x e y : V} :
    y ∈ˢ ordinalMetricBall d X x e ↔ y ∈ˢ X ∧ CutLT (ordinalMetricDistance d x y) e :=
  mem_sep

/-- **Source:** Jech, Chapter 4, the center of a metric ball, pp. 40–44.
**Statement:** A carrier center is in each of its positive-radius balls.
**Proof:** The diagonal distance is zero by the zero-distance law.
**Formalization:** The radius comparison is proper inclusion of internal cuts. -/
theorem ordinalMetricBall_center {d X x e : V} (hd : IsRealOrdinalMetricOn d X) (hx : x ∈ˢ X)
    (he : CutLT realOrdinalZero e) : x ∈ˢ ordinalMetricBall d X x e :=
  mem_ordinalMetricBall.mpr ⟨hx, ((hd.zero_iff x hx x hx).mpr rfl).symm ▸ he⟩

/-- **Source:** Jech, Chapter 4, metric neighborhoods, pp. 40–44.
**Statement:** Increasing a radius enlarges its ordinal metric ball.
**Proof:** Compose the strict distance comparison with the given inclusion of radii.
**Formalization:** The values compared are actual internal sets. -/
theorem ordinalMetricBall_mono {d X x e r : V} (h : e ⊆ˢ r) :
    ordinalMetricBall d X x e ⊆ˢ ordinalMetricBall d X x r := by
  intro y hy
  obtain ⟨hyX, hye⟩ := mem_ordinalMetricBall.mp hy
  exact mem_ordinalMetricBall.mpr ⟨hyX, hye.of_lt_of_subset h⟩

/-- **Source:** Jech, Chapter 4, topology induced by a metric, pp. 40–44.
**Definition:** A subset is open when it contains a positive-radius ball around each of its points.
**Rationale:** This gives the local description of metric openness.
**Formalization:** Separation bounds the topology by the power set of the carrier, with radii drawn from the ordinal real cuts. -/
noncomputable def ordinalMetricTopology (d X : V) : V :=
  sep (power X) (fun U => ∀ x, x ∈ˢ U →
    ∃ e, e ∈ˢ R ∧ CutLT realOrdinalZero e ∧ ordinalMetricBall d X x e ⊆ˢ U)

/-- **Source:** Jech, Chapter 4, metric-open sets, pp. 40–44.
**Statement:** An open member lies in the carrier and contains a positive-radius ball about each of its points.
**Proof:** Expand Separation and power-set membership.
**Formalization:** Centers, radii, and neighborhoods are internal sets. -/
theorem mem_ordinalMetricTopology {d X U : V} : U ∈ˢ ordinalMetricTopology d X ↔
    U ⊆ˢ X ∧ ∀ x, x ∈ˢ U → ∃ e, e ∈ˢ R ∧ CutLT realOrdinalZero e ∧ ordinalMetricBall d X x e ⊆ˢ U := by
  rw [ordinalMetricTopology, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 4, topology induced by a metric, pp. 40–44.
**Statement:** The local ordinal metric ball condition defines a topology on the carrier.
**Proof:** Use a positive radius for the whole carrier. Local balls pass to unions, and the smaller of two radii works for intersections.
**Formalization:** Radii are compared in the internal linear order of ordinal real cuts. -/
theorem ordinalMetricTopology_isTopology (d X : V) : IsTopologyOn (ordinalMetricTopology d X) X := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · exact mem_ordinalMetricTopology.mpr ⟨Subset.refl X, fun _ _ =>
      ⟨realOrdinalOne, realOrdinalOne_mem, realOrdinalZero_lt_one, sep_subset⟩⟩
  · intro C hC
    apply mem_ordinalMetricTopology.mpr
    constructor
    · intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
      exact (mem_ordinalMetricTopology.mp (hC U hU)).1 x hxU
    · intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
      obtain ⟨e, he, hp, hs⟩ := (mem_ordinalMetricTopology.mp (hC U hU)).2 x hxU
      exact ⟨e, he, hp, fun y hy => mem_sUnion.mpr ⟨U, hU, hs y hy⟩⟩
  · intro U W hU hW
    obtain ⟨hUX, hUl⟩ := mem_ordinalMetricTopology.mp hU
    obtain ⟨hWX, hWl⟩ := mem_ordinalMetricTopology.mp hW
    refine mem_ordinalMetricTopology.mpr ⟨Subset.trans (inter_subset_left U W) hUX, ?_⟩
    intro x hx
    obtain ⟨e, he, hep, heU⟩ := hUl x (mem_inter.mp hx).1
    obtain ⟨r, hr, hrp, hrW⟩ := hWl x (mem_inter.mp hx).2
    rcases realOrdinal_subset_total he hr with her | hre
    · exact ⟨e, he, hep, fun y hy => mem_inter.mpr ⟨heU y hy, hrW y (ordinalMetricBall_mono her y hy)⟩⟩
    · exact ⟨r, hr, hrp, fun y hy => mem_inter.mpr ⟨heU y (ordinalMetricBall_mono hre y hy), hrW y hy⟩⟩

/-- **Source:** Jech, Chapter 4, openness of metric balls, pp. 40–44.
**Statement:** A ball centered in the carrier with an ordinal real radius is open.
**Proof:** Around a point in the ball, subtract its distance from the radius. The resulting positive difference and the triangle inequality give a ball within the original ball.
**Formalization:** The radius difference and triangle bound use native cut arithmetic. -/
theorem ordinalMetricBall_open {d X c e : V} (hd : IsRealOrdinalMetricOn d X) (hc : c ∈ˢ X)
    (he : e ∈ˢ R) : ordinalMetricBall d X c e ∈ˢ ordinalMetricTopology d X := by
  refine mem_ordinalMetricTopology.mpr ⟨sep_subset, ?_⟩
  intro x hx
  obtain ⟨hxX, hcx⟩ := mem_ordinalMetricBall.mp hx
  let a := ordinalMetricDistance d c x
  have ha : a ∈ˢ R := function_value_mem hd.function (kpair_mem_prod.mpr ⟨hc, hxX⟩)
  let r := realOrdinalSub e a
  have hr : r ∈ˢ R := realOrdinalSub_mem he ha
  have hPos := realOrdinalAdd_lt_add_right_iff realOrdinalZero_mem hr ha
  have hrp : CutLT realOrdinalZero r := by
    rw [realOrdinalZero_add ha, realOrdinalSub_add_cancel he ha] at hPos
    exact hPos.mp hcx
  refine ⟨r, hr, hrp, ?_⟩
  intro y hy
  obtain ⟨hyX, hxy⟩ := mem_ordinalMetricBall.mp hy
  have hval := function_value_mem hd.function (kpair_mem_prod.mpr ⟨hxX, hyX⟩)
  have ht := realOrdinalAdd_lt_add_left hval hr ha hxy
  have heq : realOrdinalAdd a r = e :=
    (realOrdinalAdd_comm _ _).trans (realOrdinalSub_add_cancel he ha)
  exact mem_ordinalMetricBall.mpr ⟨hyX, CutLT.of_subset_of_lt (hd.triangle c hc x hxX y hyX) (heq ▸ ht)⟩

/-- **Source:** Jech, Chapter 4, Definition 4.12, p. 44.
**Definition:** A space is Polish in the ordinal real metric presentation if it is homeomorphic to a separable space with a complete native metric.
**Rationale:** It may use a homeomorphic carrier for the compatible metric.
**Formalization:** The metric, both carriers and topologies, and the homeomorphism are internal sets. -/
def IsRealOrdinalPolishSpace (T X : V) : Prop :=
  IsTopologyOn T X ∧ ∃ Y d f, IsCompleteRealOrdinalMetric d Y ∧
    IsSeparable (ordinalMetricTopology d Y) Y ∧
      IsHomeomorphismFrom f X T Y (ordinalMetricTopology d Y)

end Jech.Chapter04
