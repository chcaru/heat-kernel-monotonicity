/-
An actual smooth manifold atlas on the special unitary group for its
usual topology. All coordinate changes are smooth. The local C²
condition in the coordinate proof agrees with mathlib's ContMDiff.
-/
import MetricHeat.Neighborhood
import MetricHeat.Extension
import MetricHeat.Gram
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n}

@[implicit_reducible]
def Axes.atlasData (h : Axes B) : ChartedSpace (Params d) (SU n) where
  atlas := Set.range h.coordChart
  chartAt := h.coordChart
  mem_chart_source := h.center_mem
  chart_mem_atlas := fun g => ⟨g,rfl⟩

theorem Axes.metric_posDef (h : Axes B) (g : SU n) {x : Params d}
    (hx : x ∈ (h.coordChart g).target) : (h.metric g x).PosDef :=
  h.positive _ _ (h.nearOrigin_spec g hx.1).2

theorem Axes.transition (h : Axes B) (g : SU n) {r : ℕ}
    {C : Fin r → Mat n} (k : Axes C) (a : SU n) (x : Params d)
    (hx : h.patch g x ∈ (k.coordChart a).source) :
    ContDiffAt ℝ ∞ (fun y => localCoord C a (h.patch g y).val) x :=
  by
    have ht := (k.nearBase_spec a hx.1).2.comp x (f := fun y => (h.patch g y).val)
      (h.patch_smooth g).contDiffAt
    exact ht

theorem Axes.manifold (h : Axes B) :
    letI := h.atlasData
    IsManifold 𝓘(ℝ,Params d) ∞ (SU n) := by
  letI := h.atlasData
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨g,rfl⟩ : ∃ g, h.coordChart g = e := he
  obtain ⟨a,rfl⟩ : ∃ a, h.coordChart a = e' := he'
  intro x hx
  exact (h.transition g h a x hx.1.2).contDiffWithinAt

theorem Axes.contMDiff_iff (h : Axes B) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {f : SU n → E} :
    letI := h.atlasData
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,E) r f ↔
      ∀ g, ContDiffAt ℝ r (fun x => f (h.patch g x)) 0 := by
  letI := h.atlasData
  change (∀ g, ContMDiffAt 𝓘(ℝ,Params d) 𝓘(ℝ,E) r f g) ↔ _
  apply forall_congr'
  intro g
  rw [contMDiffAt_iff_source,modelWithCornersSelf_coe,Set.range_id,
    contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt]
  change ContDiffAt ℝ r (fun x => f (h.patch g x)) (localCoord B g g.val) ↔ _
  rw [localCoord_center]

theorem Axes.regular_atlas (h : Axes B) (f : SU n → ℝ) :
    letI := h.atlasData
    h.Regular f ↔ ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,ℝ) 2 f :=
  h.contMDiff_iff.symm

theorem Axes.inclusion (h : Axes B) :
    letI := h.atlasData
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) ∞ (fun g : SU n => g.val) :=
  h.contMDiff_iff.mpr fun g => (h.patch_smooth g).contDiffAt

end
end HeatKernel.FirstFoot.MetricHeat
