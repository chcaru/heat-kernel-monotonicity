/-
Every continuous germ of a sheet is smooth at its base point.
-/
import PolarHeat.CoverSmoothness

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {x : X} {a : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric
namespace Fibre

variable {y : Y} {b : F} {p : X → Y} {q : Y → X}

variable (E F) (c : LocalCover p) (hq : ContinuousAt q y) (hi : p ∘ q =ᶠ[𝓝 y] id)
include c hq hi

set_option maxHeartbeats 550000 in
theorem smooth : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ q y := by
  let e := c.2.1.isLocalHomeomorph.localInverseAt (q y)
  have hp : ⇑e.symm = p := c.2.1.isLocalHomeomorph.localInverseAt_symm _
  have hx : q y ∈ e.target := c.2.1.isLocalHomeomorph.self_mem_localInverseAt_target
  have hy : y ∈ e.source := by
    have h := e.symm.map_source hx
    rw [hp,show p (q y) = y from hi.self_of_nhds] at h
    exact h
  have he : q =ᶠ[𝓝 y] e := by
    filter_upwards [hq (e.open_target.mem_nhds hx),hi] with w hw he
    have h := e.right_inv hw
    rw [hp,show p (q w) = w from he] at h
    exact h.symm
  obtain ⟨r,hr,hd⟩ := c.2.2 (q y)
  have hb := hq (ball_mem_nhds _ hr)
  refine (smooth_local (E := F) (F := E) e hy ?_).congr_of_eventuallyEq he
  filter_upwards [hb,he,hi] with w hw hw' hw''
  filter_upwards [hb,he,hi] with z hz hz' hz''
  rw [←hz',←hw',←hd _ hz _ hw,show p (q z) = z from hz'',show p (q w) = w from hw'']

end Fibre
end
end PolarHeat.Riemann
