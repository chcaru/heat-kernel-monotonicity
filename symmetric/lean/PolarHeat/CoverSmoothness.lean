/-
A local isometric covering is smooth and preserves dimension.
-/
import PolarHeat.LocalSmoothness
import PolarHeat.SymmetricManifold

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

section
variable {E F X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MetricSpace X] [MetricSpace Y] [ChartedSpace E X] [ChartedSpace F Y] {x : X}

theorem local_rank {f : X → Y} {g : Y → X}
    (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x) (hg : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) : Module.finrank ℝ E ≤ Module.finrank ℝ F := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,F) (f x)) := (inferInstance : FiniteDimensional ℝ F)
  apply LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x).toLinearMap)
  have hi := mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at hi
  intro v w h
  exact (DFunLike.congr_fun hi v).trans ((congrArg
    (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g (f x)) h).trans (DFunLike.congr_fun hi w).symm)

end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric

variable (E F) {p : X → Y}

set_option maxHeartbeats 420000 in
theorem LocalCover.local_data (c : LocalCover p) (x : X) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ p x ∧ Module.finrank ℝ E = Module.finrank ℝ F := by
  let e := (c.2.1.isLocalHomeomorph.localInverseAt x).symm
  have hp : ⇑e = p := c.2.1.isLocalHomeomorph.localInverseAt_symm _
  have hx : x ∈ e.source := c.2.1.isLocalHomeomorph.self_mem_localInverseAt_target
  obtain ⟨r,hr,hd⟩ := c.2.2 x
  have hb := ball_mem_nhds x hr
  rw [← hp] at hd ⊢
  have hi := e.map_source hx
  have hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ e x := smooth_local e hx
    (by filter_upwards [hb] with w hw; filter_upwards [hb] with z hz using hd z hz w hw)
  have hh : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have ht := (e.symm.continuousAt hi).tendsto
    rwa [e.left_inv hx] at ht
  have hg : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ e.symm (e x) := by
    apply smooth_local e.symm hi
    filter_upwards [hh hb,e.open_target.mem_nhds hi] with w hw hw'
    filter_upwards [hh hb,e.open_target.mem_nhds hi] with z hz hz'
    simpa only [e.right_inv hw',e.right_inv hz'] using (hd _ hz _ hw).symm
  refine ⟨hf,le_antisymm (local_rank hf hg ?_) (local_rank (g := ⇑e) hg ?_ ?_)⟩
  · filter_upwards [e.open_source.mem_nhds hx] with y hy using e.left_inv hy
  · rwa [e.left_inv hx]
  filter_upwards [e.open_target.mem_nhds hi] with y hy using e.right_inv hy

end
end PolarHeat.Riemann
