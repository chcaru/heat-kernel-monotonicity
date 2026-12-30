/-
Normalize a nonvanishing vector field without changing its perpendicular space.
-/
import PolarHeat.MovingProjection

open Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {ι : Type} [DecidableEq ι]

namespace MovingFrame

omit [FiniteDimensional ℝ E] in
theorem normalize_column {v : E → E} (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) (h : g x (v x) (v x) = 1) :
    ∃ w : E → E, w x = v x ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y ∧ g y (w y) (w y) = 1 ∧
      ∀ u, g y u (v y) = 0 → g y u (w y) = 0 := by
  let f := fun y => g y (v y) (v y)
  have hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y := by
    filter_upwards [hg,hs] with y hy hv
    exact (hy.clm_apply hv).clm_apply hv
  have hp : 0 < f x := by rw [show f x = 1 from h];norm_num
  refine ⟨fun y => (Real.sqrt (f y))⁻¹ • v y,by simp [f,h],?_⟩
  filter_upwards [hf,hs,hf.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)] with y hd hv hy
  have hy' : 0 < f y := hy
  have hr := Real.sqrt_pos.mpr hy'
  refine ⟨((hd.sqrt hy'.ne').inv hr.ne').smul hv,?_,?_⟩
  · simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    change _ * (_ * f y) = _
    field_simp
    rw [Real.sq_sqrt hy'.le]
  intro u hu
  rw [map_smul,hu,smul_zero]
end MovingFrame
end
end PolarHeat.Geometry
