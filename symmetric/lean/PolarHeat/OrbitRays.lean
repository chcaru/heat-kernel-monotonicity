/-
All tangent rays are complete geodesics, including on an individual factor.
-/
import PolarHeat.LeafMotion
import PolarHeat.SymmetricManifold

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {D : Submodule ℝ T} {v w : T}

theorem along (v : T) (s t : ℝ) :
    dist (q.exp (s • v)) (q.exp (t • v)) = dist q.o (q.exp ((t-s) • v)) := by
  have hc : Commute (M.P (s • v)) (M.P ((t-s) • v)) := by
    rw [map_smul,map_smul]
    exact ((Commute.refl _).smul_left _).smul_right _
  have he := q.translated hc
  rw [← add_smul,add_sub_cancel] at he
  rw [he,← q.shift_pole,(q.move _).dist_eq]

theorem ray (v : T) : Riemann.Geodesic ‖v‖ (fun t => q.exp (t • v)) := by
  obtain ⟨r,hr,_,hs⟩ := q.short
  intro t
  have hc : Continuous (fun s : ℝ => ‖s • v‖) := by fun_prop
  obtain ⟨a,ha,he⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt (x := 0)).eventually (gt_mem_nhds (a := r) (by simpa using hr)))
  refine ⟨a/2,half_pos ha,?_⟩
  intro s h₁ w h₂
  have hm : w-s ∈ Metric.ball (0 : ℝ) a := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,← Real.dist_eq]
    exact (dist_triangle_right w s t).trans_lt (by
      rw [Metric.mem_ball] at h₁ h₂
      linarith)
  rw [q.along,hs _ (he hm),norm_smul,Real.norm_eq_abs,abs_sub_comm]

theorem param_ray (a : D) : Riemann.Geodesic ‖a‖ (fun t => q.param D (t • a)) :=
  q.ray a

end Orbit
end SymmetricPair

namespace Riemann

theorem Geodesic.ratio {X : Type} [MetricSpace X] {u : ℝ} {γ : ℝ → X}
    (h : Geodesic u γ) (t : ℝ) :
    Tendsto (fun r => dist (γ t) (γ (t+r))^2 / r^2) (𝓝[≠] 0) (𝓝 (u^2)) := by
  obtain ⟨a,ha,he⟩ := h t
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) ha), self_mem_nhdsWithin]
    with r hr hn
  have hm : t+r ∈ Metric.ball t a := by simpa [Metric.mem_ball,Real.dist_eq] using hr
  rw [he t (Metric.mem_ball_self ha) _ hm,show t - (t+r) = -r by ring,abs_neg,
    mul_pow,sq_abs,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

end Riemann
end
end PolarHeat
