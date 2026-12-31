/-
Uniform control of the full finite heat polynomial near the center.
-/
import PolarHeat.PrincipalQuadratic
import PolarHeat.HeatCoefficients

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

namespace Normalized
variable (h : Normalized g) (hr : ∀ᶠ y in 𝓝 (0:E), g y y = innerSL ℝ y)
include h hr

lemma approx_quadratic (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ z : E, ‖z‖ < r → |approx g n t z - 1| ≤ C * (t+‖z‖^2) := by
  obtain ⟨a,ha,hh⟩ := h.principal_quadratic hr
  obtain ⟨s,hs,h₁⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨L,S,hS,hL⟩ := ((h.approx_smooth n).contDiffAt (x := ((0:ℝ),(0:E))) |>.of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨r,hr',h₂⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨a+L,by positivity,min s r,lt_min hs hr',?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr')]
    with t (ht : 0 < t) (ht' : t < r)
  intro z hz
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hz
  have hp : (t,z) ∈ S := h₂ (by simp [mem_ball,Prod.dist_eq,abs_of_pos ht,ht',hv])
  have hq : ((0:ℝ),z) ∈ S := h₂ (by simp [mem_ball,Prod.dist_eq,hv])
  have hl := hL.dist_le_mul _ hp _ hq
  simp only [Function.uncurry_apply_pair,approx_zero,Prod.dist_eq,dist_self,Real.dist_eq,
    sub_zero,abs_of_pos ht,max_eq_left ht.le] at hl
  have hk := h₁ (show z ∈ ball (0:E) s by simpa using hu)
  refine (abs_sub_le _ (principal g z) _).trans ?_
  have : 0 ≤ (L:ℝ) := by positivity
  nlinarith [show |principal g z - 1| ≤ a * ‖z‖^2 from hk,mul_nonneg this (sq_nonneg ‖z‖)]

end Normalized
end
end PolarHeat.Geometry
