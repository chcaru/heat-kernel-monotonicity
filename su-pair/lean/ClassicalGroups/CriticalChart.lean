/-
Simultaneous logarithm coordinates for SU(3) and the critical set, using the full Hessian radical.
-/
import ClassicalGroups.ExponentialLocus

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

open MetricHeat

def rad (t : ℝ) (P : SU 3) : Submodule ℝ (Mat 3) where
  carrier := {X | radical t P X}
  zero_mem' := radical_zero _ _
  add_mem' := by
    intro X Y hx hy
    refine ⟨(directions 3).add_mem hx.1 hy.1,fun Z hz => ?_⟩
    rw [map_add,_root_.add_apply,hx.2 _ hz,hy.2 _ hz,zero_add]
  smul_mem' := by
    intro a X hx
    refine ⟨(directions 3).smul_mem a hx.1,fun Z hz => ?_⟩
    rw [map_smul,_root_.smul_apply,hx.2 _ hz,smul_zero]

def chart (P : SU 3) (M : Mat 3) := logarithm (star P.val * M)

theorem chart_identity (P : SU 3) : chart P P.val = 0 := by
  rw [chart,left_unit,MetricHeat.log_one]

theorem patch_chart (P : SU 3) :
    ∀ᶠ M in 𝓝 P.val, ContDiffAt ℝ 2 (chart P) M ∧ patch P (chart P M) = M := by
  have hc : Tendsto (fun M => star P.val * M) (𝓝 P.val) (𝓝 1) := by
    rw [← left_unit P]
    exact ((continuous_const (y:=star P.val)).mul continuous_id).tendsto P.val
  filter_upwards [hc.eventually ((log_smooth.of_le two_le_smooth).eventually (by simp)),
    hc.eventually exp_near_one] with M hm he
  refine ⟨hm.comp M (contDiffAt_const.mul contDiffAt_id),?_⟩
  rw [patch,chart,he,← mul_assoc,right_unit,one_mul]

theorem patch_mem (P : SU 3) (hx : Tangent X) :
    ∃ Q : SU 3, Q.val = patch P X := by
  have h := hx.path 1
  rw [one_smul] at h
  exact ⟨P * (⟨_,h⟩:SU 3),rfl⟩

theorem chart_step (P : SU 3) :
    ∀ᶠ X in 𝓝 (0:Mat 3), chart P (patch P X) = X ∧
      ((∃ Q : SU 3, Q.val = patch P X) ↔ Tangent X) := by
  have h : Tendsto (NormedSpace.exp : Mat 3 → Mat 3) (𝓝 0) (𝓝 1) := by
    simpa using exp_smooth.continuous.tendsto (0:Mat 3)
  filter_upwards [log_near_zero,h.eventually log_tangent] with X hx he
  refine ⟨by rw [chart,patch,← mul_assoc,left_unit,one_mul,hx],⟨?_,patch_mem _⟩⟩
  rintro ⟨Q,hQ⟩
  have hm : (P⁻¹*Q).val = NormedSpace.exp X := by
    change star P.val * Q.val = _
    rw [hQ,patch,← mul_assoc,left_unit,one_mul]
  rw [← hx]
  exact he (hm ▸ (P⁻¹ * Q).property)

theorem straighten (ht : 0 < t) (hp : stationary t P) :
    ∀ᶠ X in 𝓝 (0:Mat 3), chart P (patch P X) = X ∧
      ((∃ Q : SU 3, Q.val = patch P X) ↔ Tangent X) ∧
      ((∃ Q : SU 3, Q.val = patch P X ∧ stationary t Q) ↔ X ∈ rad t P) := by
  filter_upwards [chart_step P,patch_critical ht hp] with X h1 h2
  refine ⟨h1.1,h1.2,?_⟩
  constructor
  · rintro ⟨Q,hQ,hq⟩
    exact (h2 (h1.2.mp ⟨Q,hQ⟩) Q hQ).mp hq
  intro hx
  obtain ⟨Q,hQ⟩ := patch_mem P hx.1
  exact ⟨Q,hQ,(h2 hx.1 Q hQ).mpr hx⟩

theorem chart_right (ht : 0 < t) (hp : stationary t P) :
    ∀ᶠ M in 𝓝 P.val, ContDiffAt ℝ 2 (chart P) M ∧ patch P (chart P M) = M ∧
      ((∃ Q : SU 3, Q.val = M) ↔ Tangent (chart P M)) ∧
      ((∃ Q : SU 3, Q.val = M ∧ stationary t Q) ↔ chart P M ∈ rad t P) := by
  have hh : Tendsto (chart P) (𝓝 P.val) (𝓝 0) := by
    rw [← chart_identity P]
    exact (patch_chart P).self_of_nhds.1.continuousAt
  filter_upwards [patch_chart P,hh.eventually (straighten ht hp)] with M hm h
  rw [hm.2] at h
  exact ⟨hm.1,hm.2,h.2⟩
end
end HeatKernel.FirstFoot.Triangle
