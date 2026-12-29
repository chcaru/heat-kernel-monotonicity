/-
The Jacobi metric records both the Euclidean scale and the actual dimensions of all root spaces.
-/
import PolarHeat.ShiftAction
import PolarHeat.JacobiLog
import PolarHeat.RadialOperator

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}


structure JacobiFrame (R : ι → Factor V) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  axis : V →ₗᵢ[ℝ] E
  root : ι → Submodule ℝ E
  rank : ∀ i, (finrank ℝ (root i) : ℝ) = (R i).m
  resolve : ∀ w : E, ‖w‖^2 = ‖axis.toLinearMap.range.starProjection w‖^2 +
    ∑ i, ‖(root i).starProjection w‖^2

namespace JacobiFrame
attribute [local instance] normed inner finite
variable (J : JacobiFrame R)

def Regular (R : ι → Factor V) (x : V) := ∀ i, sinc (π*⟪(R i).a,x⟫) ≠ 0

def form (x : V) (v : J.E) := ‖J.axis.toLinearMap.range.starProjection v‖^2 +
  ∑ i, (sinc (π*⟪(R i).a,x⟫))^2 * ‖(J.root i).starProjection v‖^2

lemma half_angle (u : ℝ) : sinc (2*u)^2 ≤ sinc u ^ 2 := by
  by_cases h : u = 0
  · rw [h,mul_zero]
  have he : sinc (2*u) = sinc u * cos u := by
    rw [sinc_of_ne_zero (mul_ne_zero two_ne_zero h),sinc_of_ne_zero h,sin_two_mul]
    field_simp
  rw [he,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (cos_sq_le_one _)

theorem double (x : V) (v : J.E) : J.form (x+x) (v+v) ≤ 4*J.form x v := by
  have h {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F) :
      ‖a+a‖^2 = 4*‖a‖^2 := by
    rw [← two_smul ℝ,norm_smul,Real.norm_of_nonneg two_pos.le]; ring
  rw [form,form,map_add,h,mul_add,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  rw [map_add,h,inner_add_right,show π*(⟪(R i).a,x⟫ + ⟪(R i).a,x⟫) =
    2*(π*⟪(R i).a,x⟫) by ring,mul_left_comm _ 4]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (half_angle _)
    (sq_nonneg _)) (by norm_num)


theorem lower (hx : Regular R x) : ∃ c : ℝ, 0 < c ∧ ∀ v : J.E, c*‖v‖^2 ≤ J.form x v := by
  have h : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, c ≤ sinc (π*⟪(R i).a,x⟫)^2 := by
    rw [Filter.eventually_all]
    exact fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (sq_pos_of_ne_zero (hx i)))
  obtain ⟨c,⟨hc,h₁⟩,hu⟩ := (((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))).and h).exists
  refine ⟨c,hc,fun v => ?_⟩
  rw [J.resolve,mul_add,mul_sum,form]
  exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) h₁)
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _))

end JacobiFrame
end
end PolarHeat
