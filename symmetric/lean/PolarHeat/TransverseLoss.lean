/-
Strict loss under doubling away from the flat at a free axis.
-/
import PolarHeat.JacobiFrame
import PolarHeat.Transverse

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame
variable {v : V}

namespace JacobiFrame

omit [Fintype ι] in
lemma regular_of_free (h : Free R v) : Regular R v := by
  intro i
  have h' : sin (π * ⟪(R i).a,v⟫) ≠ 0 := h i
  have hz : π * ⟪(R i).a,v⟫ ≠ 0 := fun e => h' (by rw [e,sin_zero])
  rw [sinc_of_ne_zero hz]
  exact div_ne_zero h' hz

lemma strict_half {u : ℝ} (h : sin u ≠ 0) :
    sinc (2*u)^2 < sinc u ^ 2 := by
  have hz : u ≠ 0 := fun e => h (by rw [e,sin_zero])
  have he : sinc (2*u) = sinc u * cos u := by
    rw [sinc_of_ne_zero (mul_ne_zero two_ne_zero hz),sinc_of_ne_zero hz,sin_two_mul]
    field_simp
  rw [he,mul_pow]
  exact mul_lt_of_lt_one_right (sq_pos_of_ne_zero (by rw [sinc_of_ne_zero hz]
                                                      exact div_ne_zero h hz))
    (by linarith [sin_sq_add_cos_sq u,sq_pos_of_ne_zero h])

theorem transverse (J : JacobiFrame R) (h : Free R v) :
    ∃ c > (0:ℝ), ∀ w : J.E,
      c * ‖w - J.axis.toLinearMap.range.starProjection w‖^2 ≤
        J.form v w - J.form (v+v) w := by
  have hu : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i,
      c ≤ sinc (π * ⟪(R i).a,v⟫)^2 - sinc (2*(π * ⟪(R i).a,v⟫))^2 := by
    rw [Filter.eventually_all]
    exact fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (sub_pos.mpr (strict_half (u := π * ⟪(R i).a,v⟫) (h i))))
  obtain ⟨c,hc,hu⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and hu).exists
  refine ⟨c,hc,fun w => ?_⟩
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection w J.axis.toLinearMap.range
  rw [Submodule.starProjection_orthogonal_val,J.resolve] at he
  rw [← add_left_cancel he,mul_sum,form,form,add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [inner_add_right,show π * (⟪(R i).a,v⟫ + ⟪(R i).a,v⟫) =
    2 * (π * ⟪(R i).a,v⟫) by ring,← sub_mul]
  exact mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)

end JacobiFrame
end
end PolarHeat
