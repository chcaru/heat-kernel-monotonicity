/-
Sine orthogonality on the half circle, with integer frequencies
of both signs. The zero mode cancels in the difference.
-/
import FirstFoot.IntegerLaw
import FirstFoot.FoldIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Finset Real Filter MeasureTheory
open scoped Topology Interval

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sine

def wave (j : ℤ) (θ : ℝ) := sin (j*θ)

def integrate (f : ℝ → ℝ) := ∫ θ in Set.Ioo 0 π, f θ

theorem orth_cos (j : ℤ) :
    integrate (fun θ => cos (j*θ)) = if j = 0 then π else 0 := by
  rw [integrate,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le pi_pos.le]
  split
  next hj => simp [hj]
  next hj =>
    have hn : (j:ℝ) ≠ 0 := by exact_mod_cast hj
    rw [intervalIntegral.integral_comp_mul_left cos hn,integral_cos,sin_int_mul_pi]
    simp

theorem integrable (j : ℤ) : IntegrableOn (wave j) (Set.Ioo 0 π) := by
  have hc : Continuous (wave j) := by unfold wave; fun_prop
  exact (hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

theorem orth (i j : ℤ) :
    integrate (fun θ => wave i θ * wave j θ) =
      (π/2)*((if i = j then 1 else 0)-(if i = -j then 1 else 0)) := by
  have hc (m : ℤ) : IntegrableOn (fun θ => cos (m*θ)) (Set.Ioo 0 π) := by
    have h : Continuous (fun θ => cos (m*θ)) := by fun_prop
    exact (h.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have he : 2*integrate (fun θ => wave i θ * wave j θ) =
      integrate (fun θ => cos ((↑(i-j:ℤ):ℝ)*θ)) -
        integrate (fun θ => cos ((↑(i+j:ℤ):ℝ)*θ)) := by
    unfold integrate
    rw [← integral_const_mul,← integral_sub (hc _) (hc _)]
    congr 1
    funext θ
    rw [wave,wave,← mul_assoc,two_mul_sin_mul_sin,Int.cast_sub,Int.cast_add,sub_mul,add_mul]
  simp only [orth_cos,sub_eq_zero,add_eq_zero_iff_eq_neg] at he
  split_ifs at * <;> linarith

end Sine

end
end HeatKernel.FirstFoot
