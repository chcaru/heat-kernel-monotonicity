/-
Gaussian rescaling fixes the spatial period and preserves cyclic sign changes.
-/
import FirstFoot.ParaJoint

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n σ : ℕ} {K t : ℝ} {f : Heat n}

def rate (n K v : ℝ) := K - n*v^2/4

def gauge (f : Heat n) (K t v : ℝ) := exp (t*rate n K v) * f.eval t (t*v)

theorem gauge_joint (hf : Columns f σ) (K : ℝ) : Joint (gauge f K) := by
  intro t ht x
  unfold gauge rate
  refine ContinuousAt.mul (by fun_prop) ?_
  exact (joint_eval hf).along ht continuousAt_fst (continuousAt_fst.mul continuousAt_snd)

theorem gauge_shift (hf : Columns f σ) (ht : 0 < t) (v : ℝ) :
    gauge f K t (v+2) = ((-1:ℝ)^σ)^n * gauge f K t v := by
  unfold gauge
  rw [show t*(v+2) = t*v+2*t by ring,columns_period hf ht,mul_pow,← exp_nat_mul]
  have he : exp (t*rate n K (v+2))*exp (n*(t*v+t)) = exp (t*rate n K v) := by
    rw [← exp_add]
    congr 1
    unfold rate
    ring
  rw [← he]
  ring

theorem gauge_paired (hf : Columns f σ) (K : ℝ) (t : ℝ) (ht : 0 < t) :
    Paired (gauge f K t) := by
  intro x y
  rw [gauge_shift hf ht,gauge_shift hf ht,mul_mul_mul_comm,← mul_pow,← mul_pow]
  norm_num

theorem sign_pair (f : Heat n) (K t x y : ℝ) :
    gauge f K t x * gauge f K t y < 0 ↔ f.eval t (t*x) * f.eval t (t*y) < 0 := by
  unfold gauge
  rw [mul_mul_mul_comm,mul_neg_iff]
  have hh := mul_pos (exp_pos (t*rate n K x)) (exp_pos (t*rate n K y))
  simp [hh,hh.not_gt]

theorem gauge_frame [NeZero n] (ht : 0 < t) (K : ℝ) :
    Alternates n t (f.eval t) ↔ ∃ u : Fin n → ℝ, Frame (gauge f K t) u := by
  constructor
  · rintro ⟨x,hx,hh⟩
    let u (i : Fin n) := x i / t
    have he (j : ℕ) (hj : j ≤ n) : t*point u j = x j := by
      rcases hj.eq_or_lt with rfl|h
      · rw [point_end,mul_add,mul_comm t 2,hx]
        simp only [u,Fin.val_zero,mul_div_cancel₀ _ ht.ne']
      simp [point,h,u,mul_div_cancel₀ _ ht.ne']
    refine ⟨u,fun j hj => ?_⟩
    rw [mem_range] at hj
    rw [sign_pair,← mul_lt_mul_iff_right₀ ht,he j hj.le,he (j+1) hj]
    exact hh j hj
  rintro ⟨u,hu⟩
  refine ⟨fun j => t*point u j,by simp only [point_end,point_first]; ring,fun j hj => ?_⟩
  obtain ⟨ho,hp⟩ := hu j (mem_range.mpr hj)
  exact ⟨mul_lt_mul_of_pos_left ho ht,(sign_pair _ _ _ _ _).mp hp⟩

end Parabolic

end
end HeatKernel.FirstFoot
