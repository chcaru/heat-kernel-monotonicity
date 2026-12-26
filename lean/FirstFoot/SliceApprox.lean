/-
Uniform two-lift asymptotics for the triangularly adjusted common rows.
-/
import FirstFoot.SliceJet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {v : ℝ → ℝ}

theorem adjusted_two (σ r k : ℕ) (hv : Tendsto v atTop (𝓝 1)) :
    Fast (fun t => adjusted σ t (v t*t) r k - (pivot r k + weight σ v t * jet t r k)) 0 := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    cases r with
    | zero =>
      simpa only [adjusted,jet,ladder,fall,mul_one] using common_two σ k hv
    | succ r =>
      have ha := (ih r (by omega) (k-1)).scale k
      have hb := (ih r (by omega) (k+1)).multiply.scale 2
      have hc := (ih (r-1) (by omega) k).multiply.scale (2*r)
      have hh := (ha.sub hb).add hc
      simp only [mul_zero,sub_zero,add_zero] at hh
      convert hh using 1
      funext t
      rw [adjusted_succ,pivot_step t r k,jet_step]
      simp only [Pi.add_apply,Pi.smul_apply,lowering,LinearMap.coe_mk,
        AddHom.coe_mk,act,smul_eq_mul]
      ring

theorem adjusted_cut (σ a b k : ℕ) (hv : Tendsto v atTop (𝓝 1)) :
    Fast (fun t => ladder (2*t) (fun r => adjusted σ t (v t*t) r k) b a -
      (ladder (2*t) (fun r => pivot r k) b a +
        weight σ v t * ladder (-(2*t)) (fall k) a b)) 0 := by
  induction b generalizing a with
  | zero => exact adjusted_two σ a k hv
  | succ b ih =>
    have hh := (ih (a+1)).add ((ih a).multiply.scale 2)
    rw [mul_zero,add_zero] at hh
    convert hh using 1
    funext t
    rw [ladder,ladder,show ladder (-(2*t)) (fall k) (a+1) b = _ from ladder.eq_2 _ _ _ _]
    ring

end SliceLimit

end
end HeatKernel.FirstFoot
