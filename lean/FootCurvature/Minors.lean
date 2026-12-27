/-
Adjusted common columns have constant pivots. A minor of size d
has polynomial degree at most d-1 at the first exponential scale.
-/
import FootCurvature.Initial

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Sharp

variable {v : ℝ}

theorem pivot_response (σ : ℕ) (hv : 0 < v) (hv' : v < 1) (r k : ℕ) :
    Lead (1-v) r (fun t x => adjusted σ t (v*t+x) r k) (fun _ => pivot r k)
      (amplitude σ r) := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    cases r with
    | zero =>
      simpa only [adjusted,amplitude,pow_zero,mul_one] using zero_lead σ k hv hv'
    | succ r =>
      have hp := (ih r (by omega) (k-1)).up.smul k
      rw [forward,mul_zero] at hp
      have he : Lead (1-v) r (fun t x => -(r:ℝ)*adjusted σ t (v*t+x) (r-1) k)
          (fun _ => -(r:ℝ)*pivot (r-1) k) 0 := by
        cases r with
        | zero => simpa using Lead.constant (1-v) 0 (fun _ => 0)
        | succ r =>
          simpa only [Nat.add_sub_cancel,mul_zero] using
            (ih r (by omega) k).up.smul (-(↑(r+1:ℕ):ℝ))
      have hd := (ih r (by omega) (k+1)).add he
      rw [backward,neg_mul,add_neg_cancel,add_zero] at hd
      have hh := hp.add (hd.times.smul (-2))
      rw [mul_zero,add_zero,zero_add,show -2*amplitude σ r = amplitude σ (r+1) by
        unfold amplitude; rw [pow_succ]; ring] at hh
      convert hh using 1
      funext t x
      simp only [adjusted_succ,Pi.add_apply,Pi.smul_apply,lowering,LinearMap.coe_mk,
        AddHom.coe_mk,act,smul_eq_mul]
      ring

theorem minor_response (σ : ℕ) (hv : 0 < v) (hv' : v < 1) {m : ℕ} (w : Orders (m+1)) :
    Lead (1-v) m (fun t x => minorAt w (common (m+1) σ) t (v*t+x))
      (fun _ => Terminal.profile w) (amplitude σ m * traceTerm w) := by
  induction m with
  | zero =>
    have hh := pivot_response σ hv hv' 0 (w 0)
    simp only [common_expand,profile_expand,traceTerm,Fin.sum_univ_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.val_zero,pow_zero,one_mul]
    simpa only [minorAt,Terminal.profile,det,Matrix.det_isEmpty,mul_one] using hh
  | succ m ih =>
    have h (j : Fin (m+1+1)) :=
      ((pivot_response σ hv hv' (m+1) (w j)).smul ((-1:ℝ)^j.val)).mul
        (ih (w ∘ j.succAbove)).up (sub_pos.mpr hv') tendsto_const_nhds tendsto_const_nhds
    have he := Lead.sum univ h
    simp only [mul_zero,add_zero] at he
    simp only [common_expand (m := m+1),profile_expand (m := m+1),traceTerm,mul_sum]
    convert he using 1
    exact sum_congr rfl fun _ _ => by ring

end
end HeatKernel.FirstFoot.FootCurvature
