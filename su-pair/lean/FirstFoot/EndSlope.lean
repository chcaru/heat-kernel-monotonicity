/-
Limiting logarithmic derivatives at every tilt away from a tie in the basic period.
-/
import FirstFoot.EndOne

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {m r σ : ℕ} {l : ℤ} {v t y : ℝ}

def ratio (f : Heat m) (t x : ℝ) := f.slope t x / f.eval t x

theorem common_ratio (m σ : ℕ) (hm : 0 < m) (h : |v| < 1) :
    Tendsto (fun t => ratio (common m σ) t (v*t)) atTop (𝓝 0) := by
  cases m with
  | zero => omega
  | succ m =>
    have hs := common_limit σ h (top m (m+1))
    have hv := common_limit σ h (consecutive (m+1))
    have hh := hs.div hv (profile_pos _).ne'
    rw [profile_zero _ 0 (by rw [top_zero]),zero_div] at hh
    refine hh.congr fun t => ?_
    rw [ratio,slope_order,trace_eval]
    rfl

theorem one_ratio (m σ : ℕ) (h : |v| < 1) (hd : |v-2*(l+y)| < 1) (hy : (l:ℝ)+y ≠ 0) :
    Tendsto (fun t => ratio (bank m σ y 1) t (v*t)) atTop (𝓝 (l+y)) := by
  have hn : wave σ l ≠ 0 := abs_pos.mp (by rw [wave_abs]; norm_num)
  have hp : source σ l y m * profile (consecutive m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hy)) (profile_pos _).ne'
  have hh := (one_top σ h hd (Nat.le_succ m)).div (one_top σ h hd (le_refl m)) hp
  have he : source σ l y (m+1) * profile (consecutive m) =
      (l+y)*(source σ l y m * profile (consecutive m)) := by
    rw [source,source,pow_succ]
    ring
  rw [he,mul_div_cancel_right₀ _ hp] at hh
  refine hh.congr fun t => ?_
  simp only [Pi.div_apply,ratio,slope_order,value_order,mul_div_mul_left _ _ (exp_pos _).ne']

theorem mean_at {X : Jets.Path (m+r)} (h : Product X m r σ y) (ht : 0 < t) (x : ℝ) :
    ratio (bank m σ y r) t x = r*y+1 + ((X.tail ht).law x).mean := by
  obtain ⟨b,hb,he⟩ := (h.rays (τ := σ+1) (.inl rfl)).ordinary t ht
  simp only [canon_real,Complex.ofReal_re] at he
  have ha := ((((hasDerivAt_id' x).const_mul (r*y+1)).exp).const_mul b).fun_mul
    (radial_deriv (X.tail ht) 0 x)
  have hd := Jets.Spatial.same ((bank m σ y r).derivative ht x) ha he
  rw [ratio,hd,he]
  have hr := radial_pos (X.tail ht) 0 x
  field_simp

end Terminal

end
end HeatKernel.FirstFoot
