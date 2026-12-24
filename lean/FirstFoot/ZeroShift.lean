/-
The Laurent series has the required real multiplier. The other ray detects its zeros.
-/
import FirstFoot.ZeroTriangle

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {T : ℝ} (m r σ : ℕ) (ht : 0 < T) (y : ℝ)

def raw := (coefficients m r σ ht 0).f y

theorem raw_rapid : Rapid (raw m r σ ht y) :=
  (coefficients m r σ ht 0).bound.rapid _

theorem raw_real (x : ℝ) : value 0 (raw m r σ ht y) x =
    exp (-((r*y+1)*x))*(bank m σ y r).eval T x := by
  rw [coefficient_value _ _ _ ht 0,exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']
  rfl

def mult (m r σ : ℕ) (T y : ℝ) :=
  ((-1:ℝ)^σ)^(m+r) * exp (((m+r:ℕ)-2*(r*y+1))*T)

theorem value_period (x : ℝ) :
    value 0 (raw m r σ ht y) (x+2*T) =
      mult m r σ T y * exp ((m+r:ℕ)*x)*value 0 (raw m r σ ht y) x := by
  rw [raw_real,raw_real,columns_period (columns m r σ y) ht,mult,mul_pow,← exp_nat_mul]
  have hm : -((r*y+1)*(x+2*T)) + (↑(m+r:ℕ))*(x+T) =
      ((↑(m+r:ℕ))-2*(r*y+1))*T+↑(m+r:ℕ)*x+-((r*y+1)*x) := by ring
  rw [mul_assoc (((-1:ℝ)^σ)^(m+r)) (exp (↑(m+r:ℕ)*(x+T))),mul_left_comm _ (((-1:ℝ)^σ)^(m+r)),← mul_assoc (exp _),← exp_add,hm,
    exp_add,exp_add]
  ring

theorem multiplier : Multiplier (series 0 (raw m r σ ht y)) (m+r) T (mult m r σ T y) := by
  let F := series 0 (raw m r σ ht y)
  have hf : Differentiable ℂ F := entire (raw_rapid m r σ ht y) _
  let L (z : ℂ) := F (z+((2*T:ℝ):ℂ))
  let R (z : ℂ) := (mult m r σ T y:ℂ)*Complex.exp ((m+r:ℕ)*z)*F z
  suffices h : L = R from fun z => congrFun h z
  apply real_identity (by unfold L; fun_prop) (by unfold R; fun_prop)
  intro x
  unfold L R F
  rw [← Complex.ofReal_add,← value_cast (raw_rapid _ _ _ _ _),
    ← value_cast (raw_rapid _ _ _ _ _),value_period]
  push_cast
  rfl

theorem shifted_zero (x : ℝ) :
    series 0 (raw m r σ ht y) (pt x π) = 0 ↔ (bank m (σ+1) y r).eval T x = 0 := by
  rw [coefficient_value m r (σ+1) ht 0,coefficient_flip,← neg_one_smul ℝ,value_scale]
  have hv : series 0 (raw m r σ ht y) (pt x π) =
      (value 0 (twist (raw m r σ ht y)) x : ℂ) := by
    rw [value_cast (rapid_twist (raw_rapid _ _ _ _ _)),series_twist]
    rfl
  rw [hv,Complex.ofReal_eq_zero,mul_eq_zero,or_iff_right (exp_pos _).ne',
    neg_one_mul,neg_eq_zero]
  rfl

end ThetaRows

end
end HeatKernel.FirstFoot
