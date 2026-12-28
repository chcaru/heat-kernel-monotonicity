/-
Second derivative of the radial trace at the zero-Hessian time.
-/
import ClassicalGroups.TipTrace

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


theorem trace_jet {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f 0 = 0) (a b : ℝ) :
    iteratedDeriv 2 (fun r => (f r + r * deriv f r) + a*(curvature r * f r) + b*g r) 0 =
      (3+a)*iteratedDeriv 2 f 0 + b*iteratedDeriv 2 g 0 := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hf' := (contDiff_infty.mp hf 2).contDiffAt (x := 0)
  have hg' := (contDiff_infty.mp hg 2).contDiffAt (x := 0)
  have hd' := (contDiff_infty.mp hd 2).contDiffAt (x := 0)
  have hc := curvature_analytic.contDiffAt (n := ((2:ℕ) : WithTop ℕ∞))
  have hh : iteratedDeriv 2 (fun r => r*deriv f r) 0 = 2*iteratedDeriv 2 f 0 := by
    change iteratedDeriv 2 (fun r => id r*deriv f r) 0 = _
    rw [iteratedDeriv_fun_mul (by fun_prop) hd']
    norm_num [sum_range_succ,Nat.choose,iteratedDeriv_id,iteratedDeriv_succ]
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add hf' (by fun_prop),hh,
    iteratedDeriv_const_mul _ (hc.mul hf'),iteratedDeriv_const_mul _ hg',
    iteratedDeriv_fun_mul hc hf']
  norm_num [sum_range_succ,Nat.choose,h,curv_deriv]
  ring

namespace Family

variable (F : Family n)

theorem A_tip_second (i a b : Fin n) :
    iteratedDeriv 2 (fun r => F.A a b (tip i r)) 0 = F.ha a b i i := by
  simpa only [zero_add,tip,ha] using D2_line (F.A_smooth a b) 0 (column i)

theorem trace_value (h : Triple i j k) (hz : F.A i j 0 = 0) :
    iteratedDeriv 2 (fun r => F.trace (tip i r)) 0 =
      (2*(n:ℝ)+1)*F.ha i j i i + n*(n-2:ℝ)*F.ha i j k k := by
  simp only [F.trace_tip h]
  rw [trace_jet (f := F.X i j) (g := F.Y i j k)
    (F.ray_A _ _ _) (F.ray_A _ _ _) (by simp [X,tip,hz])]
  unfold X Y
  rw [F.A_tip_second,F.A_tip_second]
  have he : F.ha j k i i = F.ha k j i i := by rw [ha,ha,funext (F.A_swap h.jk)]
  rw [he,F.ha_cross h]
  ring

end Family
end
end HeatKernel.FirstFoot.Branches
