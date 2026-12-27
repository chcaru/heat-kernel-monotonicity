/-
The common confluent block and every pure column vary smoothly in logarithmic time.
-/
import FirstFoot.MixedTime

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

theorem log_exp : Gaussian.Represents (fun _ s _ => exp s) := by
  let a : Coeff := fun j => if j = 0 then 1 else 0
  have h : Rapid a := by
    intro x
    refine (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable.congr fun j => ?_
    by_cases hj : j = 0 <;> simp [hj,stretch,a]
  have ht := times_exp (Tame.const h)
  let S : Series := ⟨_,_,ht,ht,fun j s => (Real.hasDerivAt_exp s).mul_const (a j)⟩
  refine ⟨S,fun σ s x => ?_⟩
  change exp s = Wronskians.value 0 (signed σ (exp s • a)) x
  rw [sign_scale,value_scale]
  simp [Wronskians.value,series_real,totalSum,stretch,signed,wave,a,mul_ite]

theorem log_column (r k : ℕ) (y : ℝ) :
    Gaussian.Represents (fun σ s x => exp (-(y*x))*pureColumn σ y (exp s) x r k) := by
  induction r generalizing k with
  | zero => exact log_moment k y
  | succ r ih =>
    have h := ((ih (k-1)).scale k).add ((log_exp.mul (ih (k+1))).scale (-2))
    convert h using 1
    funext σ s x
    simp [pureColumn,lowering,act]
    ring

theorem log_common {m : ℕ} (w : Orders m) :
    Gaussian.Represents (fun σ s x => minorAt w (common m σ) (exp s) x) := by
  induction m with
  | zero => simpa only [minorAt,det,Matrix.det_isEmpty] using Gaussian.Represents.one
  | succ m ih =>
    simp only [extend_common m,Gaussian.expand w (common_lower m _)]
    refine Gaussian.Represents.sum univ
      (fun j σ s x => (-1:ℝ)^j.val * pureColumn σ 0 (exp s) x m (w j) *
        minorAt (w ∘ j.succAbove) (common m σ) (exp s) x) fun j => ?_
    have hh := (log_column m (w j) 0).scale ((-1:ℝ)^j.val)
    simp only [zero_mul,neg_zero,exp_zero,one_mul] at hh
    exact hh.mul (ih _)

end Mixed

end
end HeatKernel.FirstFoot
