/-
Joint continuity for Gaussian columns, all minors and their derivative sums.
-/
import FirstFoot.ParaPropagate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n σ : ℕ} {f : Heat n}

theorem column_joint (σ r k : ℕ) (y : ℝ) :
    Joint (fun t x => column σ y t x r k) := by
  intro t ht x
  induction r generalizing k with
  | zero => exact (moment_deriv σ k y ht x).continuousAt
  | succ r ih =>
    simp only [column,act]
    exact ((continuousAt_const.mul (ih (k-1))).sub
      ((continuousAt_const.mul continuousAt_fst).mul (ih (k+1)))).add
        (continuousAt_snd.mul (ih k))

theorem minor_joint (hf : Columns f σ) (w : Orders n) :
    Joint (fun t x => minor (f.p t x) w) := by
  intro t ht x
  simp only [minor,det,Matrix.det_apply']
  refine tendsto_finsetSum univ fun a _ => Tendsto.const_mul _ (tendsto_finsetProd univ ?_)
  intro j _
  obtain ⟨y,r,hj⟩ := hf j
  simp only [Matrix.of_apply,Function.comp_apply,hj]
  exact column_joint σ r _ y t ht x

def JointBank (F : ℝ → ℝ → Orders n → ℝ) :=
  ∀ w, Joint (fun t x => F t x w)

theorem JointBank.step {F : ℝ → ℝ → Orders n → ℝ} (h : JointBank F) (r : ℕ) :
    JointBank (fun t x => Wronskians.step r (F t x)) := by
  intro w t ht x
  exact tendsto_finsetSum univ fun i _ => h (Wronskians.shift r w i) t ht x

theorem joint_eval (hf : Columns f σ) : Joint f.eval := minor_joint hf _

theorem joint_slope (hf : Columns f σ) :
    Joint (fun t x => (f.wr.P t x).b) :=
  (show JointBank (fun t x => minor (f.p t x)) from minor_joint hf).step 1 _

theorem joint_curve (hf : Columns f σ) :
    Joint (fun t x => (f.wr.P t x).c) :=
  ((show JointBank (fun t x => minor (f.p t x)) from minor_joint hf).step 1).step 1 _

theorem joint_time (hf : Columns f σ) :
    Joint (fun t x => (f.wr.K t x).a) := by
  intro t ht x
  exact ((show JointBank (fun t x => minor (f.p t x)) from minor_joint hf).step 2
    (consecutive n) t ht x).neg

end Parabolic

end
end HeatKernel.FirstFoot
