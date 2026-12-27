/-
The heat operator on a class polynomial commutes with taking its
real part. Left translation gives the same eigenvalue at any pole.
-/
import MatrixHeat.Expectation
import MatrixHeat.Translation
import MatrixHeat.Finite

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Geometric

variable {n : ℕ} {f : SU n → ℝ} {F : Mat n → ℂ} {μ : ℝ}

theorem real_lift (hf : ContDiff ℝ 2 F) :
    MatrixHeat.Regular (fun g : SU n => (F g.val).re) :=
  ⟨_,Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hf),fun _ => rfl⟩

theorem real_second {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) :
    iteratedDeriv 2 (fun r => ((g r).re:ℂ)) 0 = ((iteratedDeriv 2 g 0).re:ℂ) := by
  have h1 := hg.differentiable (by norm_num)
  have h2 : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (hg.of_le (by norm_num))
  have he : deriv (fun r => ((g r).re:ℂ)) = fun r => ((deriv g r).re:ℂ) :=
    funext fun r => (re_deriv (h1 r).hasDerivAt).ofReal_comp.deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_succ,iteratedDeriv_one,he]
  exact (re_deriv (h2.differentiable_one 0).hasDerivAt).ofReal_comp.deriv

theorem real_laplace (b : Fin n) (hf : ContDiff ℝ 2 F) (g : SU n) :
    rate (canonical_frame b) (fun x : SU n => (F x.val).re) g = (laplace b F g.val).re := by
  rw [rate,Frame.operator,(canonical_frame b).laplace b hf,Complex.re_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (congrArg Complex.re
    (real_second (hf.comp (trajectory_smooth g.val (canonical n i))))).trans
      (Complex.ofReal_re _)

theorem real_class_mode (hn : 0 < n) (b : Fin n) (c : ℂ) (m : Fin n → ℤ) (a : SU n) :
    let f : SU n → ℝ := fun x => (c * chi hn m (a*x).val).re
    MatrixHeat.Regular f ∧
      ∀ x, rate (canonical_frame b) f x = -casimir m * f x := by
  have hf := chi_real_smooth hn m
  have hg : ContDiff ℝ 2 (fun M => c * chi hn m M) := contDiff_const.mul hf
  refine ⟨real_lift (hg.comp (contDiff_const.mul contDiff_id :
    ContDiff ℝ 2 (fun M : Mat n => a.val * M))),fun x => ?_⟩
  let H := fun (_ : ℝ) (g : SU n) => (c * chi hn m g.val).re
  change rate (canonical_frame b) (translate a H 0) x = _
  rw [rate_translate]
  unfold H
  rw [real_laplace b hg,laplace_mul b c hf,chi_eigen,mul_left_comm,neg_mul,
    Complex.neg_re,Complex.re_ofReal_mul,neg_mul]

end
end HeatKernel.FirstFoot.SmallRanks
