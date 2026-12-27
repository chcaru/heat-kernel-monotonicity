/-
First and second right-translation derivatives in ambient
coordinates. The paths have velocity M X and acceleration M X².
-/
import MatrixHeat.Differentiation

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {F H G K : Mat n → ℂ} {X : Mat n}

def diff (F : Mat n → ℂ) (X M : Mat n) := fderiv ℝ F M (M * X)

theorem diff_cont (hf : ContDiff ℝ 2 F) (X : Mat n) : Continuous (diff F X) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply (continuous_id.mul continuous_const)

theorem along_diff (hf : ContDiff ℝ 2 F) (X : Mat n) :
    Along X F (diff F X) := by
  intro M t
  exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t
    (trajectory_deriv M X t)

theorem along_square (hf : ContDiff ℝ 2 F) (X : Mat n) :
    Along X (diff F X) (fun M => square F M X) := by
  intro M t
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have hv := trajectory_deriv M X t
  simp only [square_eq hf]
  exact ((hd _).hasFDerivAt.comp_hasDerivAt t hv).clm_apply (hv.mul_const X)

theorem Along.mul (hf : Along X F H) (hg : Along X G K) :
    Along X (fun M => F M * G M) (fun M => H M * G M + F M * K M) :=
  fun M t => (hf M t).mul (hg M t)

theorem Along.conjugate (hf : Along X F H) :
    Along X (fun M => conj (F M)) (fun M => conj (H M)) :=
  fun M t => (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf M t)

theorem integral_square (hn : 0 < n) (hf : ContDiff ℝ 2 F) (hx : Tangent X) :
    (∫ g : SU n, square F g.val X ∂haar hn) = 0 :=
  (along_square hf X).mean_zero hn hx (diff_cont hf X) (square_cont hf X)

theorem parts (hn : 0 < n) (hf : ContDiff ℝ 2 F) (hx : Tangent X)
    (hg : Continuous G) (hk : Continuous K) (h : Along X G K) :
    (∫ g : SU n, square F g.val X * G g.val ∂haar hn) =
      -(∫ g : SU n, diff F X g.val * K g.val ∂haar hn) := by
  have hh := ((along_square hf X).mul h).mean_zero hn hx ((diff_cont hf X).mul hg)
    (((square_cont hf X).mul hg).add ((diff_cont hf X).mul hk))
  rw [integral_add,add_eq_zero_iff_eq_neg] at hh
  · exact hh
  · exact haar_integrable hn (((square_cont hf X).mul hg).comp continuous_subtype_val)
  · exact haar_integrable hn (((diff_cont hf X).mul hk).comp continuous_subtype_val)

end
end HeatKernel.FirstFoot.MatrixHeat
