/-
Two consequences of integration by parts. The Laplacian has
mean zero and is symmetric for Haar probability. Pairing a function
with its conjugate produces the sum of squared derivatives.
-/
import MatrixHeat.Velocity

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {F G : Mat n → ℂ}

theorem mean_laplace (hn : 0 < n) (b : Fin n) (hf : ContDiff ℝ 2 F) :
    (∫ g : SU n, laplace b F g.val ∂haar hn) = 0 := by
  simp only [(canonical_frame b).laplace b hf]
  rw [integral_finsetSum]
  · exact sum_eq_zero fun i _ => integral_square hn hf (tangent_canonical n i)
  · exact fun _ _ => haar_integrable hn ((square_cont hf _).comp continuous_subtype_val)

theorem laplace_pair (hn : 0 < n) (b : Fin n) (hf : ContDiff ℝ 2 F) (hg : Continuous G)
    {K : Mat n → Mat n → ℂ} (hk : ∀ X, Continuous (K X))
    (h : ∀ X, Along X G (K X)) :
    (∫ g : SU n, laplace b F g.val * G g.val ∂haar hn) =
      -∑ i, ∫ g : SU n, diff F (canonical n i) g.val * K (canonical n i) g.val ∂haar hn := by
  simp only [(canonical_frame b).laplace b hf,sum_mul]
  rw [integral_finsetSum,← sum_neg_distrib]
  · exact sum_congr rfl fun i _ => parts hn hf (tangent_canonical n i) hg (hk _) (h _)
  · exact fun i _ => haar_integrable hn
      (((square_cont hf (canonical n i)).mul hg).comp continuous_subtype_val)

theorem green (hn : 0 < n) (b : Fin n) (hf : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 G) :
    (∫ g : SU n, laplace b F g.val * G g.val ∂haar hn) =
      ∫ g : SU n, F g.val * laplace b G g.val ∂haar hn := by
  simp_rw [mul_comm (F _)]
  rw [laplace_pair hn b hf hg.continuous (diff_cont hg) (along_diff hg),
    laplace_pair hn b hg hf.continuous (diff_cont hf) (along_diff hf)]
  simp only [mul_comm]

theorem energy (hn : 0 < n) (b : Fin n) (hf : ContDiff ℝ 2 F) :
    (∫ g : SU n, laplace b F g.val * conj (F g.val) ∂haar hn) =
      -((∑ i, ∫ g : SU n, ‖diff F (canonical n i) g.val‖^2 ∂haar hn : ℝ):ℂ) := by
  have hc : Continuous (fun M => conj (F M)) := continuous_star.comp hf.continuous
  have hd (X) : Continuous (fun M => conj (diff F X M)) :=
    continuous_star.comp (diff_cont hf X)
  rw [laplace_pair hn b hf hc hd (fun X => (along_diff hf X).conjugate)]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.ofReal_sum]

end
end HeatKernel.FirstFoot.MatrixHeat
