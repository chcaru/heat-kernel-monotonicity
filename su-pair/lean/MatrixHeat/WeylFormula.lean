/-
Weyl integration on SU(n) with normalized Haar measure.
The statement covers continuous functions invariant under unitary
similarity. Neither spectral completeness nor this formula is assumed.
-/
import MatrixHeat.Dense
import MatrixHeat.Integration

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {f q : SU n → ℂ} {ε : ℝ}

theorem near_diagonal (b : Fin n) (hf : Continuous f) (hq : Continuous q)
    (h : ∀ g, ‖q g - f g‖ ≤ ε) : ‖diagonalMean b q - diagonalMean b f‖ ≤ ε := by
  rw [diagonalMean,diagonalMean,← integral_sub (jacobian_int b hq) (jacobian_int b hf)]
  have hc : (∫ x, jacobian b x * ε ∂cube n) = ε := by
    rw [integral_mul_const,jacobian_mass,one_mul]
  refine le_trans ?_ hc.le
  apply norm_integral_le_of_norm_le ((cube_int (jacobian_cont b)).mul_const ε)
  filter_upwards with x
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (jacobian_nonneg b x)]
  exact mul_le_mul_of_nonneg_left (h _) (jacobian_nonneg _ _)

theorem near_haar (hn : 0 < n) (hf : Continuous f) (hq : Continuous q)
    (h : ∀ g, ‖q g - f g‖ ≤ ε) :
    ‖(∫ g, q g ∂haar hn) - (∫ g, f g ∂haar hn)‖ ≤ ε := by
  rw [← integral_sub (haar_integrable hn hq) (haar_integrable hn hf)]
  refine (norm_integral_le_of_norm_le (integrable_const ε) (Eventually.of_forall h)).trans ?_
  rw [integral_const,probReal_univ,one_smul]

theorem weyl (hn : 0 < n) (b : Fin n) (hf : Continuous f) (hi : Invariant f) :
    (∫ g, f g ∂haar hn) = diagonalMean b f := by
  by_contra h
  let d := dist (∫ g, f g ∂haar hn) (diagonalMean b f)
  have hd : 0 < d := dist_pos.mpr h
  obtain ⟨G,hg,he⟩ := dense hn hf hi (show 0 < d/3 by positivity)
  have hc : Continuous (fun g : SU n => G g.val) := hg.smooth.continuous.comp continuous_subtype_val
  have h1 := near_haar hn hf hc he
  have h2 := near_diagonal b hf hc he
  rw [hg.integrate b,← dist_eq_norm,dist_comm] at h1
  rw [← dist_eq_norm] at h2
  have hh : d ≤ d/3 + d/3 := (dist_triangle _ _ _).trans (add_le_add h1 h2)
  linarith

theorem weyl_real (hn : 0 < n) (b : Fin n) {f : SU n → ℝ} (hf : Continuous f)
    (hi : ClassFunction f) :
    (∫ g, f g ∂haar hn) = ∫ x, jacobian b x * f (groupPoint b x) ∂cube n := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  have h : Invariant (fun g => (f g:ℂ)) :=
    fun g h U e => congrArg Complex.ofReal (hi g h U e)
  have hc : Continuous (fun g => (f g:ℂ)) := Complex.continuous_ofReal.comp hf
  rw [weyl hn b hc h,diagonalMean]
  simp only [Complex.ofReal_mul]

end
end HeatKernel.FirstFoot.MatrixHeat
