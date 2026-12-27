/-
Compute the torus mass and the integrals of the modes using
orthogonality of integer waves. Permutations of the staircase have
distinct determinant-one frequencies.
-/
import MatrixHeat.Symmetric

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem relative_stair (b : Fin n) {p q : Equiv.Perm (Fin n)}
    (he : relative b (staircase n ∘ p) = relative b (staircase n ∘ q)) : p = q := by
  have hs := congrArg (fun f : Fin n → ℤ => ∑ i, f i) he
  simp only [relative,sum_sub_distrib,Function.comp_apply,Equiv.sum_comp _ (staircase n),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_right_inj] at hs
  have hn : (n:ℤ) ≠ 0 := by have := b.isLt; omega
  have hb := mul_left_cancel₀ hn hs
  apply Equiv.ext
  intro i
  have hi := congrFun he i
  simp only [relative,Function.comp_apply,hb,sub_left_inj] at hi
  unfold staircase consecutive at hi
  omega

theorem delta_coeff (b : Fin n) (m : Fin n → ℤ) :
    (∫ x, delta (chart b x) * conj (wave m (chart b x)) ∂cube n) =
      ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p:ℤ):ℂ) *
        if relative b (staircase n ∘ p) = relative b m then 1 else 0 := by
  classical
  have hc : Continuous (fun x => conj (wave m (chart b x))) :=
    continuous_star.comp ((wave_cont m).comp (chart_cont b))
  simp only [delta,alternant_sum,sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,waves_integral]
  · intro p _
    exact cube_int (continuous_const.mul
      (((wave_cont (staircase n ∘ p)).comp (chart_cont b)).mul hc))

theorem delta_orthogonal (b : Fin n) (p : Equiv.Perm (Fin n)) :
    (∫ x, delta (chart b x) * conj (wave (staircase n ∘ p) (chart b x)) ∂cube n) =
      ((Equiv.Perm.sign p:ℤ):ℂ) := by
  rw [delta_coeff,sum_eq_single p]
  · simp
  · intro q _ h
    rw [if_neg (fun he => h (relative_stair b he)),mul_zero]
  · simp

theorem delta_zero (b : Fin n) {m : Fin n → ℤ} (hm : casimir m ≠ 0) :
    (∫ x, delta (chart b x) * conj (wave m (chart b x)) ∂cube n) = 0 := by
  rw [delta_coeff]
  refine sum_eq_zero fun p _ => ?_
  rw [if_neg,mul_zero]
  intro he
  apply hm
  rw [← Torus.casimir_relative b m,← he,Torus.casimir_relative,Torus.casimir_permute,
    casimir_trivial (by have := b.isLt; omega)]

theorem delta_pair (b : Fin n) (m : Fin n → ℤ) :
    (∫ x, delta (chart b x) * conj (alternant m (chart b x)) ∂cube n) =
      ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p:ℤ):ℂ) *
        ∫ x, delta (chart b x) * conj (wave (m ∘ p) (chart b x)) ∂cube n := by
  simp only [alternant_sum,map_sum,map_mul,map_intCast,mul_sum,mul_left_comm (delta _)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro p _
    exact cube_int (continuous_const.mul
      ((den_waves.cont.comp (chart_cont b)).mul
        (continuous_star.comp ((wave_cont (m ∘ p)).comp (chart_cont b)))))

theorem delta_mass (b : Fin n) :
    (∫ x, (‖delta (chart b x)‖^2:ℝ) ∂cube n) = n.factorial := by
  have he := delta_pair b (staircase n)
  simp only [delta_orthogonal,sign_square,sum_const,card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_natCast]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  exact he

end
end HeatKernel.FirstFoot.MatrixHeat
