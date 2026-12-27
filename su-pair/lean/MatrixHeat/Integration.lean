/-
The spectral test functions have the same means on the compact
group and the weighted torus. A nonzero eigenvalue forces both means
to vanish. A harmonic mode is constant on the group.
-/
import MatrixHeat.Harmonic
import MatrixHeat.Orthogonality

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

def jacobian (b : Fin n) (x : Vec n) : ℝ := ‖delta (chart b x)‖^2 / n.factorial

def diagonalMean (b : Fin n) (f : SU n → ℂ) : ℂ :=
  ∫ x, (jacobian b x:ℂ) * f (groupPoint b x) ∂cube n

theorem jacobian_nonneg (b : Fin n) (x : Vec n) : 0 ≤ jacobian b x :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem jacobian_cont (b : Fin n) : Continuous (jacobian b) :=
  ((den_waves.cont.comp (chart_cont b)).norm.pow 2).div_const _

theorem jacobian_mass (b : Fin n) : (∫ x, jacobian b x ∂cube n) = 1 := by
  unfold jacobian
  rw [integral_div,delta_mass,div_self]
  exact_mod_cast Nat.factorial_ne_zero n

theorem jacobian_int (b : Fin n) {f : SU n → ℂ} (hf : Continuous f) :
    Integrable (fun x => (jacobian b x:ℂ) * f (groupPoint b x)) (cube n) :=
  cube_int ((Complex.continuous_ofReal.comp (jacobian_cont b)).mul (hf.comp (groupPoint_cont b)))

theorem diagonalMean_const (b : Fin n) (c : ℂ) : diagonalMean b (fun _ => c) = c := by
  rw [diagonalMean,integral_mul_const,integral_complex_ofReal,jacobian_mass,
    Complex.ofReal_one,one_mul]

theorem diagonalMean_mode (hn : 0 < n) (b : Fin n) {m : Fin n → ℤ} (hm : casimir m ≠ 0) :
    diagonalMean b (fun g => chi hn m g.val) = 0 := by
  apply (starRingEnd ℂ).injective
  have he := delta_pair b m
  have hs (p : Equiv.Perm (Fin n)) : casimir (m ∘ p) ≠ 0 := by
    rwa [Torus.casimir_permute]
  simp only [delta_zero b (hs _),mul_zero,sum_const_zero] at he
  rw [diagonalMean,← integral_conj,map_zero]
  have hz : (0:ℂ) = (∫ x, delta (chart b x) * conj (alternant m (chart b x)) ∂cube n) /
      n.factorial := by rw [he,zero_div]
  rw [hz,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  change conj ((jacobian b x:ℂ) * chi hn m (point (chart b x))) = _
  rw [jacobian,map_mul,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← chi_clear hn m (chart_sum b x),map_mul]
  ring

theorem haar_mode (hn : 0 < n) (b : Fin n) (m : Fin n → ℤ) :
    (∫ g : SU n, chi hn m g.val ∂haar hn) =
      diagonalMean b (fun g => chi hn m g.val) := by
  have hf := chi_real_smooth hn m
  by_cases hm : casimir m = 0
  · have hz (g : SU n) : laplace b (chi hn m) g.val = 0 := by rw [chi_eigen,hm]; simp
    have he := harmonic_constant hn b hf hz
    simp only [he,integral_const,probReal_univ,one_smul,diagonalMean_const]
  rw [diagonalMean_mode hn b hm]
  have h := mean_laplace hn b hf
  simp only [chi_eigen,integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hm))

theorem Test.integrate {hn : 0 < n} (b : Fin n) {G : Mat n → ℂ} (h : Test hn G) :
    (∫ g : SU n, G g.val ∂haar hn) = diagonalMean b (fun g => G g.val) := by
  induction h with
  | zero => simp [diagonalMean_const]
  | mode m => exact haar_mode hn b m
  | add hg hh h1 h2 =>
    have hc : Continuous (fun g : SU n => g.val) := continuous_subtype_val
    have hG := hg.smooth.continuous.comp hc
    have hH := hh.smooth.continuous.comp hc
    rw [integral_add,h1,h2]
    · simp only [diagonalMean,mul_add]
      rw [integral_add]
      · exact jacobian_int b hG
      · exact jacobian_int b hH
    · exact haar_integrable hn hG
    · exact haar_integrable hn hH
  | scale c _ h1 =>
    rw [integral_const_mul,h1]
    simp only [diagonalMean,mul_left_comm _ c,integral_const_mul]

end
end HeatKernel.FirstFoot.MatrixHeat
