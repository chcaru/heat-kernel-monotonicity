/-
Peak powers test the sign of the Weyl density. Integration over
all permuted cubes is a finite sum without change of variables.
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

theorem rho_perm (b : Fin n) (ht : 0 < t) (hu : ∑ i, u i = 0) (p : Equiv.Perm (Fin n)) :
    rho b t (u ∘ p) = rho b t u := by
  have hf : ClassFunction (density (n := n) t) :=
    density_conjugate (by have := b.isLt; omega) ht
  have hs := congrArg (fun z : ℂ => ‖z‖) (sign_square p)
  simp only [norm_mul,norm_one] at hs
  rw [rho,rho,class_perm b hf hu,delta_perm,norm_mul,mul_pow,pow_two,hs,one_mul]

theorem sym_sample (b : Fin n) (ht : 0 < t) {G : Mat n → ℂ} {P : Vec n → ℝ}
    (hp : Continuous P) (he : ∀ v, ∑ i, v i = 0 →
      G (point v) = sym (fun u => (P u:ℂ)) v) :
    sample b t G =
      (((∫ x, rho b t x * P x ∂symCube b) / (n.factorial:ℝ):ℝ):ℂ) := by
  have hc : Continuous (fun x => rho b t x * P x) := (rho_cont b ht).mul hp
  have hi (p : Equiv.Perm (Fin n)) (_ : p ∈ univ) :
      Integrable (fun x => rho b t (frame b p x) * P (frame b p x)) (cube n) :=
    cube_int (hc.comp (frame_cont b p))
  rw [sym_integral b hc,← integral_finsetSum _ hi,Complex.ofReal_div,
    Complex.ofReal_natCast,← integral_complex_ofReal,sample]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [he _ (chart_sum b x),sym,Complex.ofReal_sum,frame,
    rho_perm b ht (chart_sum b x),Complex.ofReal_mul,mul_sum]

theorem peak_test (b : Fin n) (ht : 0 < t) (v : Vec n) (k : ℕ) :
    0 ≤ ∫ x, rho b t x * (peak v x)^k ∂symCube b := by
  have hn : 0 < n := by have := b.isLt; omega
  have hp : Waves (fun u => ((peak v u ^ k:ℝ):ℂ)) := by
    simp only [Complex.ofReal_pow]
    exact (peak_waves v).pow k
  obtain ⟨G,hG,he⟩ := hp.symmetrize hn
  have hg (g : SU n) : 0 ≤ (G g.val).re := by
    obtain ⟨y,hy,U,hu⟩ := coordinates g.property
    rw [hG.cyclic.class_eq U hu,he y hy,sym,Complex.re_sum]
    exact sum_nonneg fun p _ => pow_nonneg (peak_nonneg _ _) _
  have hs := hG.nonneg b hg ht
  rw [sym_sample b ht ((peak_cont v).pow k) he,Complex.ofReal_re] at hs
  have hf : 0 < (n.factorial:ℝ) := by positivity
  rwa [le_div_iff₀ hf,zero_mul] at hs

end
end HeatKernel.FirstFoot.MatrixHeat
