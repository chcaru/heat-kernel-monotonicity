/-
Joint time-space derivatives of the infinite Gaussian sums.
-/
import FirstFoot.GaussBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

abbrev timeMap := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev spaceMap := ContinuousLinearMap.snd ℝ ℝ ℝ

def linear (u v : ℝ) := (-u) • timeMap + v • spaceMap

theorem linear_apply (u v : ℝ) (p : ℝ × ℝ) :
    linear u v p = -u*p.1 + v*p.2 := rfl

theorem linear_norm (u v : ℝ) :
    ‖linear u v‖ ≤ ‖u‖ * ‖timeMap‖ + ‖v‖ * ‖spaceMap‖ := by
  unfold linear
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,norm_neg,le_refl]

variable {t : ℝ} (σ k : ℕ) (y : ℝ)

theorem atom_deriv (j : ℤ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => atom σ k j y q.1 q.2)
      (linear (atom σ (k+2) j y p.1 p.2) (atom σ (k+1) j y p.1 p.2)) p := by
  have h₁ : HasFDerivAt Prod.fst timeMap p := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd spaceMap p := hasFDerivAt_snd
  refine ((((h₁.neg.mul_const ((j+y)^2)).add (h₂.const_mul (j+y))).exp).const_mul
    (wave σ j * (j+y)^k)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp [linear,atom,timeMap,spaceMap,pow_add]
  ring

theorem moment_deriv (ht : 0 < t) (x : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => moment σ k y q.1 q.2)
      (linear (moment σ (k+2) y t x) (moment σ (k+1) y t x)) (t,x) := by
  let R := |y|+|x|+1
  let a := t/2
  let S := Set.Ioi a ×ˢ Set.Ioo (-R) R
  have ha : 0 < a := half_pos ht
  have hy : |y| ≤ R := by unfold R; linarith [abs_nonneg x]
  have hs : (t,x) ∈ S := ⟨half_lt_self ht,abs_lt.mp (by unfold R; linarith [abs_nonneg y])⟩
  have hb := ((envelope_sum (k+2) a R).mul_right ‖timeMap‖).add
    ((envelope_sum (k+1) a R).mul_right ‖spaceMap‖)
  have hsum := (((atom_sum σ (k+2) y x ht).hasSum.neg).smul_const timeMap).add
    ((atom_sum σ (k+1) y x ht).hasSum.smul_const spaceMap)
  refine HasFDerivAt.congr_fderiv (hasFDerivAt_tsum_of_isPreconnected
    (f := fun j (q : ℝ × ℝ) => atom σ k j y q.1 q.2)
    (f' := fun j q => linear (atom σ (k+2) j y q.1 q.2) (atom σ (k+1) j y q.1 q.2))
    hb (isOpen_Ioi.prod isOpen_Ioo) (((convex_Ioi (𝕜 := ℝ) a).prod (convex_Ioo _ _)).isPreconnected)
    (fun j q _ => atom_deriv σ k y j q) ?_ hs (atom_sum σ k y x ht) hs) hsum.tsum_eq
  intro j q hq
  have he (r : ℕ) := estimate σ r j ha (Set.mem_Ioi.mp hq.1).le hy (abs_lt.mpr hq.2).le
  exact (linear_norm _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_right (he _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)))

end Gaussian

end
end HeatKernel.FirstFoot
