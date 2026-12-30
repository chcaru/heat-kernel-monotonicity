/-
Pass a relative derivative estimate through normalization and both controlled residuals.
-/
import PolarHeat.GaussianSandwich

open Filter
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

open Real
namespace Gradient

variable {K D M H U V t L B C R E : ℝ}

set_option maxHeartbeats 400000 in
lemma preliminary (ht : 0 < t) (hs : t ≤ 1/2) (he : 0 ≤ E) (hu : 0 ≤ U)
    (hm : 0 < M) (hp : 0 ≤ C) (hb : |L| ≤ B)
    (ha : |U-K*M| ≤ t*U+t*E)
    (hd : |V-(M*D+H*K)| ≤ t*U+t*E)
    (hc : |V+L*U/t| ≤ C*U+E) :
    M * |D + L*K/t| ≤ (C+2+B)*(U+E) + |H*K| := by
  have hl : |L*(U-K*M)/t| ≤ B*(U+E) := by
    rw [abs_div,abs_of_pos ht,abs_mul,div_le_iff₀ ht]
    refine (mul_le_mul hb ha (abs_nonneg _) ((abs_nonneg _).trans hb)).trans_eq ?_
    ring
  rw [← abs_of_pos hm,← abs_mul]
  have hi := mul_le_mul_of_nonneg_right hs (add_nonneg hu he)
  have h₁ := abs_le.mp hd
  have h₂ := abs_le.mp hc
  have h₃ := abs_le.mp hl
  have h₄ := abs_le.mp (le_refl |H*K|)
  rw [abs_le]
  have h₅ : M * (D + L*K/t) =
      (V+L*U/t) - (V-(M*D+H*K)) - H*K - L*(U-K*M)/t := by ring
  rw [h₅]
  constructor <;> linarith [mul_nonneg hp he]

def constant (M H C B : ℝ) := (2*(C+2+B)*(M+1) + |H|)/M

lemma uniform (ht : 0 < t) (hs : t ≤ 1/2) (he : 0 ≤ E) (hu : 0 ≤ U)
    (hm : 0 < M) (hp : 0 ≤ C) (hb : |L| ≤ B) (hk : 0 ≤ K)
    (ha : |U-K*M| ≤ t*U+t*E)
    (hd : |V-(M*D+H*K)| ≤ t*U+t*E)
    (hc : |V+L*U/t| ≤ C*U+E) :
    |D + L*K/t| ≤ constant M H C B * (K+E) := by
  have h₁ := preliminary ht hs he hu hm hp hb ha hd hc
  have h₂ : U+E ≤ 2*(M+1)*(K+E) := by
    linarith [le_trans (le_abs_self _) ha,mul_le_mul_of_nonneg_right hs (add_nonneg hu he),
      mul_nonneg hm.le he]
  have h₃ : 0 ≤ B := (abs_nonneg _).trans hb
  rw [constant,div_mul_eq_mul_div,le_div_iff₀' hm]
  refine h₁.trans ?_
  rw [abs_mul,abs_of_nonneg hk]
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C+2+B),
    mul_nonneg (abs_nonneg H) he]

end Gradient
end
end PolarHeat.Riemann
