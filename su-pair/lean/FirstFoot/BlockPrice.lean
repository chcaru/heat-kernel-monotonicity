/-
The lower bound for a reflected block and the charge used in the circle comparison.
-/
import FirstFoot.BlockWork
import FirstFoot.GapPrice

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

theorem multiplicity_pos (i j : ℕ) : 0 < multiplicity i j := by
  unfold multiplicity
  split <;> norm_num

namespace Motion

variable {n i j : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {g : ℤ → ℝ}

theorem inner_pressure (i j : ℕ) (ht : 0 < T) :
    pressure (spacing (m.X T) j) -
      pressure (spacing (m.X T) j + skewGap i j (m.X T)) ≤ 1/8 := by
  have hn := m.degree
  rw [skewGap,add_sub_cancel]
  exact m.local_pressure (h := (n-2)/2) (by omega) ht j i

theorem block_price (hb : InnerBlock n i j) (ht : 0 < T)
    (hg : Field signedBose (m.X T) (correction g)) :
    let z := exp (-(spacing (m.X T) j))
    √(z*(1+2*z))/(√(multiplicity i j)*(1-z)^2)*Pressure.loss (skewGap i j (m.X T)) ≤
      ∑ k ∈ Ico i j, m.residual T g k :=
  Pressure.price ((m.row T ht).spacing_pos _) (m.skew_nonneg hb ht)
    (m.inner_pressure i j ht) (m.impulse_nonneg hb.center ht)
    (m.impulse_residual hb.center ht hg) (multiplicity_pos _ _) (m.block_work hb ht)

theorem block_charge (hb : InnerBlock n i j) (ht : 0 < T)
    (hg : Field signedBose (m.X T) (correction g)) :
    let z := exp (-(spacing (m.X T) j))
    Pressure.loss (skewGap i j (m.X T))*(4*z/(1-z)^2) ≤
      (∑ k ∈ Ico i j, m.residual T g k)*BlockCost.charge (multiplicity i j) z := by
  have hu := m.impulse_nonneg hb.center ht
  have hh := m.impulse_residual hb.center ht hg
  have hs := (m.row T ht).spacing_pos j
  exact Pressure.ratio_charge (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos hs))
    ((div_nonneg hu (by norm_num : (0:ℝ) ≤ 2)).trans hh) (multiplicity_pos i j)
    (Pressure.price_sq hs (m.skew_nonneg hb ht) (m.inner_pressure i j ht)
      hu hh (multiplicity_pos i j) (m.block_work hb ht))

end Motion

end
end HeatKernel.FirstFoot
