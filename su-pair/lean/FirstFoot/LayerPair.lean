/-
A single comparison by the residual in its enclosing blocks.
-/
import FirstFoot.LayerCost

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open Layers BlockCost

variable {n h i k : ℕ} {edge : ℕ} (m : Motion n edge) {T x : ℝ} {g : ℤ → ℝ} {K : ℝ → ℝ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T)
variable (hg : Field signedBose (m.X T) (correction g)) (hq : RatioKernel T K)
    (hx : x ≤ m.X T h)
include hh ht hg hq hx

theorem layer_pair (hi : i < h)
    (hR : right n (m.X T) x i ≤ T) (hL : |x-m.X T i| ≤ T) :
    let A := fun k : ℕ => K (m.X T k-x)
    let b := m.residual T g
    pair n A b i ≤ ∑ k ∈ Ico i h,
      budget n A b k*charge (nu n k) (z n (m.X T) k)*weight (z n (m.X T) k) (k-i)*b i := by
  have hr := m.row T ht
  have hc : -(x-m.X T i) ≤ right n (m.X T) x i := by
    rw [neg_sub]
    exact sub_le_sub (hr.strict.monotone (by unfold mirror; omega)) le_rfl
  have hp := loss_cost (δ := excess n (m.X T)) (R := right n (m.X T) x)
    (Z := z n (m.X T)) (B := fun l => mass n (m.residual T g) (l+1)) (ν := nu n)
    hq hi hR hL hc (fun k hk => m.skew_nonneg (inner hh (mem_Ico.mp hk).2) ht)
    (sum_excess hh hi.le hx hr.strict)
    (fun k hk => row_range hh hr.toOrderedLift hx (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    (fun k hk => m.layer_distance hh ht (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 x)
    (by intro k hk; rw [step hh (mem_Ico.mp hk).2]; rfl)
    (fun k hk => m.layer_charge hh ht hg (mem_Ico.mp hk).2)
  rw [← neg_sub (m.X T i) x,hq.even] at hp
  have hv := mul_le_mul_of_nonneg_right hp (m.residual_nonneg ht hg (i := i) (by omega))
  rw [sum_mul] at hv
  exact hv

end Motion

end
end HeatKernel.FirstFoot
