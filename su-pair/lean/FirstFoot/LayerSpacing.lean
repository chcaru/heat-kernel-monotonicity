/-
Distances from the successive layers dominate the linearized distance.
-/
import FirstFoot.LayerRow
import FirstFoot.BlockPrice

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open Layers BlockCost

variable {n h i k : ℕ} {edge : ℕ} (m : Motion n edge) {T x : ℝ} {g : ℤ → ℝ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T)
include hh ht

theorem layer_spacing (hi : i ≤ k) (hk : k < h) :
    spacing (m.X T) (mirror n k) ≤ spacing (m.X T) (mirror n i) := by
  have hr := m.spacing_right hh ht
  unfold mirror
  apply hr <;> (try simp only [Set.mem_Icc]) <;> omega

theorem layer_distance (hi : i ≤ k) (hk : k < h) (x : ℝ) :
    let R := right n (m.X T) x
    R k+↑(k-i:ℕ)*(R k-R (k+1)) ≤ R i := by
  let R := right n (m.X T) x
  change R k+↑(k-i:ℕ)*(R k-R (k+1)) ≤ R i
  have hc : ∑ _l ∈ Ico i k, (R k-R (k+1)) ≤
      ∑ l ∈ Ico i k, (R l-R (l+1)) := by
    refine sum_le_sum fun l hl => ?_
    obtain ⟨_,hl⟩ := mem_Ico.mp hl
    dsimp only [R]
    rw [step hh hk,step hh (hl.trans hk)]
    exact m.layer_spacing hh ht hl.le hk
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul] at hc
  have he := sum_Ico_sub R hi
  rw [sum_sub_distrib] at hc he
  linarith only [hc,he]

end Motion

end
end HeatKernel.FirstFoot
