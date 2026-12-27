/-
Place the uniform scalar budget and block charge on the same reflected layer.
-/
import FirstFoot.LayerSpacing

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open Layers BlockCost

variable {n h i k : ℕ} {edge : ℕ} (m : Motion n edge) {T x : ℝ} {g : ℤ → ℝ}
variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (ht : 0 < T)
include hh ht

variable (hg : Field signedBose (m.X T) (correction g))
include hg

theorem layer_scalar (hk : k < h) :
    charge (nu n k) (z n (m.X T) k) *
      (∑ i ∈ range (k+1), m.residual T g (k-i)*weight (z n (m.X T) k) i) ≤ 1 := by
  have hG : smallGap h (m.X T) ≤ spacing (m.X T) (mirror n k) := by
    unfold smallGap mirror
    apply m.spacing_right hh ht <;> (try simp only [Set.mem_Icc]) <;> omega
  have he := m.scalar ht hg hh (s := h-k) (by omega) (by omega) hG
  rw [show h-(h-k)=k by omega,← nu_eq hh hk] at he
  exact he

theorem layer_charge (hk : k < h) :
    let Z := z n (m.X T) k
    Pressure.loss (excess n (m.X T) k)*(4*Z/(1-Z)^2) ≤
      mass n (m.residual T g) (k+1)*charge (nu n k) Z := by
  rw [mass,next_mirror hk hh]
  exact m.block_charge (inner hh hk) ht hg

theorem layer_mass (hk : k < h) : 0 ≤ mass n (m.residual T g) (k+1) := by
  rw [mass,next_mirror hk hh]
  have hb := inner hh hk
  exact (m.signs ht hg).upper _ _ hb.center hb.order

end Motion

end
end HeatKernel.FirstFoot
