/-
The ordinary weight comparison on the larger strip.
-/
import FirstFoot.OuterPair

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h i j : ℕ} {edge : ℕ} (m : Motion n edge) {T x : ℝ} {g : ℤ → ℝ} {K : ℝ → ℝ}
    (ht : 0 < T)
include ht

variable (hl : m.X T 0+m.X T (↑(n-1:ℕ)) ≤ 2*(x+T))
include hl

theorem outer_compare (hq : Circular T K) (hij : i < j) (hcut : i+j+1 ≤ n)
    (hmid : 2*x ≤ m.X T i + m.X T j) :
    K (m.X T j-x) ≤ K (m.X T i-x) := by
  have hs := m.sites ht
  have h₀ := hs.le (i := 0) (j := i) (by omega) (by omega)
  have h₁ := hs.le (i := j) (j := n) (by omega) (by omega)
  have h₂ := hs.le (i := j) (j := n-i-1) (by omega) (by omega)
  have h₃ := hs.fold i (n-i-1) (by omega) (by omega)
  have hp := hs.period
  simp only [Nat.cast_zero] at h₀ h₃ hp
  exact hq.compare (hs.le hij.le (by omega)) (by linarith only [h₀,h₁,hp])
    (by linarith only [h₂,h₃,hl]) hmid

theorem outer_order (hq : Circular T K)
    (hm : 2*x ≤ m.X T 0+m.X T (↑(n-2:ℕ))) :
    WeightOrder n (fun i : ℕ => K (m.X T i - x)) := by
  constructor
  · intro i j h hi
    refine m.outer_compare ht hl hq hi h.le ?_
    exact hm.trans ((m.outer_lower ht (i := i) (j := j-1) (by omega) (by omega)).trans
      (add_le_add le_rfl ((m.row T ht).strict.monotone (by omega))))
  · intro i j h hi
    exact m.outer_compare ht hl hq hi (by omega) (hm.trans (m.outer_lower ht h hi.le))

theorem extended_weighted (hg : Field signedBose (m.X T) (correction g))
    (hq : RatioKernel T K) (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (hx : x ≤ m.X T h) :
    0 ≤ ∑ i ∈ range n, K (m.X T i-x)*m.residual T g i := by
  rcases le_total (2*x) (m.X T 0+m.X T (↑(n-2:ℕ))) with hm|hm
  · exact dot_nonneg (m.signs ht hg) (m.outer_order ht hl hq.toCircular hm)
  exact m.layer_result hh ht hg hq hx (by linarith only [hm,m.outer_right ht])
    (m.outer_left ht hh hx)

end Motion

end
end HeatKernel.FirstFoot
