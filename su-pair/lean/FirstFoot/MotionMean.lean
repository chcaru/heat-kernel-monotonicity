/-
The exact mean of positions on one fundamental period.
-/
import FirstFoot.LowerBarrier
import FirstFoot.LeftImpulse

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n edge : ℕ} (m : Motion n edge) {T : ℝ}

theorem total_speed (ht : 0 < T) :
    (∑ i ∈ range n, m.v T i) = n+2*m.turn.val := by
  have hz := m.u_total ht
  simp only [u,← m.initial,sum_sub_distrib] at hz
  have hn : (n:ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := m.degree; omega)
  rw [sub_eq_zero.mp hz]
  apply mul_left_cancel₀ hn
  rw [m.left_initial]
  ring

theorem total_position (ht : 0 < T) :
    (∑ i ∈ range n, m.X T i) = (n+2*m.turn.val)*T := by
  let S := fun t => ∑ i ∈ range n, m.X t i
  have hc : ContinuousOn S (Set.Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => (m.cont i).mono Set.Icc_subset_Ici_self
  have hd (t) (h : t ∈ Set.Ioo 0 T) :
      HasDerivAt S (∑ i ∈ range n,m.v t i) t :=
    HasDerivAt.fun_sum (u := range n) (A := fun i x => m.X x i)
      (A' := fun i => m.v t i) fun i _ => m.velocity i t h.1
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope S (fun t => ∑ i ∈ range n,m.v t i) ht hc hd
  have hz : S 0 = 0 := by simp only [S,m.zero,sum_const_zero]
  rw [m.total_speed hs.1,hz,sub_zero,sub_zero,eq_div_iff ht.ne'] at he
  exact he.symm

end Motion

end
end HeatKernel.FirstFoot
