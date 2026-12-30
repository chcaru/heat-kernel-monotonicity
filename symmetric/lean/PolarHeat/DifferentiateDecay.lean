/-
Preservation of a uniform short-time Gaussian rate under differentiation, including at a nonsmooth distance function.
-/
import PolarHeat.UniformChartCost

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type} [MetricSpace Y]
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable [ProperSpace E] [CompactSpace Y]

theorem Decay.differentiate (h : Decay U D K) (g : Growth U K) (ho : IsOpen U)
    (hc : ContinuousOn (Function.uncurry D) (Set.univ ×ˢ U)) :
    Decay U D (Stencil.next K) := by
  intro P hP hS ε hε
  let δ := ε/4
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨Q,r,M,hQ,hU,hr,hc⟩ := costs ho hc hP hS hd
  obtain ⟨j,hj⟩ := exists_nat_gt (M/δ)
  let n := j+1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hm : M < (n+1:ℕ)*δ := ((div_lt_iff₀ hd).mp hj).trans
    (mul_lt_mul_of_pos_right (by exact_mod_cast (by unfold n;omega : j < n+1)) hd)
  obtain ⟨m,C,hC,hg⟩ := g.polynomial (n+1) Q hQ hU
  let i : Fin (n+1) := ⟨1,by omega⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,(tends hd n).eventually (gt_mem_nhds hr),
    h Q hQ hU δ hd,slack hd (factor_nonneg i) hm C m] with t ht he hb hs y p hp
  obtain ⟨hM,ha,hu⟩ := hc y p hp
  have he' : span n (step δ t) < r := he
  have hq := closedBall_subset_closedBall (x := p) he'.le
  rw [show ε = 4*δ by unfold δ;ring]
  apply hs _ hM
  have ht' := ht.1
  refine slope_bound hn (exp_pos _) (fun z hz =>
    (g.smooth t ht' y).contDiffAt (ho.mem_nhds (hU (ha (hq hz))))) ?_ ?_ (by positivity)
  · intro z hz
    exact (hb y z (ha (hq hz))).trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hu z (hq hz)]) (by positivity)))
  intro z hz
  exact (le_div_iff₀' (by positivity : 0 < t^m)).mpr (hg _ ht y z (ha (hq hz)))
end Stencil
end
end PolarHeat.Geometry
