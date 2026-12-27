/-
A traceless lift realizing the intrinsic distance automatically has
width at most one turn. This includes endpoints on the cut locus.
-/
import SmallRanks.Basis

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians MetricHeat
variable {n d : ℕ} {u : Vec n} {B : Fin d → Mat n} {h : Axes B} {a b : SU n}

theorem exact_cost (h : Axes B) (U : unitary (Mat n))
    (he : view U (a⁻¹*b) = point u) (hz : ∑ i, u i = 0) (hw : Width u) :
    h.space.dist a b ^ 2 = cost (generator u) := by
  have ht : Geometric.Tangent (generator u) := ⟨skew _,traceless.mpr hz⟩
  have hc : cost (MatrixHeat.turn U (generator u)) = cost (generator u) := cost_conj U _
  rw [← hc]
  refine (CommonRay.arc_midpoint h a b (turn_tangent U ht)
    (CommonRay.turn_minimizing U hz hw) ((cost_nonneg u).trans_eq hc.symm) ?_).1
  change NormedSpace.exp ((U:Mat n) * generator u * star (U:Mat n)) = _
  rw [Turns.exp_conj]
  exact from_view U _ he

theorem forced_width (hn : 0 < n) (U : unitary (Mat n))
    (he : view U (a⁻¹*b) = point u) (hz : ∑ i, u i = 0)
    (hc : h.space.dist a b ^ 2 = cost (generator u)) : Width u := by
  obtain ⟨v,hv⟩ := CommonRay.short_shift hz
  have hs : point (Lattice.move u v) = point u := by
    unfold point
    congr 1
    exact funext fun i => Turns.same_phase.mpr ⟨v i,rfl⟩
  have hm := exact_cost h U (he.trans hs.symm) hv.1 (CommonRay.has_width hn hv)
  have hf : Radial.normSq (Lattice.move u v) = Radial.normSq u := by
    apply mul_left_cancel₀ (show (2*π)^2 ≠ 0 by positivity)
    unfold Radial.normSq
    rw [← square_cost,← square_cost,← hc,← hm]
  apply CommonRay.has_width hn
  refine ⟨hz,fun k hk => ?_⟩
  have hl : ∑ i, v i = 0 := by
    have hh := hv.1
    simp only [Lattice.move,sum_add_distrib,hz,zero_add,← Int.cast_sum] at hh
    exact_mod_cast hh
  have ht := hv.2 (k-v) (by simp [sum_sub_distrib,hk,hl])
  have hh : (fun j => Lattice.move u v j + ((k-v) j:ℝ)) =
      fun j => u j + (k j:ℝ) := by
    funext j
    simp [Lattice.move]
  rwa [hf,hh] at ht

end
end HeatKernel.FirstFoot.SmallRanks
