/-
Every distance-preserving interval in the group has a common
eigenbasis and linear angles. Establish this below distance pi
and then continue by short intervals with overlapping halves.
-/
import SmallRanks.Increment
import SmallRanks.Midconvex
import SmallRanks.Width

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians MetricHeat
variable {n d : ℕ} {u : Vec n} {B : Fin d → Mat n}
    {h : Axes B} {R D : ℝ} {γ : ℝ → SU n} {U : unitary (Mat n)}

theorem Straight.continuation (hg : Straight h γ R) (hn : 0 < n)
    (h0 : 0 < D) (hD : D ≤ R) (hd : D < π) (hc : cost (generator u) = 1)
    (he : portion γ U D = point (D • u)) :
    ∀ r ∈ Set.Icc 0 R, portion γ U r = point (r • u) := by
  let P := fun r : ℝ => portion γ U r = point (r • u)
  have hp : IsClosed {r | P r} := by
    have hh : Continuous (portion γ U) := (MatrixHeat.turn (star U)).continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp (continuous_const.mul hg.cont))
    exact isClosed_eq hh (point_cont.comp (continuous_id.smul continuous_const))
  have hz : P 0 := by unfold P; rw [portion_zero,zero_smul,point_zero]
  have hi : ∀ r ∈ Set.Icc 0 D, P r :=
    fill_interval hp hz he (fun r s hr hrs hs => hg.half hn hc hr hrs
      (hs.trans hD) (by linarith))
  apply propagate h0 hi
  intro s hs hsr ha hb
  apply hg.extend hn (r := s-D) (by linarith) (by linarith) hsr (by linarith) ha
  rw [show (s-D+s)/2=s-D/2 by ring]
  exact hb

theorem Straight.velocity (hg : Straight h γ R) (hn : 0 < n) (hR : 0 < R) :
    ∃ U : unitary (Mat n), ∃ u : Vec n, ∑ i, u i = 0 ∧ cost (generator u) = 1 ∧
      ∀ r ∈ Set.Icc 0 R, portion γ U r = point (r • u) := by
  let D := min R (π/2)
  have hp : 0 < D := lt_min hR (by positivity)
  have hD : D ≤ R := min_le_left _ _
  have hd : D < π := (min_le_right _ _).trans_lt (half_lt_self pi_pos)
  obtain ⟨v,⟨hz,U,he⟩,_,hc,_⟩ := CommonRay.intrinsic hn h (γ 0) (γ D)
  rw [hg.dist _ _ le_rfl hp.le hD,sub_zero] at hc
  let u := D⁻¹ • v
  have hu : cost (generator u) = 1 := by
    rw [show generator u = generator (D⁻¹ • v) from rfl,cost_smul,← hc,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]
  refine ⟨U,u,sum_smul_zero hz _,hu,hg.continuation hn hp hD hd hu ?_⟩
  unfold u
  rw [smul_inv_smul₀ hp.ne']
  exact (view_eq U _).mpr he

theorem Straight.shape (hg : Straight h γ R) (hn : 0 < n) (hR : 0 < R) :
    ∃ U : unitary (Mat n), ∃ v : Vec n, ∑ i, v i = 0 ∧ Width v ∧
      cost (generator v) = R^2 ∧ point v ≠ 1 ∧
      ∀ r ∈ Set.Icc 0 R, portion γ U r = point ((r/R) • v) := by
  letI := h.space.toPseudoMetricSpace
  obtain ⟨U,u,hu,hc,he⟩ := hg.velocity hn hR
  let v := R • u
  have hv : cost (generator v) = R^2 := (cost_smul u R).trans (by rw [hc,mul_one])
  have hz := sum_smul_zero hu R
  have hm := he R ⟨hR.le,le_rfl⟩
  have hh := hg.dist 0 R le_rfl hR.le le_rfl
  rw [sub_zero] at hh
  have hw := forced_width (h := h) hn U hm hz ((congrArg (· ^ 2) hh).trans hv.symm)
  refine ⟨U,v,hz,hw,hv,?_,?_⟩
  · intro h1
    have hl := view_injective U ((hm.trans h1).trans (view_one U).symm)
    have hx := inv_mul_eq_one.mp hl
    rw [hx] at hh
    exact hR.ne (dist_self _ |>.symm.trans hh)
  intro r hr
  rw [he r hr]
  unfold v
  rw [smul_smul,div_mul_cancel₀ _ hR.ne']

end
end HeatKernel.FirstFoot.SmallRanks
