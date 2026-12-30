/-
Compute the differential of the orbit map on commuting translations and on stabilizer directions.
-/
import PolarHeat.MatrixTravel
import PolarHeat.IsotropyBracket

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem smooth_point : ContDiff ℝ ∞ M.point :=
  (MatrixFlow.smooth.comp M.P.contDiff).clm_apply contDiff_const

theorem point_line (v w : T) :
    HasDerivAt (fun t : ℝ => M.point (v + t • w)) (fderiv ℝ M.point v w) 0 := by
  have hc : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hd : HasFDerivAt M.point (fderiv ℝ M.point v) (v+(0:ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact (M.smooth_point.differentiable (by simp) v).hasFDerivAt
  exact hd.comp_hasDerivAt _ hc

theorem d_commuting (hc : Commute (M.P v) (M.P w)) :
    fderiv ℝ M.point v w = M.travel v (M.P w M.o) := by
  have ht := M.point_line v w
  have he : (fun t : ℝ => M.point (v+t • w)) =
      M.travel v ∘ (fun t => flow (M.P w) t M.o) := by
    ext t
    have hi : Commute (M.P v) (M.P (t • w)) := by rw [map_smul]; exact hc.smul_right t
    rw [M.point_add hi,point,M.travel_smul]
    rfl
  rw [he] at ht
  apply ht.unique
  have h' : HasDerivAt (fun t => flow (M.P w) t M.o) (M.P w M.o) 0 := by
    simpa using (init (M.P w)).clm_apply (hasDerivAt_const (0:ℝ) M.o)
  exact (M.travel v).hasFDerivAt.comp_hasDerivAt _ h'

theorem d_stabilizer (ha : A ∈ M.k) (v : T) :
    fderiv ℝ M.point v (M.ad A v) = A (M.point v) := by
  have hd : HasFDerivAt M.point (fderiv ℝ M.point v) (M.action (flow A 0) v) := by
    rw [start,M.action_one]
    exact (M.smooth_point.differentiable (by simp) v).hasFDerivAt
  have ht := hd.comp_hasDerivAt _ (M.d_action ha v)
  have he : M.point ∘ (fun t => M.action (flow A t) v) =
      (fun t => flow A t (M.point v)) := funext fun t => M.point_action (M.K_path ha t) v
  rw [he] at ht
  apply ht.unique
  simpa using (init A).clm_apply (hasDerivAt_const (0:ℝ) (M.point v))

end SymmetricPair
end
end PolarHeat
