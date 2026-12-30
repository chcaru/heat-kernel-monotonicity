/-
A local left inverse to the exponential orbit map in the ambient space.
-/
import PolarHeat.OrbitDifferential
import PolarHeat.SmoothInverse

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

variable [FiniteDimensional ℝ T]

theorem log_exists :
    ∃ (L : H → T) (r : ℝ), 0 < r ∧ ∀ v : T, ‖v‖ < r →
      L (M.point v) = v ∧ ContDiffAt ℝ ∞ L (M.point v) := by
  let D := fderiv ℝ M.point 0
  have hD (z : T) : D z = M.P z M.o := by
    unfold D
    rw [M.d_commuting (by simp),M.travel_zero]
    rfl
  have hi : Function.Injective D := by
    intro z w h
    rw [hD,hD] at h
    exact M.faithful h
  obtain ⟨proj,hproj⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let p := proj.toContinuousLinearMap
  have hd : HasFDerivAt (p ∘ M.point)
      ((ContinuousLinearEquiv.refl ℝ T) : T →L[ℝ] T) 0 := by
    have e : p.comp D = ((ContinuousLinearEquiv.refl ℝ T) : T →L[ℝ] T) :=
      ContinuousLinearMap.ext fun z => DFunLike.congr_fun hproj z
    rw [← e]
    exact p.hasFDerivAt.comp 0 (M.smooth_point.differentiable (by simp) 0).hasFDerivAt
  obtain ⟨g,hg⟩ := Geometry.inverse_exists
    (Eventually.of_forall fun _ => (p.contDiff.comp M.smooth_point).contDiffAt) hd
  refine ⟨g ∘ p,?_⟩
  have hc := (p.continuous.comp M.smooth_point.continuous).continuousAt (x := (0:T))
  simp only [← dist_zero_right,← Metric.mem_ball,← Metric.eventually_nhds_iff_ball]
  filter_upwards [hg.left,hc.eventually hg.regular] with z hz hs
  change ContDiffAt ℝ ∞ g (p (M.point z)) at hs
  exact ⟨hz,hs.comp (M.point z) p.contDiff.contDiffAt⟩

end SymmetricPair
end
end PolarHeat
