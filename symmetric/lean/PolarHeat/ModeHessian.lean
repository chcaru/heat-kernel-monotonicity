/-
Second spatial derivatives from two applications of the stable first-derivative bound.
-/
import PolarHeat.FrameChainRule

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable {R : Reflections E X} {p : X} {z : E} {K M : ℝ} {f g : C(X,ℝ)}

open Modes

namespace Patch
variable (P : R.Patch p z K)
include P
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

set_option maxHeartbeats 450000 in
theorem second_bound {W : Submodule ℝ C(X,ℝ)} (h : Stable E W) (hf : f ∈ W)
    (hm : 1 ≤ M) (hl : ∀ g ∈ W, ∀ x y, |g x - g y| ≤ M * ‖g‖ * dist x y) :
    ‖fderiv ℝ (fderiv ℝ (inChart E f p)) z‖ ≤ 2 * K^4 * M^2 * ‖f‖ := by
  have hk := zero_le_one.trans P.positive
  have hm' := zero_le_one.trans hm
  have hd := P.first (h.smooth _ hf) (by positivity : 0 ≤ M * ‖f‖) (hl _ hf)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let v := R.inverseFrame p z w
  have hw : w = R.generator p z v := P.invertible.inverse_apply_eq.mp rfl
  have hv : ‖v‖ ≤ K * ‖w‖ := ((R.inverseFrame p z).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right P.inverse (norm_nonneg _))
  obtain ⟨g,hg,he⟩ := R.stable_deriv p h hf v
  have hs : ‖g‖ ≤ K*(M*‖f‖)*(K*‖w‖) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    rw [he,Real.norm_eq_abs]
    exact (P.control _ _ (by positivity) (h.smooth _ hf) (hl _ hf) y _).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  have hg' := (P.first (h.smooth _ hg) (by positivity : 0 ≤ M * ‖g‖) (hl _ hg)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hm') (sq_nonneg _))
  have hc : ‖fderiv ℝ (R.generator p) z u v‖ ≤ K * ‖u‖ * (K * ‖w‖) := by
    refine ((fderiv ℝ (R.generator p) z u).le_opNorm v).trans ?_
    exact mul_le_mul (((fderiv ℝ (R.generator p) z).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right P.bound (norm_nonneg _))) hv (norm_nonneg _) (by positivity)
  have h₁ := (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hg' (norm_nonneg _))
  have h₂ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (inChart E f p) z)
    (fderiv ℝ (R.generator p) z u v)).trans (mul_le_mul hd hc (norm_nonneg _) (by positivity))
  change ‖second (inChart E f p) z u w‖ ≤ _
  have hx := P.chain (h.smooth _ hf) u v he
  rw [← hw] at hx
  rw [hx]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hm' hm) (norm_nonneg f)) (sq_nonneg K)
    |> fun a => mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ K * ‖u‖ * (K * ‖w‖)))) ?_
  exact le_of_eq (by ring)

end Patch
end Reflections

end
end PolarHeat.Riemann
