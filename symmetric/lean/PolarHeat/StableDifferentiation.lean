/-
Taking an infinitesimal isometry preserves each stable space and controls its sup norm.
-/
import PolarHeat.IsometryDifferentiation
import PolarHeat.ModeSpace
import PolarHeat.PairVelocity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable (R : Reflections E X) (p : X)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

open Modes

variable {f : C(X,ℝ)} {W : Submodule ℝ C(X,ℝ)}

theorem motion_deriv (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (x : X) (v : E) :
    HasDerivAt (fun t : ℝ => f (R.motion p (chartAt E p p + t • v) x))
      (R.slopes p f x v) 0 :=
  fixed_line ((contMDiffAt_iff_contDiffAt.mp ((hf _).comp _ (R.motion_smooth p x))).differentiableAt
    (by simp)) v

theorem stable_deriv (h : Stable E W) (hf : f ∈ W) (v : E) :
    ∃ g ∈ W, ∀ x : X, g x = R.slopes p f x v := by
  let L : C(X,ℝ) →ₗ[ℝ] X → ℝ := ContinuousMap.coeFnLinearMap ℝ
  let u (t : ℝ) := pull (R.motion p (chartAt E p p + t • v)) f
  have hm (t) : u t ∈ W := h.invariant _ _ hf
  let d (t : ℝ) := t⁻¹ • (u (0+t) - u 0)
  have hd (t) : d t ∈ W := W.smul_mem _ (W.sub_mem (hm _) (hm _))
  have ht : Tendsto (fun t => L (d t)) (𝓝[>] (0:ℝ)) (𝓝 fun x => R.slopes p f x v) :=
    tendsto_pi_nhds.mpr fun x => (R.motion_deriv p (h.smooth _ hf) x v).tendsto_slope_zero_right
  haveI := (Submodule.fg_iff_finiteDimensional _).mp h.finite
  obtain ⟨g,hg,he⟩ := (W.map L).closed_of_finiteDimensional.mem_of_tendsto ht
    (Eventually.of_forall fun t => Submodule.mem_map_of_mem (hd t))
  exact ⟨g,hg,congrFun he⟩

theorem stable_estimate : ∃ K : ℝ, 0 < K ∧ ∀ f : C(X,ℝ), ∀ B : ℝ, 0 ≤ B →
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f → (∀ x y, |f x - f y| ≤ B * dist x y) →
    ∀ x v, |R.slopes p f x v| ≤ K * B * ‖v‖ := by
  obtain ⟨K,hK,h⟩ := R.displacement p
  refine ⟨K,hK,fun f B hb hf hl x v => Bridge.derivative_bound (R.motion_deriv p hf x v) ?_⟩
  let a := chartAt E p p
  have ht : Tendsto (fun t : ℝ => a + t • v) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).smul_const v)
  filter_upwards [ht.eventually h,self_mem_nhdsWithin] with t h₁ hp
  rw [zero_smul,add_zero,R.stationary]
  refine (hl _ _).trans ((mul_le_mul_of_nonneg_left (h₁ x) hb).trans_eq ?_)
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (le_of_lt hp)]
  ring
end Reflections

end
end PolarHeat.Riemann
