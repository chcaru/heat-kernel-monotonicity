/-
The Riemannian Laplacian is nonpositive at local maxima of twice differentiable functions.
-/
import PolarHeat.IntrinsicLaplacian
import PolarHeat.Maximum

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

omit [FiniteDimensional ℝ E] in
lemma second_at_max {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) (v : E) :
    second f x v v ≤ 0 := by
  let γ := fun t : ℝ => x + t • v
  have hγ (t) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id' t).smul_const v).const_add x
  have he : γ 0 = x := by simp [γ]
  have hc : Tendsto γ (𝓝 0) (𝓝 x) := he ▸ (hγ 0).continuousAt.tendsto
  have hs := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0) he.symm).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  apply second_nonpos (f := f ∘ γ) (g := fun t => fderiv ℝ f (γ t) v)
  · filter_upwards [hc.eventually (h.eventually (by norm_num))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  · simpa only [second,Function.comp_apply,map_zero,add_zero] using! hd
  filter_upwards [hc.eventually hm] with t ht
  simpa only [Function.comp_apply,he] using! ht

theorem laplacian_nonpos {f : X → ℝ} {x : X} (h : Twice E f) (hm : IsLocalMax f x) :
    laplacian E f x ≤ 0 := by
  have hs := mem_chart_source E x
  have he := (chartAt E x).left_inv hs
  have hc := ((chartAt E x).symm.continuousAt ((chartAt E x).map_source hs)).tendsto
  rw [he] at hc
  have h' : IsLocalMax (inChart E f x) (chartAt E x x) := by
    filter_upwards [hc.eventually hm] with z hz
    simpa only [inChart,he] using! hz
  unfold laplacian
  refine Finset.sum_nonpos fun i _ => ?_
  simpa only [h'.fderiv_eq_zero,zero_apply,mul_zero,Finset.sum_const_zero,
    sub_zero] using second_at_max (h x) h' (frame E x i)

end
end PolarHeat.Riemann
