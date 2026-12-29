/-
The derivative of half squared distance in the first variable is minus the initial momentum.
-/
import PolarHeat.LocalDistance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


def obs (x y : X) (z : E) := dist ((chartAt E x).symm z) y ^ 2 / 2

omit [InnerProductSpace ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma obs_formula (x : X) {y : X} (hy : y ∈ (chartAt E x).source) :
    obs x y = halfSquare (E := E) x ∘ (fun z => (z,chartAt E x y)) := by
  funext z
  simp only [obs,Function.comp_apply,halfSquare,(chartAt E x).left_inv hy]

lemma obs_smooth (x : X) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (obs x y) (chartAt E x x) := by
  have ht : Tendsto (fun y => (chartAt E x x,chartAt E x y))
      (𝓝 x) (𝓝 (chartAt E x x,chartAt E x x)) :=
    tendsto_const_nhds.prodMk_nhds ((chartAt E x).continuousAt (mem_chart_source E x))
  filter_upwards [ht.eventually (halfSquare_smooth x),
    (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hs hy
  rw [obs_formula x hy]
  exact hs.comp (f := fun z : E => (z,chartAt E x y)) (chartAt E x x) (contDiffAt_id.prodMk contDiffAt_const)


omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem halfSquare_first (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∀ᶠ p in 𝓝 (chartAt E x x,chartAt E x x), ∀ w : E,
      fderiv ℝ (halfSquare x) p (w,0) = -chartForm x p.1 (L p).2 w := by
  filter_upwards [H.cost_deriv,H.endpoints_eq,
    (local_minimal H).fderiv (𝕜 := ℝ)] with p hd he h w
  have h₁ := congrArg Prod.fst he
  change (L p).1 = p.1 at h₁
  rw [h,hd]
  simp only [map_zero,zero_sub,Geometry.momentum,h₁]

lemma obs_deriv (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∀ᶠ z in 𝓝 (chartAt E x x), ∀ w : E,
      fderiv ℝ (obs x ((chartAt E x).symm z)) (chartAt E x x) w =
        -chartForm x (chartAt E x x) (L (chartAt E x x,z)).2 w := by
  let a := chartAt E x x
  have ht : Tendsto (fun z : E => (a,z)) (𝓝 a) (𝓝 (a,a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (halfSquare_smooth x),ht.eventually (halfSquare_first H)]
    with z hs hd w
  have hh : HasFDerivAt (fun y : E => (y,z))
      (ContinuousLinearMap.inl ℝ E E) a :=
    (hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const _ _)
  have hu := ((hs.differentiableAt (by simp)).hasFDerivAt.comp a hh).fderiv
  exact (DFunLike.congr_fun hu w).trans (hd w)

end
end PolarHeat.Riemann
