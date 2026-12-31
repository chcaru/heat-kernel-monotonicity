/-
A coordinate system formed by differences of squared distances to nearby points.
-/
import PolarHeat.CenteredAnchors

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun y : X => TangentSpace 𝓘(ℝ,E) y)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : X => TangentSpace 𝓘(ℝ,E) y)]

open Geometry

theorem differences (x : X) {S : Set X} (hS : S ∈ 𝓝 x) :
    ∃ (y : Fin (Module.finrank ℝ E) → X)
      (L : (Fin (Module.finrank ℝ E) → ℝ) → E),
      (∀ i, y i ∈ S) ∧
      ContDiffAt ℝ ∞ L (fun i => obs x (y i) (chartAt E x x) - obs x x (chartAt E x x)) ∧
      ∀ᶠ z in 𝓝 (chartAt E x x), L (fun i => obs x (y i) z - obs x x z) = z := by
  let a := chartAt E x x
  let b := Module.finBasis ℝ E
  let J := Fin (Module.finrank ℝ E)
  choose y hy hs t ht hd using fun i : J => choose_obs x hS (b i)
  obtain ⟨ha,h₀⟩ := zero_observation (F := E) x
  let P := fun z : E => fun i : J => obs x (y i) z - obs x x z
  let D : E →L[ℝ] J → ℝ :=
    ContinuousLinearMap.pi (fun i => fderiv ℝ (obs x (y i)) a)
  have hp : ContDiffAt ℝ ∞ P a := contDiffAt_pi.mpr (fun i => (hs i).sub ha)
  have hD : HasFDerivAt P D a :=
    hasFDerivAt_pi.mpr fun i => by
      simpa using! (((hs i).differentiableAt (by simp)).hasFDerivAt.sub h₀)
  have hpos := positive_chart ((chartAt E x).map_source (mem_chart_source E x))
  have hi : Function.Injective D.toLinearMap := by
    intro u v huv
    have hh : ((chartForm x a).flip u).toLinearMap = ((chartForm x a).flip v).toLinearMap := by
      apply b.ext
      intro i
      have he : fderiv ℝ (obs x (y i)) a u = fderiv ℝ (obs x (y i)) a v :=
        congrFun huv i
      rw [hd,hd] at he
      exact mul_left_cancel₀ (ht i).ne' (neg_injective he)
    by_contra hne
    have he : chartForm x a (u-v) u = chartForm x a (u-v) v :=
      DFunLike.congr_fun hh (u-v)
    have ht' := hpos.pos _ (sub_ne_zero.mpr hne)
    change 0 < chartForm x a (u-v) (u-v) at ht'
    rw [map_sub,he,sub_self] at ht'
    exact lt_irrefl _ ht'
  let A := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hi b.equivFun.finrank_eq).toContinuousLinearEquiv
  have heq : HasFDerivAt P (A : E →L[ℝ] (J → ℝ)) a := hD
  let e := hp.toOpenPartialHomeomorph P heq (by simp)
  have ha : a ∈ e.source := hp.mem_toOpenPartialHomeomorph_source heq _
  refine ⟨y,e.symm,hy,hp.to_localInverse heq (by simp),?_⟩
  filter_upwards [e.open_source.mem_nhds ha] with z hz
  exact e.left_inv hz

end ProductMetric

end
end PolarHeat.Riemann
