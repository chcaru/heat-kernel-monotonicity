/-
A finite tuple of squared distances has a smooth local inverse in any prescribed neighborhood.
-/
import PolarHeat.DistanceAnchors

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


theorem distance_coordinates (x : X) {S : Set X} (hS : S ∈ 𝓝 x) :
    ∃ (y : Fin (Module.finrank ℝ E) → X)
      (L : (Fin (Module.finrank ℝ E) → ℝ) → E),
      (∀ i, y i ∈ S) ∧
      ContDiffAt ℝ ∞ L (fun i => obs x (y i) (chartAt E x x)) ∧
      ∀ᶠ z in 𝓝 (chartAt E x x), L (fun i => obs x (y i) z) = z := by
  let a := chartAt E x x
  let b := Module.finBasis ℝ E
  let J := Fin (Module.finrank ℝ E)
  choose y hy hs t ht hd using fun i : J => choose_obs x hS (b i)
  let P := fun z : E => fun i : J => obs x (y i) z
  let D : E →L[ℝ] J → ℝ :=
    ContinuousLinearMap.pi (fun i => fderiv ℝ (obs x (y i)) a)
  have hp : ContDiffAt ℝ ∞ P a := contDiffAt_pi.mpr hs
  have hD : HasFDerivAt P D a :=
    hasFDerivAt_pi.mpr fun i => ((hs i).differentiableAt (by simp)).hasFDerivAt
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

end
end PolarHeat.Riemann
