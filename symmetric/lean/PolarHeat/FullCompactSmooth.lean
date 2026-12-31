/-
Smoothness in both endpoints at fixed positive time, also across components.
-/
import PolarHeat.FullComponentBalance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ}

variable (D : FundamentalSolution E μ K) {t : ℝ}
include D

theorem regular (t : ℝ) (ht : 0 < t) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry (K t)) := by
  rintro ⟨z,x⟩
  obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at D.1 x
  rw [← e]
  obtain ⟨q,_,hq,he⟩ := d.inverse y
  by_cases hz : z ∈ Set.range p
  · obtain ⟨w,rfl⟩ := hz
    obtain ⟨j,_,hj,hf⟩ := d.inverse w
    have hi : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
        (fun v : X × X => (j v.1,q v.2)) (p w,p y) :=
      (hj.comp _ (f:=@Prod.fst X X) contMDiffAt_fst).prodMk
        (hq.comp _ (f:=@Prod.snd X X) contMDiffAt_snd)
    have hg := (k.smooth_endpoints t ht _).comp _ hi
    apply (contMDiffAt_const (c:=(mass μ p)⁻¹) |>.mul hg).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually hf,continuousAt_snd.eventually he] with v h₁ h₂
    have hu := d.inside D k ht (j v.1) (q v.2)
    change p (j v.1) = v.1 at h₁
    change p (q v.2) = v.2 at h₂
    rw [h₁,h₂] at hu
    exact hu
  apply ContMDiffAt.congr_of_eventuallyEq (f:=fun _ => (0:ℝ)) contMDiffAt_const
  filter_upwards [continuousAt_fst.eventually (d.away z hz),continuousAt_snd.eventually he] with v h₁ h₂
  have hu := d.outside D k ht h₁ (q v.2)
  change p (q v.2) = v.2 at h₂
  rw [h₂] at hu
  exact hu

end Components
end
end PolarHeat.Riemann
