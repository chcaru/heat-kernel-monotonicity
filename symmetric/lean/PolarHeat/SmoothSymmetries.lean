/-
Global point symmetries are jointly smooth and act transitively.
-/
import PolarHeat.SmoothPole
import PolarHeat.TestDistances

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


namespace Reflection

open Change Join
variable {e : X ≃ᵢ X} {a b : X}

variable (A : Reflections E X) [CompactSpace X]

theorem smooth :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun p : X × X => A.s p.1 p.2) := by
  rintro ⟨x,y⟩
  refine smooth_by_distance (joint A x y) ?_
  have ht : Tendsto (fun z => (y,A.s x z)) (𝓝 (A.s x y)) (𝓝 (y,y)) := by
    have hp := (A.s x).continuous.tendsto (A.s x y)
    rw [(A.point x).2.1] at hp
    exact tendsto_const_nhds.prodMk_nhds hp
  filter_upwards [ht.eventually (action_near (E := E) y)] with z hz
  let g := fun p : X × X => (p.2,A.s p.1 z)
  have hg : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ g (x,y) :=
    contMDiffAt_snd.prodMk ((fixed A z x).comp (x,y) contMDiffAt_fst)
  apply (hz.comp (x,y) hg).congr_of_eventuallyEq
  filter_upwards with p
  dsimp only [Function.comp_apply,g,actionCost]
  rw [← (A.s p.1).dist_eq (A.s _ _) z,(A.point _).2.1]

end Reflection

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem Symmetric.smooth_symmetries (h : Symmetric E X) :
    ∃ A : Reflections E X, ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : X × X => A.s p.1 p.2) := by
  haveI := h.compact
  haveI := h.manifold
  haveI := h.distance
  haveI := h.tensor
  obtain ⟨A⟩ := h.reflections
  exact ⟨A,Reflection.smooth A⟩

theorem Symmetric.transitive (h : Symmetric E X) (a b : X) :
    ∃ e : X ≃ᵢ X, e a = b := by
  haveI := h.compact
  obtain ⟨A⟩ := h.reflections
  obtain ⟨γ,hγ,h₀,h₁⟩ := A.joined a b
  refine ⟨A.s (γ (1/2)),?_⟩
  rw [← h₀,← h₁]
  exact A.metric.midpoint hγ

end
end PolarHeat.Riemann
