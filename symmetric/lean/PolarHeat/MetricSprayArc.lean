/-
Each metric geodesic on a smooth Riemannian manifold is given locally by a spray trajectory in a centered chart.
-/
import PolarHeat.LocalSprayArc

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

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

open IntervalChart
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem spray_arc (h : Geodesic d γ) (c : ℝ) :
    ∃ r > (0:ℝ), ∃ f : ℝ → E × E, solves (chartForm (γ c)) f ∧
      ∀ t ∈ I, chartAt E (γ c) (γ (win c r t)) = (f t).1 := by
  let x := γ c
  obtain ⟨U,L,H⟩ := metric_normal (E:=E) x
  obtain ⟨V,ho,hx,hV⟩ := Join.detect (E:=E) x
  have hh := arc_near H (ho.mem_nhds hx)
  obtain ⟨A,B,hA,hxA,hB,hxB,hs⟩ := mem_nhds_prod_iff'.mp hh
  have hl : ∀ᶠ u in 𝓝 c, γ u ∈ V ∩ A ∩ B :=
    h.continuous.continuousAt.eventually
      (((ho.inter hA).inter hB).mem_nhds ⟨⟨hx,hxA⟩,hxB⟩)
  have ht := shrink (c:=c) (P:=fun _ u => γ u ∈ V ∩ A ∩ B)
    ((show ContinuousAt (@Prod.snd ℝ ℝ) (0,c) from continuousAt_snd).eventually hl)
  obtain ⟨r,hr,hp,hg⟩ := (eventually_mem_nhdsWithin.and (ht.and (h.windows c))).exists
  obtain ⟨f,hf,hn,hη,hm,e₀,e₁⟩ := hs (a:=(γ (win c r 0),γ (win c r 1)))
    ⟨(hp _ (by simp)).1.2,(hp _ (by simp)).2⟩
  have he := hV.segments hg hη (fun _ ht => (hp _ ht).1.1) hm e₀.symm e₁.symm
  refine ⟨r,hr,f,hf,fun t hu => ?_⟩
  exact (congrArg (chartAt E x) (he hu)).trans ((chartAt E x).right_inv (hn hu))

end Affine

end
end PolarHeat.Riemann
