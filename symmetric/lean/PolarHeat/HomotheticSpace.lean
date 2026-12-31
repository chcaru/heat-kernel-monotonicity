/-
Realize every positive distance scale on a compact globally symmetric space, with the same point symmetries.
-/
import PolarHeat.HomotheticDistances
import PolarHeat.ScaledComparison

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

namespace Homothety

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {c : ℝ}

set_option maxHeartbeats 900000 in
theorem exists_space (s : Symmetric E X) (hc : 0 < c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace E Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)) (e : X ≃ₜ Y),
      Symmetric E Y ∧ Walk.Rescales e c := by
  haveI := s.manifold
  haveI := s.tensor
  haveI := s.distance
  haveI := s.connected
  have h := dist_scale (g:=g) hc
  refine Exists.intro X (Exists.intro (resized (g:=g) hc) ?_)
  refine Exists.intro (inferInstance : ChartedSpace E X) (Exists.intro (stretch (g:=g) hc) ?_)
  refine Exists.intro (Homeomorph.refl X) (And.intro ?_ ?_)
  case refine_2 =>
    exact @Walk.Rescales.mk X X _ (resized (g:=g) hc) (Homeomorph.refl X) _ hc h
  have cp := s.compact
  have cn := s.connected
  have mn := s.manifold
  have sy := s.symmetries
  let plain := fun f : X ≃ᵢ X => f.toEquiv
  have df := fun f : X ≃ᵢ X => f.dist_eq
  have sm := smooth (g:=g) hc
  have rg := regular (g:=g) hc
  letI := stretch (g:=g) hc
  haveI := rg
  have ag := pathMetric_agrees E X
  letI := pathMetric E X
  refine @Symmetric.mk E _ _ X _ _ _ cp cn mn sm rg ag ?_
  intro x
  obtain ⟨f,p,j,u,v⟩ := sy x
  have hi : Isometry (plain f).toFun := by
    apply Isometry.of_dist_eq
    intro b d
    exact (h _ _).trans ((congrArg (c * ·) (df f b d)).trans (h b d).symm)
  exact ⟨⟨plain f,hi⟩,p,j,u,v⟩

end Homothety

end
end PolarHeat.Riemann
