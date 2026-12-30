/-
All regular sheets for the classical solution kernel on the symmetric manifold.
-/
import PolarHeat.SheetLimits
import PolarHeat.AmplitudeGerm
import PolarHeat.GeometricExpansion
import PolarHeat.ClassicalWalk
import PolarHeat.DiagonalWeight

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

open PDE Bridge

theorem regular_sheets :
    RegularSheets ((R.pair h x).periods hf) ((R.pair h x).roots hf)
      (diagWeight K x) (R.metricRoots h x hf).T K := by
  let J := R.metricRoots h x hf
  haveI := k.volume.1
  obtain ⟨p⟩ := s.resolved k
  obtain ⟨A,hA⟩ := (p.spectrum J.D).expansion
  have hr (t) (ht : 0 < t) : ContDiff ℝ 2 (onFlat J.T K t) := by
    rw [hA t ht]
    exact A.spectrum.twice ht
  intro c z hz hs
  obtain ⟨g,U,w,hw,he⟩ := R.off_expansion h x hf s k (z-c) hz hs
  obtain ⟨m,hm⟩ := exists_nat_gt (max (halfDim (TangentSpace 𝓘(ℝ,E) x)) 2)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  obtain ⟨a⟩ := he m h₁
  have hG : (fun r => (onFlat J.T K r 0)⁻¹) = diagWeight K x := by
    funext r
    rw [onFlat,J.M.center _ _ J.T.mem]
    rfl
  have h₀ : (fun u : F => approx g (m+3+1) 0 u) = fun u : F => principal g u :=
    funext fun _ => by rw [approx_zero]
  have hp := a.off_cut (R := (R.pair h x).roots hf)
    (by exact_mod_cast h₂) hr (by rw [approx_zero];exact R.principal_flat h x hf w _ hw)
    (by rw [h₀];intro v;exact R.principal_slope h x hf w _ _ hw)
  rw [hG] at hp
  exact hp
end Reflections

end
end PolarHeat.Riemann
