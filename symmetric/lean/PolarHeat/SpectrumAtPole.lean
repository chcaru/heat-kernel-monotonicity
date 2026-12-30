/-
The invariant spectral statement at every pole, with both presentation and classical heat kernel constructed.
-/
import PolarHeat.IntrinsicPolarSpectrum
import PolarHeat.PaperClaims

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

include s

theorem Symmetric.spectrum_at (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (q : Restricted E X Q Λ),
      q.expo 0 = x ∧ ForHeat E X (fun K =>
        Harmonic.InvariantSpectrum Q Λ (fun t z => K t x (q.expo (q.J.axis z)))) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨W,_,_,_,J,_,Q,Λ,g,hx,c,_⟩ := s.sheets x
  have hh : c.restricted.expo 0 = x := by
    change g.D.endpoint 0 = x
    simpa only [map_zero] using (g.D.flat 0).trans ((g.M.center _ _ g.T.mem).trans hx)
  refine ⟨W,inferInstance,inferInstance,inferInstance,J,inferInstance,Q,Λ,
    c.restricted,hh,s.kernel.1,fun _ _ k => ?_⟩
  exact hh ▸ c.restricted.spectrum s k

end
end PolarHeat.Riemann
