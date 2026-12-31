/-
The moved curves are complete geodesics and all of their displayed unit segments realize distance.
-/
import PolarHeat.WallOrbit
import PolarHeat.RestrictedSegments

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

open Real
variable (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    {σ : X → X ≃ᵢ X} {i : ι} {z : q.J.E} {g : ℝ → X ≃ᵢ X}

include s in
theorem Restricted.RootFlow.minimizers (a : q.RootFlow e σ i z g) (hz : ‖z‖ = 1)
    (v : V) (hv : |⟪(Q i).a,v⟫| = 1) (hm : InCell Λ v) (t : ℝ) :
    let c := fun r : ℝ => g t (q.expo (r • q.J.axis v))
    c 0 = q.expo 0 ∧ c 1 = q.expo (q.J.axis v) ∧
      Geodesic ‖v‖ c ∧ Segment c := by
  intro c
  have ha := a.midpoints q s e hz v hv
  refine ⟨by simp [c,a.fixes],by simp [c,ha.1],?_,?_⟩
  · intro r
    obtain ⟨δ,hδ,h⟩ := q.rays (q.J.axis v) r
    refine ⟨δ,hδ,fun u hu w hw => ?_⟩
    dsimp only [c]
    rw [(g t).dist_eq,h _ hu _ hw,q.J.axis.norm_map]
  have h := (q.minimizes s v).mpr hm
  simp only [map_smul] at h
  intro u hu w hw
  dsimp only [c]
  rw [(g t).dist_eq,(g t).dist_eq]
  exact h u hu w hw

end
end PolarHeat.Riemann
