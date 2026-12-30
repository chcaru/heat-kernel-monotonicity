/-
The quotient exponential has the same Jacobi frame, including the multiplicities.
-/
import PolarHeat.ProjectedNorm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable {D : Submodule ℤ V}

open Metric
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    (u : Symmetric T Y) {p : X → Y} (c : LocalCover p)
    (hs : ContMDiff 𝓘(ℝ,q.J.E) 𝓘(ℝ,T) ∞ (p ∘ q.expo))

include s u c hs

theorem Restricted.project_initial (hr : Module.finrank ℝ E = Module.finrank ℝ T) :
    ∃ A : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,T) ((p ∘ q.expo) 0),
      ∀ w, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,T) (p ∘ q.expo) 0 w = A w := by
  let D := mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,T) (p ∘ q.expo) 0
  obtain ⟨A,hA⟩ := q.initial
  have hn (w : q.J.E) : ‖D w‖ = ‖w‖ := by
    unfold D
    rw [q.project_norm s u c hs,hA,A.norm_map]
  let B : q.J.E →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,T) ((p ∘ q.expo) 0) := ⟨D.toLinearMap,hn⟩
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,T) ((p ∘ q.expo) 0)) :=
    (inferInstance : FiniteDimensional ℝ T)
  have hf : Module.finrank ℝ q.J.E = Module.finrank ℝ T :=
    (show Module.finrank ℝ q.J.E = Module.finrank ℝ E from A.toLinearEquiv.finrank_eq).trans hr
  have ho := (LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap B.injective hf).surjective
  exact ⟨LinearIsometryEquiv.ofSurjective B ho,fun _ => rfl⟩

theorem Restricted.project (hr : Module.finrank ℝ E = Module.finrank ℝ T)
    (hp : ∀ v, p (q.expo (q.J.axis v)) = p (q.expo 0) ↔ v ∈ D) :
    ∃ r : Restricted T Y Q D, r.J = q.J ∧ r.expo ∘ r.J.axis = p ∘ q.expo ∘ q.J.axis := by
  have ha (v) : Geodesic ‖v‖ (fun t : ℝ => p (q.expo (t • v))) :=
    c.project_ray (q.smooth.continuous.comp (show Continuous (fun t : ℝ => t • v) by fun_prop))
      (q.rays v)
  have hj (v : V) (w : q.J.E) :
      ‖mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,T) (p ∘ q.expo) (q.J.axis v) w‖ ^ 2 = q.J.form v w := by
    rw [q.project_norm s u c hs,q.jacobi]
  exact ⟨⟨q.simple,q.nonzero,q.J,p ∘ q.expo,hs,q.project_initial s u c hs hr,ha,hp,hj⟩,rfl,rfl⟩

end
end PolarHeat.Riemann
