/-
The infinitesimal displacement has exactly the sine norm, in the metric at the actual evaluation point.
-/
import PolarHeat.RootFlowAlignment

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

omit [FiniteDimensional ℝ E] in
lemma tangent_norm_eq {x y : X} (hx : x = y)
    (u : TangentSpace 𝓘(ℝ,E) x) (v : TangentSpace 𝓘(ℝ,E) y) (he : u = v) : ‖u‖ = ‖v‖ := by
  subst y
  rw [he]

include s in
omit [FiniteDimensional ℝ V] in
theorem Restricted.RootFlow.speed (a : q.RootFlow e σ i z g) (v : V) (r : ℝ) :
    ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => g t (q.expo (r • q.J.axis v))) 0 1‖ =
      |sin (r*(π*⟪(Q i).a,v⟫))| * ‖z‖ := by
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨T,_,_,hT,hd⟩ := (a.velocity v).along
  have he : g 0 (q.expo (r • q.J.axis v)) = T r (q.expo 0) := by
    rw [a.group.zero,hT]
    rfl
  have hu := Change.differential E E (T r) (q.expo 0) (e z) (e z)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm_map] at hu
  exact (tangent_norm_eq he _ _ (hd r)).trans
    (by rw [norm_smul,Real.norm_eq_abs,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hu])

end
end PolarHeat.Riemann
