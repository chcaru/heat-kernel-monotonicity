/-
Root flows exist for every root direction of every restricted presentation of a compact symmetric space.
-/
import PolarHeat.IsotropyWallSegments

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

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Restricted.unit_direction (i : ι) : ∃ z ∈ q.J.root i, ‖z‖ = 1 := by
  have hp : 0 < Module.finrank ℝ (q.J.root i) := by
    have u := q.simple.positive i
    rw [← q.J.rank] at u
    exact_mod_cast u
  haveI : Nontrivial (q.J.root i) := Module.finrank_pos_iff.mp hp
  obtain ⟨z,hz⟩ := exists_ne (0 : q.J.root i)
  have hn : 0 < ‖z.val‖ := norm_pos_iff.mpr fun h => hz (Subtype.ext h)
  exact ⟨_,(q.J.root i).smul_mem (‖z.val‖⁻¹) z.property,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']⟩

include s in
omit [FiniteDimensional ℝ V] in
theorem Restricted.flows :
    ∃ σ : X → X ≃ᵢ X, (∀ x, AtPoint E x (σ x)) ∧
      ∃ e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0),
        (∀ u, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo 0 u = e u) ∧
          ∀ i, ∀ z ∈ q.J.root i, ∃ g, q.RootFlow e σ i z g := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨_,_,_,_,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  exact ⟨R.s,R.point,e,he,fun _ _ => R.realize_root h q e he⟩

end
end PolarHeat.Riemann
