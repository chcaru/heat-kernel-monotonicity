/-
A unit root direction on a wall fixes the endpoint and has unit velocity at the midpoint.
-/
import PolarHeat.NonzeroOrbit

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
omit [FiniteDimensional ℝ V] in
theorem Restricted.RootFlow.midpoints (a : q.RootFlow e σ i z g) (hz : ‖z‖ = 1)
    (v : V) (hv : |⟪(Q i).a,v⟫| = 1) :
    (∀ t, g t (q.expo (q.J.axis v)) = q.expo (q.J.axis v)) ∧
    ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => g t (q.expo ((1/2:ℝ) • q.J.axis v))) 0 1‖ = 1 ∧
    (Set.range (fun t => g t (q.expo ((1/2:ℝ) • q.J.axis v)))).Infinite := by
  have h₁ : sin (π * ⟪(Q i).a,v⟫) = 0 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hv with he|he <;> simp [he]
  have h₂ := a.speed q s e v (1/2)
  rw [hz,mul_one] at h₂
  have hs : |sin (1/2*(π*⟪(Q i).a,v⟫))| = 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hv with he|he
    · rw [he,mul_one,one_div,inv_mul_eq_div,sin_pi_div_two,abs_one]
    rw [he,mul_neg,mul_one,mul_neg,sin_neg,abs_neg,one_div,inv_mul_eq_div,sin_pi_div_two,abs_one]
  rw [hs] at h₂
  refine ⟨a.wall q s e v h₁,h₂,a.group.infinite _ ?_⟩
  exact norm_ne_zero_iff.mp (by rw [h₂]; norm_num)

end
end PolarHeat.Riemann
