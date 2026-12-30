/-
The infinitesimal action of any isometry flow with bounded speed, including speed zero.
-/
import PolarHeat.ModeIsometries

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem scaled (s : Symmetric E X) (U : ℝ → X ≃ᵢ X) (h₀ : ∀ x, U 0 x = x)
    (h₁ : ∀ u v x, U (u+v) x = U u (U v x)) {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ x u, dist x (U u x) ≤ |u| * C) (i : Rate E X) :
    ∃ A : Orbit ℝ (D.Fiber i),
      A.Energy i.1 ∧ (∀ t y, D.evaluation i (U t y) = A.U (t*C) (D.evaluation i y)) ∧
      ‖(A.tangent C).toContinuousLinearMap‖ ≤ C * Real.sqrt i.1 := by
  let T : Translation X ℝ := {
    move := fun u => U (u/C)
    origin := by simp [h₀]
    speed := by
      intro x v
      rw [dist_comm]
      refine (hs x (v/C)).trans ?_
      rcases hc.eq_or_lt with h|h
      · simp [← h]
      rw [abs_div,abs_of_pos h,div_mul_cancel₀ _ h.ne',Real.norm_eq_abs] }
  have a : T.Action := fun x v y => by simp only [T,add_div,h₁]
  obtain ⟨A,ha,h⟩ := D.rotate s T a (fun v => ⟨U (v/C),rfl⟩) i
  refine ⟨A,ha,?_,?_⟩
  · intro t y
    rw [← h]
    change _ = D.evaluation i (U (t*C/C) y)
    rcases hc.eq_or_lt with he|he
    · have hz : y = U t y := dist_le_zero.mp (by simpa [← he] using hs y t)
      simp only [← he,mul_zero,zero_div,h₀,← hz]
    rw [mul_div_cancel_right₀ _ he.ne']
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (nonneg i),mul_comm (C ^ 2)]
  have hh := ha C a
  rw [Real.norm_of_nonneg hc] at hh
  exact hh

end Decomposition

end
end PolarHeat.Riemann.Modes
