/-
The tangent velocity at zero controls all displacements of an isometric action.
-/
import PolarHeat.IntrinsicSpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (U : ℝ → X ≃ᵢ X) (h₀ : ∀ x, U 0 x = x)
    (h₁ : ∀ u v x, U (u+v) x = U u (U v x))

include h₀ h₁

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma step_bound (x : X) (u : ℝ) (n : ℕ) :
    dist x (U (n*u) x) ≤ n * dist x (U u x) := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,h₁,add_mul,one_mul]
    exact (dist_triangle _ (U (n*u) x) _).trans (add_le_add ih ((U _).dist_eq _ _).le)

theorem flow_bound (x : X)
    (hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => U t x) 0) (u : ℝ) :
    dist x (U u x) ≤ |u| * ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => U t x) 0 1‖ := by
  by_cases hu : u = 0
  · simp [hu,h₀]
  have h : Tendsto (fun n : ℕ => u/n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn using div_ne_zero hu (by positivity)
  have he := (intrinsic_speed hd).comp h
  simp only [Function.comp_def,h₀] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  apply ge_of_tendsto (he.const_mul (u^2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb := step_bound U h₀ h₁ x (u/n) n
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hn'] at hb
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mpr hb |>.trans_eq (by field_simp)
end
end PolarHeat.Riemann
