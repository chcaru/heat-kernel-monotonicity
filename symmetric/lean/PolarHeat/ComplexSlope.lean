/-
Bound metric increments by the combined real and imaginary energies.
-/
import PolarHeat.GradientDistance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {f : X → ℝ}

attribute [local instance] tangentFinite

variable {g : X → ℝ} {w : X → ℂ}

theorem Symmetric.complex_slope (s : Symmetric E X)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g)
    (h₁ : ∀ x, (w x).re = f x) (h₂ : ∀ x, (w x).im = g x)
    (x : X) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ y in 𝓝 x,
    ‖w y - w x‖ ≤ (Real.sqrt (energy E f x + energy E g x) + ε) * dist y x := by
  let a := Real.sqrt (energy E f x)
  let b := Real.sqrt (energy E g x)
  let c := Real.sqrt (energy E f x + energy E g x)
  have he : a^2 + b^2 = c^2 := by
    have hp := energy_nonneg E f x
    have hq := energy_nonneg E g x
    simp only [a,b,c,Real.sq_sqrt hp,Real.sq_sqrt hq,Real.sq_sqrt (add_nonneg hp hq)]
  have ht : Tendsto (fun δ : ℝ => (a+δ)^2 + (b+δ)^2) (𝓝[>] 0) (𝓝 (c^2)) := by
    rw [← he]
    simpa using ((show Continuous (fun δ : ℝ => (a+δ)^2 + (b+δ)^2) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hlt : c^2 < (c+ε)^2 := by nlinarith
  obtain ⟨δ,hδ,hd⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds hlt))).exists
  change 0 < δ at hδ
  filter_upwards [s.slope hf x (lt_add_of_pos_right a hδ),
    s.slope hg x (lt_add_of_pos_right b hδ)] with y h k
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,h₁,h₁,h₂,h₂,
    ← sq,← sq,mul_pow]
  have hi := add_le_add (pow_le_pow_left₀ (abs_nonneg _) h 2)
    (pow_le_pow_left₀ (abs_nonneg _) k 2)
  rw [sq_abs,sq_abs,mul_pow,mul_pow,← add_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hd.le (sq_nonneg _))
end
end PolarHeat.Riemann
