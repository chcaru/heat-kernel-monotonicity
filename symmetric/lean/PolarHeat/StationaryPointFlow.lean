/-
Vanishing of the infinitesimal action at one point forces its whole orbit to be stationary.
-/
import PolarHeat.RootVelocityFlow

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {g : ℝ → X ≃ᵢ X} (a : IsometricFlow E g)

include a in
lemma IsometricFlow.fixed (h : Full E b) (x : X)
    (e : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun r => g r x) 0 1 = 0) (t : ℝ) :
    g t x = x := by
  let c := fun t => g t x
  have hd : Differentiable ℝ (b ∘ c) := (contMDiff_iff_contDiff.mp
    (h.smooth.comp (a.curve x))).differentiable (by simp)
  have he (s : ℝ) : deriv (b ∘ c) s = 0 := by
    let f := b ∘ g s
    have hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 :=
      ((a.curve x) 0).mdifferentiableAt (by simp)
    have hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,H) f (c 0) :=
      ((h.smooth.comp (isometry_smooth (g s))) _).mdifferentiableAt (by simp)
    have hm := mfderiv_comp (0:ℝ) hf hc
    rw [mfderiv_eq_fderiv] at hm
    have hu : deriv (f ∘ c) 0 = 0 := by
      rw [← fderiv_apply_one_eq_deriv,hm]
      exact (congrArg (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) f (c 0)) e).trans (map_zero _)
    have h₁ : HasDerivAt (fun r => s+r) (1:ℝ) 0 := (hasDerivAt_id' _).const_add s
    have h₂ := (hd (s+0)).hasDerivAt.scomp (0:ℝ) h₁
    have hb : (b ∘ c) ∘ (fun r => s+r) = f ∘ c := by
      funext r
      simp only [Function.comp_apply,c,f,a.add,IsometryEquiv.mul_apply]
    rw [hb,one_smul,add_zero] at h₂
    exact h₂.deriv.symm.trans hu
  apply h.inj
  have h₀ : c 0 = x := by simp [c,a.zero]
  exact (is_const_of_deriv_eq_zero hd he t 0).trans (congrArg b h₀)

end
end PolarHeat.Riemann
