/-
A differentiable family of tests pushed backwards in time has derivative given by the negative residual.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import PolarHeat.WeakMovingTests

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

structure TestCurve {D : Submodule ℝ V} (G : D →ₗ[ℝ] V) (P B : ℝ → V) : Prop where
  residual : ContinuousOn B (Set.Ici 0)
  regular : ∀ {t : ℝ}, 0 < t → ∃ u : D, P t = u.val ∧ HasDerivAt P (G u + B t) t

variable {P B : ℝ → V} {r : ℝ}
theorem TestCurve.at_time (p : TestCurve G P B) (ht : 0 < t) : ContinuousAt P t := by
  obtain ⟨u,_,h⟩ := p.regular ht
  exact h.continuousAt

theorem Evolution.backwards (b : Evolution G l A) (p : TestCurve G P B)
    (hs : 0 < s) (he : s < r) :
    HasDerivAt (fun v => A v (P (r-v))) (-A s (B (r-s))) s := by
  obtain ⟨u,e,h⟩ := p.regular (sub_pos.mpr he)
  have h₁ : HasDerivAt (fun v => P (r-v)) ((-1:ℝ) • (G u+B (r-s))) s := by
    simpa only [neg_one_smul,Function.comp_def] using
      h.scomp s ((hasDerivAt_id' s).const_sub r)
  convert b.differentiate hs h₁ u e using 1
  simp

end
end PolarHeat.Riemann.Diffusion
