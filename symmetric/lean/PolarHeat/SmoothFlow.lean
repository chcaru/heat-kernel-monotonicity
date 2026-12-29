/-
Smooth local solutions for a vector field at rest with square-zero derivative.
-/
import PolarHeat.PathDefect
import PolarHeat.SmoothInverse

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open MeasureTheory
open scoped unitInterval

variable [CompleteSpace E]


/-- A neighborhood of initial conditions, with smooth dependence in
the uniform norm on the full closed unit time interval. -/
structure Flow (f : E → E) (U : E → C(I,E)) (a : E) : Prop where
  base : U a = ContinuousMap.const I a
  smooth : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ U x
  integral : ∀ᶠ x in 𝓝 a, ∀ t : I,
    U x t = x + ∫ s in (0 : ℝ)..(t:ℝ), f (U x (clamp s))

variable {f : E → E} {a : E} {A : E →L[ℝ] E}

theorem flow_exists (hf : ContDiff ℝ ∞ f) (h : f a = 0) (hd : HasFDerivAt f A a)
    (hn : ∀ u, A (A u) = 0) : ∃ U, Flow f U a := by
  let C : E →L[ℝ] C(I,E) := ContinuousLinearMap.const ℝ I
  obtain ⟨g,hg⟩ := inverse_exists
    (Eventually.of_forall fun x => (defect_smooth hf).contDiffAt (x := x))
    (defect_deriv hf hd hn)
  have hr := hg.right
  have hs := hg.regular
  have hl := hg.left.self_of_nhds
  rw [defect_const _ h] at hr hs hl
  refine ⟨g ∘ C,hl,?_,?_⟩
  · filter_upwards [C.continuous.continuousAt (x := a) |>.eventually hs] with x hx
    exact hx.comp x C.contDiff.contDiffAt
  filter_upwards [C.continuous.continuousAt (x := a) |>.eventually hr] with x hx
  intro t
  change g (C x) - integrate (post hf.continuous (g (C x))) = C x at hx
  exact DFunLike.congr_fun (sub_eq_iff_eq_add.mp hx) t

end
end PolarHeat.Geometry
