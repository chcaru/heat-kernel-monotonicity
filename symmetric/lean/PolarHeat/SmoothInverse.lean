/-
An inverse smooth on a whole neighborhood for a smooth map with invertible derivative.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


structure LocalInverse (f : E → F) (g : F → E) (a : E) : Prop where
  smooth : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x
  regular : ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ g y
  left : ∀ᶠ x in 𝓝 a, g (f x) = x
  right : ∀ᶠ y in 𝓝 (f a), f (g y) = y

variable {f : E → F} {a : E} {A : E ≃L[ℝ] F}

lemma nearby_invertible [CompleteSpace E]
    (hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x)
    (hd : HasFDerivAt f (A : E →L[ℝ] F) a) :
    ∀ᶠ x in 𝓝 a, ∃ B : E ≃L[ℝ] F, HasFDerivAt f (B : E →L[ℝ] F) x := by
  have hc := hs.self_of_nhds.continuousAt_fderiv (by simp)
  have hn := A.nhds
  rw [← hd.fderiv] at hn
  filter_upwards [hs,hc.eventually hn] with x hx h
  obtain ⟨B,hB⟩ := h
  exact ⟨B,hB.symm ▸ (hx.differentiableAt (by simp)).hasFDerivAt⟩

theorem inverse_exists [CompleteSpace E]
    (hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x)
    (hd : HasFDerivAt f (A : E →L[ℝ] F) a) : ∃ g, LocalInverse f g a := by
  let e := hs.self_of_nhds.toOpenPartialHomeomorph f hd (by simp)
  have he : a ∈ e.source := hs.self_of_nhds.mem_toOpenPartialHomeomorph_source hd _
  have ht : f a ∈ e.target := e.map_source he
  refine ⟨e.symm,hs,?_,?_,?_⟩
  · have hc : Tendsto e.symm (𝓝 (f a)) (𝓝 a) := by
      have h := (e.symm.continuousAt ht).tendsto
      rw [show e.symm (f a) = a from e.left_inv he] at h
      exact h
    filter_upwards [hc.eventually hs, hc.eventually (nearby_invertible hs hd),
      e.open_target.mem_nhds ht] with y hy hy' hyt
    obtain ⟨B,hB⟩ := hy'
    exact e.contDiffAt_symm hyt hB hy
  · filter_upwards [e.open_source.mem_nhds he] with x hx
    exact e.left_inv hx
  · filter_upwards [e.open_target.mem_nhds ht] with y hy
    exact e.right_inv hy

end
end PolarHeat.Geometry
