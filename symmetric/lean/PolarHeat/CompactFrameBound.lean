/-
Uniform coordinate control of all ordered unit directions over a compact set.
-/
import PolarHeat.UnitFrameBound
import PolarHeat.HorizontalDerivative

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 130000

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
lemma unit_ball {P : Set E} (hc : IsCompact P)
    (hg : ContinuousOn g P) (hp : ∀ x ∈ P, Positive (g x)) :
    ∃ R : ℝ, ∀ x ∈ P, ∀ n : ℕ, ∀ v : Fin n → E,
      (∀ j, g x (v j) (v j) = 1) → v ∈ closedBall 0 R := by
  have hh : ContinuousOn (fun z => (g z).inverse) P := by
    intro z hz
    exact (hp z hz).invertible.contDiffAt_map_inverse (n := ∞) |>.continuousAt
      |>.comp_continuousWithinAt (hg z hz)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := fun z => (g z).inverse) hh
  refine ⟨Real.sqrt C, fun x hx n v hv => ?_⟩
  rw [mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg C)).mpr fun j => ?_
  exact Real.le_sqrt_of_sq_le ((unit_bound (hp _ hx) (hv j)).trans (hC _ hx))

end Tensor
end
end PolarHeat.Geometry
