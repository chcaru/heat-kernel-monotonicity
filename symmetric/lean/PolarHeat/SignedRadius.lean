/-
There are no frequencies above the mixed-root radius for reduced type B.
-/
import PolarHeat.AxisReading

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open Dynkin

lemma Family.radius (h : Family r s 0 m f R) (a : Simple R) (k) :
    ‖(R k).a‖^2 ≤ 2*r⁻¹ := by
  have hp := inv_pos.mpr h.positive
  have ht : RootTest (fun x : V => ‖x‖^2 ≤ 2*r⁻¹) := by
    constructor
    · rw [norm_zero]; exact (by nlinarith : (0:ℝ)^2 ≤ 2*r⁻¹)
    intro x
    rw [norm_neg]
  have hb := h.frame
  apply (h.check a ht).mpr _ k
  refine ⟨fun _ i => ?_,fun e => (lt_irrefl _ e).elim,fun i j he => ?_⟩
  · change ‖(rescale r ∘ f) i‖^2 ≤ _
    rw [hb.norm_sq];linarith
  rw [rescale,smul_sub,rescale,smul_add]
  exact ⟨(hb.size he).le,(hb.plus_sq he).le⟩

end
end PolarHeat.ClassicalType
