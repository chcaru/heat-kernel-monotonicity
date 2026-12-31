/-
The discrete estimate gives the weak heat equation even for tests without a second generator derivative.
-/
import PolarHeat.WeakEvolution
import Mathlib.Analysis.Calculus.Deriv.Basic

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

variable {a : Scheme G l} (b : Limit a A)
include b

theorem Limit.derivative (d : Dense (D : Set V)) (ht : 0 ≤ t) (u : D) :
    HasDerivWithinAt (fun s => A s u.val) (A t (G u)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  let U := {w : V | ‖l‖ * (2 * ‖G u - w‖) < c}
  obtain ⟨w,hw,he⟩ := d.exists_mem_open (U:=U)
    (isOpen_lt (by fun_prop) continuous_const) ⟨G u,by simpa [U]⟩
  let z : D := ⟨w,hw⟩
  have hs : Continuous (fun x : ℝ => ‖l‖ * (2 * ‖G u-w‖ + |x-t| * ‖G z‖)) := by fun_prop
  have ha : ‖l‖ * (2 * ‖G u-w‖ + |t-t| * ‖G z‖) < c := by simpa using (show _ < c from he)
  filter_upwards [self_mem_nhdsWithin,hs.continuousWithinAt.eventually (gt_mem_nhds ha)] with s h h'
  simp only [Real.norm_eq_abs,smul_eq_mul]
  rw [mul_comm c]
  exact (b.remainder h ht u z).trans (mul_le_mul_of_nonneg_left h'.le (abs_nonneg _))

end
end PolarHeat.Riemann.Diffusion
