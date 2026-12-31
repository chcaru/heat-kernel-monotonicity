/-
The norm bound and the weak equation give uniform control at the initial time.
-/
import PolarHeat.DualEvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

theorem Evolution.increment (b : Evolution G l A) (ht : 0 < t) (u : D) :
    ‖A t u.val - l u.val‖ ≤ ‖l‖ * ‖G u‖ * t := by
  obtain ⟨c,_,e⟩ := exists_hasDerivAt_eq_slope _ (fun s => A s (G u)) ht
    ((b.weak u.val).mono Set.Icc_subset_Ici_self) (fun _ hs => b.derivative hs.1 u)
  rw [b.initial,sub_zero,eq_div_iff ht.ne'] at e
  rw [← e,norm_mul,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_right (((A c).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (b.bound _) (norm_nonneg _))) ht.le

end
end PolarHeat.Riemann.Diffusion
