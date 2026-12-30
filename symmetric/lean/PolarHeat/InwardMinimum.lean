/-
Comparison with the elementary wall reflections characterizes the closed inward cone.
-/
import PolarHeat.StrictInwardOrbit

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

lemma inward_minimum (h : StarFlow R G)
    (hu : ∀ T ∈ stabilizer R q, ⟪q,x⟫ ≤ ⟪T q,x⟫) : Inward R q x := by
  intro i hi
  let j : {i // inc q (R i).a} := ⟨i,inc_wall (mem_walls.mp hi)⟩
  have ht := hu _ (generator (restricted R q) j).property
  change ⟪q,x⟫ ≤ ⟪bounce (R i).a q,x⟫ at ht
  rw [bounce_apply,inner_sub_left,real_inner_smul_left,div_mul_eq_mul_div] at ht
  have hp := norm_pos_iff.mpr (h.central.nonzero i)
  have hs : 2 * ⟪(R i).a,q⟫ * ⟪(R i).a,x⟫ / ‖(R i).a‖ ^ 2 ≤ 0 := by linarith
  have hb := (div_le_iff₀ (by positivity : 0 < ‖(R i).a‖^2)).mp hs
  linarith

end
end PolarHeat.Stratum
