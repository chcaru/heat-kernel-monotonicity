/-
The 44 coordinates are free. The missing diagonal entry enforces trace zero.
-/
import PolarHeat.TraceCoordinates
import Mathlib.LinearAlgebra.Dimension.Constructions

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

theorem read_surjective : Function.Surjective read := by
  intro v
  let F : Nine → Nine → ℝ := fun i j => if h : i ≤ j ∧ j ≠ 0 then v ⟨(i,j),h⟩ else 0
  let B : G := of fun i j => F (min i j) (max i j)
  have hb : B.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [B,of_apply]
    rw [max_comm j i, min_comm j i]
  let C : G := B - Matrix.single 0 0 B.trace
  have hc : C ∈ zeroTrace :=
    ⟨show Cᵀ = C by unfold C; rw [transpose_sub,hb.eq,transpose_single],
      by simp [C,trace_sub,trace_single_eq_same]⟩
  refine ⟨⟨C,hc⟩,?_⟩
  ext ⟨⟨i,j⟩,hij,hj⟩
  change C i j = _
  change i ≤ j at hij
  change j ≠ 0 at hj
  simp [C,B,F,hij,hj,Ne.symm hj]

theorem trace_dimension : Module.finrank ℝ (↥zeroTrace) = 44 := by
  rw [(LinearEquiv.ofBijective read ⟨read_injective,read_surjective⟩).finrank_eq,
    Module.finrank_pi]
  decide

end
end PolarHeat.Grassmann
