/-
The first three columns of products of the geodesic shifts range over every ordered orthonormal frame.
-/
import PolarHeat.StiefelColumnVectors
import PolarHeat.GrassmannCoordinateWords
import PolarHeat.GrassmannOrthonormalFrame
import PolarHeat.GrassmannDiagonal

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (e : T ≃ₗ[ℝ] Tangent s)

theorem frame_word {A : Frame s} (h : Stiefel A) :
    ∃ U, (system e).Word U ∧ frame U = A := by
  obtain ⟨B,hb,hv⟩ := reduce_frame (D := system e) (fun {_ _} => word_turn e)
    (top s) Sum.inl_injective (bottom s 0) (fun i => by simp [top,bottom])
    (vector A) (vector_norm h)
    (fun i j g => by rw [vector_inner h,if_neg g]) Finset.univ
  refine ⟨_,hb.inv,?_⟩
  ext k i
  rw [frame,first_column,mat_apply]
  change star B (unit (top s i)) k = _
  rw [← hv i (Finset.mem_univ _),← mul_apply_eq_comp,hb.mem.1,one_apply_eq_self]
  rfl

end ThreePlane
end
end PolarHeat
