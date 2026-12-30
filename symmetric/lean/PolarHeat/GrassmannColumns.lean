/-
Complete each orthonormal frame to an orthogonal matrix.
-/
import PolarHeat.FrameExtension
import PolarHeat.GrassmannAngles

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

attribute [local instance] frobenius

variable {A B : Frame}

abbrev Ambient := EuclideanSpace ℝ Nine

def basis (i : Nine) : Ambient := EuclideanSpace.single i 1
def column {ι : Type} (A : Matrix Nine ι ℝ) (i : ι) : Ambient := WithLp.toLp 2 (A.col i)

theorem inner_col {ι : Type} (A : Matrix Nine ι ℝ) (i j : ι) :
    ⟪column A i,column A j⟫ = (Aᵀ * A) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

theorem basis_inner (i j : Nine) : ⟪basis i,basis j⟫ = if i = j then 1 else 0 := by
  rw [basis,basis,EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

theorem Stiefel.columns (h : Stiefel A) :
    ∃ D ∈ orthogonalGroup Nine ℝ, ∀ i, column D (front i) = column A i := by
  have he : ∀ i j : Three, ⟪basis (front i),basis (front j)⟫ =
      ⟪column A i,column A j⟫ := fun i j => by
    rw [basis_inner,inner_col,h,one_apply]
    simp only [front_inj.eq_iff]
  obtain ⟨R,hr⟩ := frame_extension _ _ he univ
  let D : G := of fun a i => R (basis i) a
  have hc (i) : column D i = R (basis i) := rfl
  refine ⟨D,(mem_orthogonalGroup_iff' _ _).mpr ?_,fun i => hr i (mem_univ _)⟩
  ext i j
  rw [← inner_col,hc,hc,R.inner_map_map,basis_inner,one_apply]

end
end PolarHeat.Grassmann
