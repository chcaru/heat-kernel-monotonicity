/-
Orthonormal three-frames, Plücker coordinates and the normalized wedge coefficient.
-/
import PolarHeat.WedgeRotation
import PolarHeat.GrassmannOrbit

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

abbrev Three := Fin 3
abbrev Frame := Matrix Nine Three ℝ

def Stiefel (A : Frame) := Aᵀ * A = 1

theorem Stiefel.transform {A : Frame} (h : Stiefel A) (g : SO) :
    Stiefel (g.val * A) := by
  unfold Stiefel
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (g.val)ᵀ,so_mem,Matrix.one_mul]
  exact h

def plucker (A : Frame) : W := WithLp.toLp 2 (wedge A)

theorem inner_plucker (A B : Frame) : ⟪plucker A, plucker B⟫ = (Aᵀ * B).det := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm,gram]
  rfl

theorem Stiefel.unit {A : Frame} (h : Stiefel A) : ‖plucker A‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,inner_plucker,h,det_one]

theorem plucker_continuous : Continuous plucker := by
  have hc : Continuous (fun A : Frame => A) := continuous_id
  exact (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp
    (continuous_pi fun S => (hc.matrix_submatrix (rows S) id).matrix_det)

def wedgeOrbit (A : Frame) : Orbit W where
  act := move
  preserve := move_inner
  irreducible := move_irreducible
  f g := plucker (g.val * A)
  cont := plucker_continuous.comp (continuous_subtype_val.matrix_mul continuous_const)
  moves g h := by
    apply WithLp.ofLp_injective
    change exterior 3 g.val *ᵥ wedge (h.val * A) = wedge (g.val * h.val * A)
    rw [Matrix.mul_assoc,exterior_wedge g.val]

end
end PolarHeat.Grassmann
