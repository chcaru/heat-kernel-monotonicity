/-
The short frequencies are the extra rows. Each signed pair comes from a single sum or difference of matrix units.
-/
import PolarHeat.GrassmannRootSystem

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

theorem family (hs : 0 < s) : Family size s 0 1 (axis s) (factors s) :=
  ⟨chart s,⟨by decide,fun _ => Or.inl (by positivity),fun _ _ _ => rfl⟩,
    by positivity,le_rfl,one_pos,rows s⟩

abbrev shortVector (i : Fin 3) (a : Fin s) := basisVector (Sum.inr a) i
abbrev cross (s : ℕ) (i j : Fin 3) := basisVector (Sum.inl i : Row s) j

def longVector (s : ℕ) (i j : Fin 3) (b : Bool) :=
  if b then cross s i j - cross s j i else cross s i j + cross s j i

def spaces (s : ℕ) : Root → Submodule ℝ (odd s)
  | .inl p => space (fun a : Fin s => shortVector p.1 a)
  | .inr (p,b) => Submodule.span ℝ {longVector s p.val.1 p.val.2 b}

theorem short_frame (s : ℕ) (i : Fin 3) :
    PolarHeat.Frame (fun a : Fin s => shortVector i a) where
  pos a := (basis_norm _ _).symm ▸ two_pos
  ortho p q hpq := by rw [shortVector,shortVector,unit_dot,if_neg (by simp [hpq])]

theorem long_norm (s : ℕ) {i j : Fin 3} (h : i ≠ j) (b : Bool) :
    ‖longVector s i j b‖^2 = 4 := by
  unfold longVector cross
  split
  · rw [norm_sub_sq_real,basis_norm,basis_norm,unit_dot,if_neg (by simp [h])]
    norm_num
  rw [norm_add_sq_real,basis_norm,basis_norm,unit_dot,if_neg (by simp [h])]
  norm_num

end Flat

end
end PolarHeat.ThreePlane
