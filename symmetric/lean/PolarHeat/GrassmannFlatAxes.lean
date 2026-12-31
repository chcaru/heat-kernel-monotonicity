/-
Use the three diagonal rotations as a maximal flat in turns, with squared coordinate scale eight pi squared.
-/
import PolarHeat.GrassmannBasisMetric
import PolarHeat.GrassmannDiagonal
import PolarHeat.SignedCoordinates

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

def scaled (s : ℕ) (i : Fin 3) := (2*π) • basisVector (Sum.inl i : Row s) i
def plane (s : ℕ) := space (scaled s)
def axis (s : ℕ) (i : Fin 3) : plane s := ⟨_,space_mem (scaled s) i⟩

abbrev size := 8*π^2

theorem full (s : ℕ) : space (axis s) = ⊤ := by
  apply top_unique
  rintro ⟨x,hx⟩ _
  change x ∈ Submodule.span ℝ (Set.range (scaled s)) at hx
  exact Submodule.span_induction (p:=fun u hu => (⟨u,hu⟩ : plane s) ∈ space (axis s))
    (by rintro _ ⟨i,rfl⟩; exact space_mem (axis s) i) ((space (axis s)).zero_mem)
    (fun _ _ _ _ ha hb => (space (axis s)).add_mem ha hb)
    (fun c _ _ ha => (space (axis s)).smul_mem c ha) hx

theorem axis_norm (s : ℕ) (i) : ‖axis s i‖^2 = size := by
  change ‖(2*π) • basisVector (Sum.inl i : Row s) i‖^2 = _
  rw [norm_smul,mul_pow,basis_norm,Real.norm_eq_abs,sq_abs]
  unfold size
  ring

theorem chart (s : ℕ) : Chart size (axis s) where
  hf := ⟨fun i => by rw [axis_norm];unfold size; positivity,by
    intro i j hij
    change ⟪scaled s i,scaled s j⟫ = _
    unfold scaled
    refine Eq.trans (real_inner_smul_left (F := odd s) (basisVector (.inl i) i)
      ((2*π) • basisVector (.inl j) j) (2*π)) ?_
    rw [real_inner_smul_right (F := odd s),unit_dot,if_neg
      (fun he => hij he.2),mul_zero,mul_zero]⟩
  size := axis_norm s
  spans := full s

end Flat

end
end PolarHeat.ThreePlane
