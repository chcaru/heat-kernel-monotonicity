/-
The intrinsic tangent metric is the Frobenius metric divided by the squared angular frequency.
-/
import PolarHeat.RealMatrixDotCoordinates

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow CartanMatrix ThreePlane

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

variable (ht : finrank ℝ T = (3+s)*3)

theorem coordinate_norm (x : T) :
    ∑ p, ∑ i, (d.coordinates ht x p i)^2 = r * ‖x‖^2 := by
  have h : x ∈ space (fun p : Cell s => d.entry p.1 p.2) := by rw [d.spans ht];exact mem_top
  rw [← real_inner_self_eq_norm_sq,d.frame.form h x,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => ?_))
  have he := d.entry_dot p p i i
  rw [if_pos ⟨rfl,rfl⟩,real_inner_self_eq_norm_sq] at he
  have hn : ‖d.entry p i‖^2 = r⁻¹ := by
    rw [← inv_mul_cancel_left₀ d.pos.ne' (‖d.entry p i‖^2),he,mul_one]
  rw [d.coordinate,hn,div_inv_eq_mul]
  ring

end ShortBasis

end SymmetricPair
end
end PolarHeat
