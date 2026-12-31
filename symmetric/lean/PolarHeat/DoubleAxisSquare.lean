/-
The square of an arbitrary short generator on a different short plane.
-/
import PolarHeat.DoubleAxes
import PolarHeat.ShortRotationSquare
import PolarHeat.EqualLengthChoice

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace DoubleAxes
variable {M} (d : M.DoubleAxes X r)
include d

variable [FiniteDimensional ℝ T]

theorem cross_square (h : i ≠ j) (hu : u ∈ M.rootSpace (X i)) (hv : v ∈ M.rootSpace (X j)) :
    M.spin (X i) u (M.spin (X i) u v) = -(‖u‖^2*r) • v := by
  by_cases e : u = 0
  · subst u
    rw [← zero_smul ℝ (0:T),M.spin_scale,zero_smul]
    simp
  have hn := norm_ne_zero_iff.mpr e
  have hs := M.axis_square d.pos d.gap (d.size j) (d.size i) (d.ortho h.symm)
    d.flat ((M.rootSpace _).smul_mem ‖u‖⁻¹ hu) (by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn])
    ((d.plus h.symm).trans (d.short _).symm)
    ((d.minus h.symm).trans (d.short _).symm) hv
  rw [M.spin_scale,M.spin_scale,map_smul,smul_smul,← sq,inv_pow] at hs
  rw [← smul_inv_smul₀ (pow_ne_zero 2 hn) (M.spin (X i) u (M.spin (X i) u v)),hs,smul_smul,
    mul_neg]

end DoubleAxes

end SymmetricPair
end
end PolarHeat
