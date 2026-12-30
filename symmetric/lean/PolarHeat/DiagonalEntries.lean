/-
Diagonal entries are exactly the elementary dual axes.
-/
import PolarHeat.RealMatrixEntries
import PolarHeat.RootPlaneAction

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

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

lemma spin_own (i : Fin 3) (t p : Fin s) :
    M.spin (X i) (f i t) (f i p) =
      if t = p then -((rescaled (X i)):T) else 0 := by
  rw [M.same_spin (d.toThreeAxes.nonzero i) (d.mem i t) (d.mem i p)
    (d.toThreeAxes.twice i) d.flat,rescaled,d.size,coe_smul_of_tower,neg_smul]
  have he := d.dot i t p
  rw [← inv_mul_cancel_left₀ d.pos.ne' ⟪f i t,f i p⟫,he]
  split
  · rw [mul_one]
  rw [mul_zero,zero_smul,neg_zero]

lemma core_diag (i : Fin 3) : d.core i i = (rescaled (X i) : T) := by
  rw [core,d.spin_own,if_pos rfl,neg_neg]

lemma spin_diag (i j : Fin 3) (t : Fin s) :
    M.spin (X i) (f i t) (d.core j j) = if i = j then f j t else 0 := by
  rw [d.core_diag,M.spin_flat (d.toThreeAxes.nonzero _) (d.mem i t)]
  split
  next e => subst i;rw [dual_pair (d.toThreeAxes.nonzero _),one_smul]
  next h => rw [rescaled,real_inner_smul_right,d.ortho h,mul_zero,zero_smul]

end ShortBasis

end SymmetricPair
end
end PolarHeat
