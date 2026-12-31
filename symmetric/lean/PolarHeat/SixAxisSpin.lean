/-
Own-axis actions in angular normalization.
-/
import PolarHeat.SixAxisDot
import PolarHeat.DoubleAxisSquare
import PolarHeat.ShortRotationSquare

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

namespace ShortSix
variable {M} {f : Fin 3 → Fin 2 → T} (d : M.ShortSix X r f)
include d

lemma spin_self (i : Fin 3) (t : Fin 2) :
    M.spin (X i) (f i t) (f i t) = -(rescaled (X i):T) := by
  rw [M.same_spin (d.toDoubleAxes.nonzero _) (d.mem i t) (d.mem i t)
    (d.toDoubleAxes.twice i) d.flat,real_inner_self_eq_norm_sq,neg_smul,
    rescaled,d.size,coe_smul_of_tower]
  have he := d.length i t
  rw [← mul_inv_cancel_right₀ d.pos.ne' (‖f i t‖^2),he,one_mul]

lemma spin_axis (i : Fin 3) (t : Fin 2) :
    M.spin (X i) (f i t) (rescaled (X i)) = f i t := by
  rw [M.spin_flat (d.toDoubleAxes.nonzero _) (d.mem i _),dual_pair (d.toDoubleAxes.nonzero _),
    one_smul]

lemma spin_orthogonal (i : Fin 3) {t p : Fin 2} (h : t ≠ p) :
    M.spin (X i) (f i t) (f i p) = 0 := by
  have ht := d.dot i t p
  rw [if_neg h] at ht
  rw [M.same_spin (d.toDoubleAxes.nonzero _) (d.mem i t) (d.mem i p)
    (d.toDoubleAxes.twice i) d.flat,(mul_eq_zero.mp ht).resolve_left d.pos.ne',neg_zero,zero_smul]

end ShortSix

end SymmetricPair
end
end PolarHeat
