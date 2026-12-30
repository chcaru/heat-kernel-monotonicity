/-
Coefficient of the sum root in the interaction of two transverse short directions.
-/
import PolarHeat.NormalizedLine
import PolarHeat.ShortLongActions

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

variable (l : Alignment M X r f i j u v)
include l

lemma sum_projection (t p : Fin s) :
    M.spin (X i) (f i t) (f j p) - M.spin (X j) (f j p) (f i t) =
      (if t = p then (1:ℝ) else 0) • u := by
  refine M.normalized_line (d.plus l.ne) l.plus l.plus_size
    (M.sum_root (d.toThreeAxes.nonzero _) (d.toThreeAxes.nonzero _) (d.mem i t) (d.mem j p)) ?_
  have h := M.spin_skew (X i) (f i t) (f j p) u
  have g := M.spin_skew (X j) (f j p) (f i t) u
  rw [d.plus_left l,inner_neg_right,real_inner_comm (f j t)] at h
  rw [d.plus_right l] at g
  rw [inner_sub_left,sub_eq_add_neg,show -⟪M.spin (X j) (f j p) (f i t),u⟫ = ⟪f i t,f i p⟫ by linarith,
    show ⟪M.spin (X i) (f i t) (f j p),u⟫ = ⟪f j t,f j p⟫ by linarith,
    mul_add,d.dot,d.dot,two_mul]

end ShortBasis

end SymmetricPair
end
end PolarHeat
