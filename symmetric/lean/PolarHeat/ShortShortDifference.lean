/-
Coefficient of the difference root, with the second sign reversed.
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

lemma difference_projection (t p : Fin s) :
    M.spin (X i) (f i t) (f j p) + M.spin (X j) (f j p) (f i t) =
      (if t = p then (1:ℝ) else 0) • v := by
  refine M.normalized_line (d.minus l.ne) l.minus l.minus_size
    (M.diff_root (d.toThreeAxes.nonzero _) (d.toThreeAxes.nonzero _) (d.mem i t) (d.mem j p)) ?_
  have h := M.spin_skew (X i) (f i t) (f j p) v
  have g := M.spin_skew (X j) (f j p) (f i t) v
  rw [d.minus_left l,inner_neg_right,real_inner_comm (f j t)] at h
  rw [d.minus_right l,inner_neg_right] at g
  rw [inner_add_left,show ⟪M.spin (X j) (f j p) (f i t),v⟫ = ⟪f i t,f i p⟫ by linarith,
    show ⟪M.spin (X i) (f i t) (f j p),v⟫ = ⟪f j t,f j p⟫ by linarith,
    mul_add,d.dot,d.dot,two_mul]

end ShortBasis

end SymmetricPair
end
end PolarHeat
