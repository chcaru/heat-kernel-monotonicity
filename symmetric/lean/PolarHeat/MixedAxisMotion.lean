/-
How a mixed rotation moves the flat direction and how its two individual generators commute.
-/
import PolarHeat.RotatedCommutation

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

lemma flat_outside (h : i ≠ j) (p : Fin 2) :
    ⁅M.P (rescaled (X i):T),M.P (f j p)⁆ = 0 := by
  rw [M.flat_gen (d.toDoubleAxes.nonzero _) (d.mem j p),d.dual_other h,zero_smul]

lemma cross_motion (h : i ≠ j) (t p : Fin 2) :
    M.ad ⁅M.P (f i t),M.P (f j p)⁆ (rescaled (X i)) = -M.spin (X i) (f i t) (f j p) := by
  apply M.inj
  rw [M.P_ad (M.bracket_mem ..),M.tangent_comm (d.toDoubleAxes.nonzero _)
    (d.toDoubleAxes.nonzero _) (d.mem i t) (d.mem j p),dual_pair (d.toDoubleAxes.nonzero _),
    d.dual_other h,zero_smul,zero_sub,one_smul,map_neg]

lemma plane_flat (i) (t p : Fin 2) : M.ad ⁅M.P (f i t),M.P (f i p)⁆ (rescaled (X i)) = 0 := by
  rw [← M.gen_pair (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _)
    (d.mem i t) (d.mem i p) (d.toDoubleAxes.twice i),
    M.fixed_flat (d.toDoubleAxes.nonzero _) (d.mem i t) (d.mem i p) (d.toDoubleAxes.twice i)]

end ShortSix

end SymmetricPair
end
end PolarHeat
