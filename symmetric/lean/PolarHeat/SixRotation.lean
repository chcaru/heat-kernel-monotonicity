/-
Standard rotation tensors on the six directions, with the curvature sign fixed.
-/
import PolarHeat.SixPlaneAction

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

variable [FiniteDimensional ℝ T]

lemma rotation (i j k : Fin 3) (t p c : Fin 2) :
    M.ad ⁅M.P (f i t),M.P (f j p)⁆ (f k c) =
      (if (i,t) = (k,c) then f j p else 0) - (if (j,p) = (k,c) then f i t else 0) := by
  by_cases h : i = j
  · subst j
    by_cases g : i = k
    · subst k;simp [d.plane_pair]
    simp [d.central_zero g t p (d.mem k c),g]
  by_cases g : i = k
  · subst k;simp [d.cross_same h,Ne.symm h]
  by_cases e : j = k
  · subst k
    rw [Bracket.flip,M.ad_neg,d.cross_same (Ne.symm h)]
    simp [h]
  simp [d.cross_third h g e,g,e]

end ShortSix

end SymmetricPair
end
end PolarHeat
