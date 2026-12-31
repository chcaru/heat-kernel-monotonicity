/-
The mixed curvature rotates precisely the chosen pair of short-root directions.
-/
import PolarHeat.MixedAxisJacobi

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

omit [FiniteDimensional ℝ T] in
lemma cross_jac (h : i ≠ j) (t p : Fin 2) (z : T) :
    M.ad ⁅M.P (f i t),M.P (f j p)⁆ z =
      - M.jac z (rescaled (X i)) (M.spin (X i) (f i t) (f j p)) := by
  have a := M.flat_spin (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _)
    (d.mem i t) (d.mem j p) (rescaled (X i))
  rw [dual_pair (d.toDoubleAxes.nonzero _),d.dual_other h,one_smul,zero_smul,add_zero] at a
  change _ = - M.ad ⁅M.P (rescaled (X i):T),M.P (M.spin (X i) (f i t) (f j p))⁆ z
  rw [a,M.ad_neg,neg_neg]

lemma cross_same (h : i ≠ j) (t p c : Fin 2) :
    M.ad ⁅M.P (f i t),M.P (f j p)⁆ (f i c) = if t = c then f j p else 0 := by
  rw [d.cross_jac h,d.jac_pair h (d.mem i t) (d.mem j p) (d.mem i c)]
  by_cases e : t = c
  · subst c;rw [if_pos rfl,d.across_self h t (d.mem j p),neg_neg]
  rw [if_neg e,d.across_mate h (Ne.symm e) (d.mem j p),neg_zero]

omit [FiniteDimensional ℝ T] in
lemma cross_third (h : i ≠ j) (g : i ≠ k) (e : j ≠ k) (t p c : Fin 2) :
    M.ad ⁅M.P (f i t),M.P (f j p)⁆ (f k c) = 0 := by
  rw [d.cross_jac h,d.jac_third h g e (d.mem i t) (d.mem j p) (d.mem k c),neg_zero]

end ShortSix

end SymmetricPair
end
end PolarHeat
