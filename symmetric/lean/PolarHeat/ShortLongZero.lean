/-
Off-axis short generators annihilate both long-root lines.
-/
import PolarHeat.ShortLongActions
import PolarHeat.MixedThirdAxis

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

lemma plus_third (hki : k ≠ i) (hkj : k ≠ j) (t : Fin s) :
    M.spin (X k) (f k t) u = 0 := by
  have ne := (M.axis_string d.pos d.gap (d.size i) (d.size j) (d.ortho l.ne)).left
  rw [M.spin_swap (d.toThreeAxes.nonzero _) ne (d.mem k t) l.plus,
    d.toThreeAxes.sum_zero l.ne hki.symm hkj.symm l.plus (d.mem k t)]
  apply d.gap
  rw [norm_add_sq_real,d.size,inner_add_right,d.ortho hki,d.ortho hkj,
    d.toThreeAxes.plus_size l.ne]
  linarith [d.pos]

lemma minus_third (hki : k ≠ i) (hkj : k ≠ j) (t : Fin s) :
    M.spin (X k) (f k t) v = 0 := by
  have ne : X i-X j ≠ 0 := by
    intro e
    have he := d.toThreeAxes.minus_size l.ne
    rw [e,norm_zero] at he
    linarith [d.pos]
  rw [M.spin_swap (d.toThreeAxes.nonzero _) ne (d.mem k t) l.minus,
    d.toThreeAxes.minus_zero l.ne hki.symm hkj.symm l.minus (d.mem k t)]
  apply d.gap
  rw [norm_add_sq_real,d.size,inner_sub_right,d.ortho hki,d.ortho hkj,
    d.toThreeAxes.minus_size l.ne]
  linarith [d.pos]

end ShortBasis

end SymmetricPair
end
end PolarHeat
