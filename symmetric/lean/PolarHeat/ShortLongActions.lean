/-
The four row-rotation actions on an aligned long-root pair.
-/
import PolarHeat.LongRootAlignment
import PolarHeat.AxisLongSwap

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

lemma plus_left (t : Fin s) : M.spin (X i) (f i t) u = -f j t := by
  rw [d.toThreeAxes.swap_positive (d.toThreeAxes.plus_size l.ne) (by
        rw [inner_add_right,d.ortho l.ne,add_zero,real_inner_self_eq_norm_sq,d.size])
        l.plus (d.mem i t),
      ← l.p t,(d.toThreeAxes.sum l.ne l.plus l.plus_size).reverse _ (d.mem j t)]

lemma plus_right (t : Fin s) : M.spin (X j) (f j t) u = f i t := by
  rw [d.toThreeAxes.swap_positive (d.toThreeAxes.plus_size l.ne) (by
        rw [inner_add_right,d.ortho l.ne.symm,zero_add,real_inner_self_eq_norm_sq,d.size])
        l.plus (d.mem j t),l.p]

lemma minus_left (t : Fin s) : M.spin (X i) (f i t) v = -f j t := by
  rw [d.toThreeAxes.swap_positive (d.toThreeAxes.minus_size l.ne) (by
        rw [inner_sub_right,d.ortho l.ne,sub_zero,real_inner_self_eq_norm_sq,d.size])
        l.minus (d.mem i t),
      ← l.n t,(d.toThreeAxes.difference l.ne l.minus l.minus_size).reverse _ (d.mem j t)]

lemma minus_right (t : Fin s) : M.spin (X j) (f j t) v = -f i t := by
  rw [d.toThreeAxes.swap_negative (d.toThreeAxes.minus_size l.ne) (by
        rw [inner_sub_right,d.ortho l.ne.symm,zero_sub,real_inner_self_eq_norm_sq,d.size])
        l.minus (d.mem j t),l.n]

end ShortBasis

end SymmetricPair
end
end PolarHeat
