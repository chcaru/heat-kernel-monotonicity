/-
The single stabilizer element at a chosen axis has the two required rotation identities.
-/
import PolarHeat.MixedAxisMotion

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

lemma generator_comm (h : i ≠ j) (t p : Fin 2) :
    ⁅⁅M.P (f i t),M.P (f j p)⁆,M.gen (X i) (f i t)⁆ = 0 := by
  have h1 : M.spin (X i) (f i t) (M.spin (X i) (f i t) (rescaled (X i))) =
      -(rescaled (X i):T) := by rw [d.spin_axis,d.spin_self]
  have e := M.rotated_commute (M.gen_mem (X i) (f i t)) h1 (d.across_self h t (d.mem j p))
    (d.flat_outside h p)
  change ⁅M.P (M.spin (X i) (f i t) (rescaled (X i))),M.P (M.spin (X i) (f i t) (f j p))⁆ = 0 at e
  rw [d.spin_axis] at e
  rw [gen,M.ad_derive (M.bracket_mem ..),d.cross_motion h,d.cross_same h,if_pos rfl,
    map_neg,Bracket.neg_left,Bracket.flip _ (M.P (f i t)),e,neg_zero,d.flat_outside h,add_zero,neg_zero]

omit [FiniteDimensional ℝ T] in
lemma generator_twice (i) {t p : Fin 2} (h : t ≠ p) :
    ⁅⁅M.P (f i t),M.P (f i p)⁆,⁅⁅M.P (f i t),M.P (f i p)⁆,M.gen (X i) (f i p)⁆⁆ =
      -M.gen (X i) (f i p) := by
  rw [gen,M.ad_derive (M.bracket_mem ..),d.plane_flat,map_zero,Bracket.zero_left,
    zero_add,d.plane_pair,if_neg h,if_pos rfl,zero_sub,map_neg,Bracket.neg_right,
    Bracket.neg_right,M.ad_derive (M.bracket_mem ..),d.plane_flat,map_zero,Bracket.zero_left,
    zero_add,d.plane_pair,if_neg h.symm,if_pos rfl,sub_zero]

end ShortSix

end SymmetricPair
end
end PolarHeat
