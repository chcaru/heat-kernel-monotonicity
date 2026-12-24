/-
Adjacent products on the opposite axis are positive and have the right multiplier.
-/
import FirstFoot.SampleTwist
import FirstFoot.SampleBilinear

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {Y Z : ℤ → ℝ} {m n r : ℕ} {c T a : ℝ}

def opposite (hy : Tails Y) (hz : Tails Z) (c a : ℝ) (z : ℂ) :=
  (a:ℂ) * (canon hy c (z+halfTurn) * canon hz c (z+halfTurn))

theorem opposite_pos (hy : Tails Y) (hz : Tails Z) (ha : 0 < a) (c x : ℝ) :
    0 < (opposite hy hz c a (pt x π)).re := by
  have hx : pt x π + halfTurn = (x:ℂ)+turn := by unfold pt halfTurn turn; ring
  have hr : Rolls (canon hy c) := rolls_series _ _
  have hs : Rolls (canon hz c) := rolls_series _ _
  rw [opposite,hx,hr.step,hs.step,canon_real,canon_real,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_pos ha (mul_pos (radial_pos _ _ _) (radial_pos _ _ _))

theorem opposite_multiplier (hy : Tails Y) (hz : Tails Z)
    (hY : OrderedLift m T Y) (hZ : OrderedLift r T Z) (hn : m+r = 2*n)
    (c a : ℝ) : ∃ b : ℂ, Multiplier (opposite hy hz c a) (2*n) T b := by
  obtain ⟨u,_,hu⟩ := canon_multiplier hy hY c
  obtain ⟨v,_,hv⟩ := canon_multiplier hz hZ c
  refine ⟨(u:ℂ)*v*Complex.exp (((2*n:ℕ):ℂ)*halfTurn),fun z => ?_⟩
  rw [opposite,opposite,add_right_comm z ((2*T:ℝ):ℂ) halfTurn,hu,hv]
  have he : Complex.exp ((m:ℂ)*(z+halfTurn)) * Complex.exp (r*(z+halfTurn)) =
      Complex.exp (((2*n:ℕ):ℂ)*halfTurn)*Complex.exp (((2*n:ℕ):ℂ)*z) := by
    rw [← Complex.exp_add,← Complex.exp_add,← hn,Nat.cast_add]
    congr 1
    ring
  linear_combination (a:ℂ)*u*v*canon hy c (z+halfTurn)*canon hz c (z+halfTurn)*he

theorem opposite_series (hy : Tails Y) (hz : Tails Z) (c a : ℝ) (z : ℂ) :
    series c (twist (a • conv (hy.law c).mass (hz.law c).mass)) z =
      opposite hy hz c a z := by
  rw [series_twist,series_scale,series_mul (law_rapid _ _) (law_rapid _ _)]
  rfl

end Sampling

end
end HeatKernel.FirstFoot
