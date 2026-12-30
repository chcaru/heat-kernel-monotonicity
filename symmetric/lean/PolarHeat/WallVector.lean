/-
Logarithmic gradient of the outer wall factor at the contracted center.
-/
import PolarHeat.ContractedWeight
import PolarHeat.WallShift

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable {ε : ℝ}

def wallVector (R : ι → Factor V) (q : V) :=
  ∑ i ∈ walls R q, ((R i).m * ⟪(R i).a,q⟫) • (R i).a

lemma wall_ne (hi : |⟪a,q⟫| = 1) (he : 0 < ε) : ⟪a,(-ε) • q⟫ ≠ 0 := by
  rw [real_inner_smul_right]
  exact mul_ne_zero (neg_ne_zero.mpr he.ne') (abs_pos.mp (by rw [hi]; norm_num))

lemma wall_log_near (R : ι → Factor V) (q : V) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 ((-ε) • q), ContDiffAt ℝ ∞ (wallLog R q) z := by
  filter_upwards [wallPoly_near R q he] with z hz
  unfold wallLog
  apply ContDiffAt.sum
  intro i hi
  exact contDiffAt_const.mul ((innerSL ℝ (R i).a).contDiff.contDiffAt.log
    (right_ne_zero_of_mul (hz i hi).ne'))

lemma wall_log_deriv (R : ι → Factor V) (q v : V) (he : 0 < ε) :
    HasDerivAt (fun s : ℝ => wallLog R q ((-ε) • q + s • v))
      (-⟪wallVector R q,v⟫ / (2*ε)) 0 := by
  simp only [wallVector,sum_inner,real_inner_smul_left,← sum_neg_distrib,sum_div,wallLog]
  apply HasDerivAt.fun_sum
  intro i hi
  have hz := wall_ne (mem_walls.mp hi) he
  have hn := congrArg (fun t : ℝ => t^2) (mem_walls.mp hi)
  simp only [sq_abs,one_pow] at hn
  convert ((linear_derivative (R i).a ((-ε) • q) v).log
    (by simpa using hz)).const_mul ((R i).m / 2) using 1 <;> try rfl
  have hw := right_ne_zero_of_mul (show -ε * ⟪(R i).a,q⟫ ≠ 0 by rwa [← real_inner_smul_right])
  rw [zero_smul,add_zero,real_inner_smul_right]
  field_simp
  linear_combination -(R i).m * ⟪(R i).a,v⟫ * hn
end
end PolarHeat.Stratum
