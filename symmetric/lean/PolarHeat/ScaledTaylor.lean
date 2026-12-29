/-
Bound the linear term and the quadratic remainder uniformly over contracting centers.
-/
import PolarHeat.RationalJet

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


namespace Patch

def LinearBound (P : Patch V X) (F : ℝ → X → ℝ) (L : ℝ) :=
  ∃ A ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ b : ℝ, |b| ≤ A ∧ ∀ᶠ z in P.center ε,
    |F ε z.2 - L - b*⟪P.y z.2,P.d⟫| ≤ A*‖P.offset ε z.2‖^2

lemma Taylor (ht : Tangent R P.q P.d) {c : ℝ}
    (hd : ∀ y, linearTerm R P.q P.d y = c * ⟪y,P.d⟫) :
    P.LinearBound (fun ε x => (1-ε)*rational R P.d (P.q+P.y x)) (rational R P.d P.q) := by
  obtain ⟨C,hc,hb⟩ := ht.quadratic
  refine ⟨max (2*|c|) (C*2^2),by positivity,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with ε he
  have hp : 0 < 1-ε := by linarith
  have hi : (1-ε)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp];linarith
  refine ⟨(1-ε)⁻¹*c,le_max_of_le_left ?_,?_⟩
  · rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  have hz : Tendsto (fun z : ℝ × X => (1-ε)⁻¹ • P.offset ε z.2) (P.center ε) (𝓝 0) := by
    simpa using! (P.shrink_offset ε).const_smul ((1-ε)⁻¹)
  filter_upwards [hz.eventually hb] with z he'
  have heq : P.q+P.y z.2 = (1-ε) • (P.q+(1-ε)⁻¹ • P.offset ε z.2) := by
    rw [smul_add,smul_inv_smul₀ hp.ne',offset,sub_smul,one_smul]
    abel
  rw [heq,rational_scale _ _ _ _ hp.ne']
  rw [hd,real_inner_smul_left,inner_offset,mul_left_comm c,← mul_assoc,
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_pow,← mul_assoc C] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_pos.mpr hp).le hi _) hc)) (sq_nonneg _))

end Patch
end
end PolarHeat.Face
