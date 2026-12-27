/-
The Gaussian estimate and the sharp on-diagonal limit imply
locally uniform decay faster than any power away from the identity.
-/
import MatrixHeat.Gaussian
import MatrixHeat.Diagonal

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem damped_limit (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => (√t ^ k)⁻¹ * exp (-a / t)) (𝓝[>] 0) (𝓝 0) := by
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1/2:ℝ)*k) a ha).comp
    tendsto_inv_nhdsGT_zero
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [Function.comp_apply,inv_rpow ht'.le,rpow_mul ht'.le,← sqrt_eq_rpow,rpow_natCast,
    div_eq_mul_inv]

theorem damped_diagonal (hn : 0 < n) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => density t (1 : SU n) * exp (frameCost n * t - a/t) / t^k)
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t => exp (frameCost n * t)) := by fun_prop
  have hl := ((diagonal_limit hn).mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)).mul
    (damped_limit (n^2-1+2*k) ha)
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hs := Real.sqrt_pos_of_pos ht'
  rw [pow_add,pow_mul,Real.sq_sqrt ht'.le,neg_div,exp_neg,exp_sub]
  field_simp

theorem half_time : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).div_const 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos (Set.mem_Ioi.mp ht)

theorem rapid (hn : 0 < n) (k : ℕ) (g : SU n) (hg : g ≠ 1) :
    Tendsto (fun p : ℝ × SU n => density p.1 p.2 / p.1^k)
      ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0) := by
  have hd := frameCost_pos n
  have hp : 0 < gap g := lt_of_le_of_ne (gap_nonneg g) fun h => hg (gap_zero g h.symm)
  let a := gap g / (16 * frameCost n)
  have ha : 0 < a := by unfold a; positivity
  have hl := ((damped_diagonal hn k ha).comp half_time).comp
    (tendsto_fst (g := 𝓝 g))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p ht
    exact div_nonneg (density_nonneg hn ht _) (pow_nonneg (Set.mem_Ioi.mp ht).le _)
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually ((gap_cont.tendsto g).eventually
      (lt_mem_nhds (half_lt_self hp)))] with p ht h
  have ht' : 0 < p.1 := ht
  have hx : a / (p.1/2) ≤ gap p.2 / (4 * frameCost n * p.1) := by
    unfold a
    field_simp
    linarith
  refine div_le_div₀ (mul_nonneg (density_nonneg hn (half_pos ht') 1) (exp_pos _).le)
    ((gaussian_time hn ht' p.2).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_left hx _))
      (density_nonneg hn (half_pos ht') 1))) (pow_pos (half_pos ht') k)
    (pow_le_pow_left₀ (half_pos ht').le (half_lt_self ht').le k)

theorem off_pole (hn : 0 < n) : Geometric.OffPole (density (n := n)) := by
  intro g h
  simpa only [pow_zero,div_one] using rapid hn 0 g h

end
end HeatKernel.FirstFoot.MatrixHeat
