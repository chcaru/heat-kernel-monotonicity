/-
Exponential decay on a neighborhood of any nonidentity point. Keep
one exponential factor after dividing by an arbitrary power of time.
-/
import CommonRay.Large

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {t a : ℝ} {X : Mat n}

def damp (a t : ℝ) := exp (-a/t)

theorem damp_pos (a t : ℝ) : 0 < damp a t := exp_pos _

theorem damp_double (a t : ℝ) : damp (2*a) t = damp a t ^ 2 := by
  rw [damp,damp,sq,← exp_add]
  congr 1
  ring

theorem damped_heat (hn : 0 < n) (g : SU n) (hg : g ≠ 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, Tendsto
      (fun p : ℝ × SU n => density p.1 p.2 / (p.1^k * damp a p.1))
      ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0) := by
  have hd := frameCost_pos n
  have hp : 0 < MatrixHeat.gap g := lt_of_le_of_ne (gap_nonneg g) fun h =>
    hg (gap_zero g h.symm)
  let b := MatrixHeat.gap g / (24 * frameCost n)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,fun k => ?_⟩
  have hl := ((damped_diagonal hn k hb).comp half_time).comp (tendsto_fst (g := 𝓝 g))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p ht
    exact div_nonneg (density_nonneg hn ht _) (mul_nonneg
      (pow_nonneg (Set.mem_Ioi.mp ht).le _) (damp_pos _ _).le)
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually ((gap_cont.tendsto g).eventually
      (lt_mem_nhds (half_lt_self hp)))] with p ht he
  have ht' : 0 < p.1 := ht
  have hx : b / (p.1/2) + b/p.1 ≤ MatrixHeat.gap p.2 / (4 * frameCost n * p.1) := by
    change MatrixHeat.gap g / 2 < MatrixHeat.gap p.2 at he
    unfold b
    field_simp
    linarith
  rw [Function.comp_apply,Function.comp_apply,div_mul_eq_div_div,div_right_comm]
  have hu : density p.1 p.2 / damp b p.1 ≤
      density (p.1/2) (1:SU n) * exp (frameCost n * (p.1/2) - b/(p.1/2)) := by
    rw [div_le_iff₀ (damp_pos _ _),damp,mul_assoc,← exp_add]
    exact (gaussian_time hn ht' p.2).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by rw [neg_div]; linarith)) (density_nonneg hn (half_pos ht') 1))
  exact div_le_div₀ (mul_nonneg (density_nonneg hn (half_pos ht') 1) (exp_pos _).le)
    hu (pow_pos (half_pos ht') k) (pow_le_pow_left₀ (half_pos ht').le (half_lt_self ht').le k)

theorem early_heat (hn : 0 < n) (g : SU n) (hg : g ≠ 1) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun p : ℝ × SU n => density p.1 p.2 / damp a p.1)
      ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0) := by
  obtain ⟨a,ha,he⟩ := damped_heat hn g hg
  exact ⟨a,ha,by simpa only [pow_zero,one_mul] using he 0⟩

theorem early_velocity (hn : 0 < n) (hX : Tangent X) (g : SU n) (hg : g ≠ 1) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun p : ℝ × SU n => velocity hn X p.1 p.2 / damp a p.1)
      ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0) := by
  obtain ⟨a,ha,he⟩ := damped_heat hn g hg
  obtain ⟨A,hA⟩ := slow_diagonal hn
  refine ⟨a/2,half_pos ha,?_⟩
  let D := n^2-1
  have hl := (((hA.comp (tendsto_fst (g := 𝓝 g))).const_mul (4*cost X)).mul
    (he (D+1))).sqrt
  rw [mul_zero,Real.sqrt_zero] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p ht
  have ht' : 0 < p.1 := ht
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  rw [Function.comp_apply,pow_succ p.1 D,div_pow,← damp_double,show 2*(a/2) = a by ring]
  refine (div_le_div_of_nonneg_right (gradient hn ht' hX p.2) (damp_pos _ _).le).trans_eq ?_
  have hh := damp_pos a p.1
  unfold D
  field_simp

end
end HeatKernel.FirstFoot.CommonRay
