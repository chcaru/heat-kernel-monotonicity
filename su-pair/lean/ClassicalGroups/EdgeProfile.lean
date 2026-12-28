/-
The moving edge profile in C³ and its unscaled correction, for the actual Haar-normalized heat kernel.
-/
import ClassicalGroups.RealExpansion

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def cauchy (k : ℕ) := (k.factorial:ℝ)*128^k*(14+big)

theorem cauchy_pos (k : ℕ) : 0 < cauchy k := by
  have := big_pos
  unfold cauchy
  positivity

theorem main_error (w : Domain m T z) (h : |D| ≤ 1/64) (k : ℕ) :
    |iteratedDeriv k (mainError m T z) D| ≤ cauchy k / m := by
  have hm := w.rank
  have hd : |D| < 1/32 := by linarith
  have he : mainError m T z = fun x => (adjust z x+residue m T z x)/m := by
    funext x
    rw [mainError,residue]
    field_simp
    ring
  rw [he,iteratedDeriv_div_const,iteratedDeriv_fun_add (adj_reg w.toScale hd).contDiffAt
    (res_reg w hd).contDiffAt,abs_div,abs_of_pos (by positivity : 0 < (m:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (adj_bound w.toScale h k) (res_bound w h k)).trans ?_)
  have hb := mul_le_of_le_one_right big_pos.le w.uniform
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (k.factorial:ℝ))) (by positivity))).trans_eq ?_
  rw [cauchy,div_pow,one_pow,div_div_eq_mul_div,div_div_eq_mul_div]
  ring

theorem unscaled_error (w : Domain m T z) (h : |D| ≤ 1/64) (k : ℕ) :
    |iteratedDeriv k (residue m T z) D| ≤ cauchy k * delta m z := by
  refine (res_bound w h k).trans ?_
  have := delta_positive w.toScale
  rw [cauchy,div_pow,one_pow]
  rw [div_div_eq_mul_div,div_one]
  linarith only [show 0 ≤ (k.factorial:ℝ) * 128^k * delta m z by positivity]

/-- Scale T = mz/2 means heat time 2π²/(mz). Positive τ = z-4 can shrink
all the way to η. Both derivatives and values are estimated uniformly. -/
theorem edge_profile :
    ∃ C > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, 4+eta m ≤ z → z ≤ 12 →
      0 < delta m z ∧ delta m z ≤ 1/(32*log m) ∧
      ∀ D ∈ Set.Icc (0:ℝ) (1/64), 0 < K m (m*z/2) D ∧
        AnalyticAt ℝ (profileLog m (m*z/2)) D ∧
        ∀ k : ℕ, k ≤ 3 →
          |iteratedDeriv k (mainError m (m*z/2) z) D| ≤ C/m ∧
          |iteratedDeriv k (residue m (m*z/2) z) D| ≤ C * delta m z := by
  let C := ∑ k ∈ range 4, cauchy k
  have hc (k : ℕ) (hk : k ≤ 3) : cauchy k ≤ C :=
    single_le_sum (fun i _ => (cauchy_pos i).le) (mem_range.mpr (by omega))
  refine ⟨C,(cauchy_pos 0).trans_le (hc _ (by decide)),?_⟩
  filter_upwards [eventually_all] with m hm
  intro z hl hu
  have w := hm z hl hu
  refine ⟨delta_positive w.toScale,delta_upper w.toRange,?_⟩
  intro D hD
  have hd : |D| ≤ 1/64 := by rw [abs_of_nonneg hD.1];exact hD.2
  refine ⟨kernel_positive w (by linarith),log_reg w (by linarith),?_⟩
  intro k hk
  exact ⟨(main_error w hd k).trans (div_le_div_of_nonneg_right (hc k hk) (by positivity)),
    (unscaled_error w hd k).trans (mul_le_mul_of_nonneg_right (hc k hk) (delta_positive w.toScale).le)⟩
end
end HeatKernel.FirstFoot.Layer
