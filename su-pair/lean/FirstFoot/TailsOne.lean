/-
The cumulative probabilities centered at label one.
-/
import FirstFoot.TiltLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

def stepOne (i : ℤ) : ℝ := if 0 < i then 1 else 0

theorem IntegerLaw.tails_one (p : IntegerLaw) :
    HasSum (fun i => stepOne i - p.cdf i) (p.mean-1) := by
  refine (p.tails.sub (hasSum_ite_eq (0:ℤ) (1:ℝ))).congr_fun fun i => ?_
  unfold stepOne
  split_ifs <;> first | omega | ring

theorem tends_one {a : ℤ → ℝ} (hs : Summable fun i => stepOne i - a i) :
    Tendsto a atTop (𝓝 1) := by
  have he := hs.tendsto_cofinite_zero.mono_left (atTop_le_cofinite (α := ℤ))
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub he
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℤ)] with i hi
  simp [stepOne,hi]

theorem IntegerLaw.cdf_limit (p : IntegerLaw) : Tendsto p.cdf atTop (𝓝 1) :=
  tends_one p.tails_one.summable

def vacancy (Y : ℤ → ℝ) (x : ℝ) (j : ℤ) := 1/(1+exp (x-Y j))

theorem vacancy_bounds (Y : ℤ → ℝ) (x : ℝ) (j : ℤ) :
    0 < vacancy Y x j ∧ vacancy Y x j ≤ 1 :=
  ⟨by unfold vacancy; positivity,one_div_le_one_div_of_le zero_lt_one
    (le_add_of_nonneg_right (exp_pos _).le) |>.trans (by norm_num)⟩

theorem vacancy_eq (Y : ℤ → ℝ) (x : ℝ) (j : ℤ) :
    stepOne j - vacancy Y x j = tiltTerm Y x j := by
  rcases le_or_gt j 0 with hj|hj
  · rw [stepOne,if_neg hj.not_gt,vacancy,tilt_neg hj,← neg_sub (Y j) x,exp_neg]
    field_simp
    ring
  rw [stepOne,if_pos hj,vacancy,tilt_pos hj]
  field_simp
  ring

theorem vacancy_limit {Y : ℤ → ℝ} {n : ℕ} {T : ℝ} (hr : OrderedLift n T Y)
    (ht : 0 < T) (x : ℝ) : Tendsto (vacancy Y x) atTop (𝓝 1) :=
  tends_one ((hr.tilt_sum ht x).congr fun j => (vacancy_eq Y x j).symm)

end
end HeatKernel.FirstFoot
