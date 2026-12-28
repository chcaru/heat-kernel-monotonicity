/-
Large scaled times before the logarithmic threshold. Neighboring estimates lose one size at each update.
-/
import ClassicalGroups.DecayTable

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {k : ℕ} {c d : ℝ}

def Wide (n : ℕ) (t : ℝ) := InBand n t ∧ 13.5 ≤ n*t
def Around (n : ℕ) (t : ℝ) (k : ℕ) (c : ℝ) :=
  ∀ j : ℕ, j ≤ n+k → n ≤ j+k → Damp j t c

theorem Wide.ht (h : Wide n t) : 0 < t :=
  pos_of_mul_pos_right (show 0 < n*t by linarith [h.2]) (Nat.cast_nonneg _)

theorem Wide.dimension (h : Wide n t) : 1000 ≤ n := by
  have he := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 9 by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at he
  have hh := (exp_le_exp.mpr (show 9 ≤ n*t-9/2 by linarith [h.2])).trans (count_bound h.1)
  exact_mod_cast (show (1000:ℝ) ≤ n by linarith)

theorem Wide.within (h : Wide n t) {j : ℕ} (hj : n ≤ j+6) :
    49 ≤ j ∧ 13.4 ≤ j*t := by
  have hn := h.dimension
  have h' : (n:ℝ) ≤ j+6 := by exact_mod_cast hj
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by omega,?_⟩
  linarith only [h.2,mul_le_mul_of_nonneg_right h' h.ht.le,
    mul_le_mul_of_nonneg_right hn' h.ht.le]

theorem Wide.propagate (h : Wide n t) (hk : k ≤ 5) (ha : Around n t (k+1) c)
    (hb : Update c d) : Around n t k d := by
  intro j hl hu
  obtain ⟨h1,h2⟩ := h.within (j := j) (by omega)
  exact advance h1 h.ht h2 (ha j (by omega) (by omega))
    (ha (j-1) (by omega) (by omega)) (ha (j+1) (by omega) (by omega)) hb

theorem Wide.decay (h : Wide n t) :
    fraction n t ≤ 0.52*(n*t)*exp (-0.568*(n*t)) := by
  have p : Around n t 6 0.063 := fun j _ hj =>
    initial_loss (by have := h.within hj;omega) h.ht (h.within hj).2
  have p1 := h.propagate (k := 5) (by decide) p raise0
  have p2 := h.propagate (k := 4) (by decide) p1 raise1
  have p3 := h.propagate (k := 3) (by decide) p2 raise2
  have p4 := h.propagate (k := 2) (by decide) p3 raise3
  have p5 := h.propagate (k := 1) (by decide) p4 raise4
  have hn := h.dimension
  convert damp_decay h.1.1 h.ht (by linarith [h.2]) (p5 n (by omega) (by omega))
    (p5 (n-1) (by omega) (by omega)) (p5 (n+1) (by omega) (by omega)) using 1;norm_num


theorem threshold_const : 0.01105 ≤ exp (-(9/2)) := by
  have h : (RatPoint.fixed 11050).le (RatPoint.high costLimit) = true := by decide +kernel
  rw [RatPoint.le_true,fixed_eq] at h
  have hh := h.trans (RatPoint.high_le costLimit (by rw [costLimit_eq];norm_num))
  rw [costLimit_eq] at hh
  norm_num at hh ⊢;exact hh

theorem Wide.payment (h : Wide n t) : 0.0099 ≤ C n t/(n:ℝ)^2 := by
  have hn : 0 < n := by have := h.dimension;omega
  have ht := h.ht
  have he : 0.01105 ≤ n*exp (-(n*t)) := by
    apply threshold_const.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (count_bound h.1) (exp_pos _).le)
    rw [← exp_add];exact le_of_eq (congrArg exp (by ring))
  have hg : fraction n t/(2*(n*t)*n) ≤ 0.00004 := by
    have hh : (1000:ℝ) ≤ n := by exact_mod_cast h.dimension
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h.2,(fraction_lt hn ht).1]
  apply le_trans _ (move_bound hn ht (by linarith [h.2]))
  linarith only [he,hg]
end
end HeatKernel.FirstFoot.Ensemble
