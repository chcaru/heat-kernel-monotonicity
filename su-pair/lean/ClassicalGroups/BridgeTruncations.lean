/-
Finite lattice truncations with exact equations and uniform estimates independent of the cutoff.
-/
import ClassicalGroups.BridgeError

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


def cut (a c : ℝ) (s : Finset (Fiber n 0)) : Field n :=
  fun t x => ∑ v ∈ s, diff a c v t x

theorem cut_solution (a c : ℝ) (s : Finset (Fiber n 0)) : Solution (cut a c s) :=
  Solution.sum s fun v => (equation 1 0 v.val).sub (equation a c _)

theorem centerable (a c : ℝ) (s : Finset (Fiber n 0)) : CanCenter (cut a c s) := by
  intro t ht y hp
  have he : cut a c s t y = scale t y * cut a c s t (centered y) := by
    rw [cut,cut,mul_sum]
    exact sum_congr rfl fun v _ => by
      rw [diff,diff,image_centered 1 0 v,image_centered a c v,mul_sub]
  have hh : 0 < scale t y := exp_pos _
  have hl : scale t y ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)) ht.le)
  rw [he] at hp ⊢
  exact mul_le_of_le_one_left (pos_of_mul_pos_right hp hh.le).le hl

variable {l : ℝ}

theorem cut_continuous (a c : ℝ) (s : Finset (Fiber n 0)) (hl : 0 < l) :
    ContinuousOn (quotient (cut a c s)) (slab n l T) := by
  intro z hz
  have ht := hl.trans_le hz.1.1
  apply ContinuousAt.continuousWithinAt
  have hd (a c : ℝ) (v : Fiber n 0) :
      ContinuousAt (fun u : ℝ × Vec n => image a c v.val u.1 u.2) z := by
    simp only [image,det,Matrix.det_apply']
    simp only [Matrix.of_apply,table,f,factor,shift,span]
    fun_prop (disch := exact ht.ne')
  unfold quotient cut diff weight
  fun_prop (disch := positivity)

theorem starting (p : Panel a c T) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    ∃ l ∈ Set.Ioc (0:ℝ) T, ∀ (s : Finset (Fiber n 0)) (x : Vec n), Alcove x →
      quotient (cut a c s) (l,x) ≤ ε := by
  let C := ∑' v : Fiber n 0, total a T v
  have hm := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(n^2+1:ℕ)) (rate n 1)
    (rate_pos hn zero_lt_one)
  have hh : Tendsto (fun t => exp (-(rate n t))*C/weight n t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (hm.comp tendsto_inv_nhdsGT_zero).mul_const C
    rw [zero_mul] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_apply,rpow_natCast,weight,rate,inv_pow];ring_nf
  obtain ⟨l,hl,hb⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) T from
    Ioc_mem_nhdsGT p.pos).and (hh.eventually (gt_mem_nhds he))).exists
  refine ⟨l,hl,fun s x hx => le_trans ?_ (le_of_lt hb)⟩
  have ht := hl.1
  refine div_le_div_of_nonneg_right ?_ (by unfold weight;positivity)
  change ∑ v ∈ s, diff a c v l x ≤ exp (-(rate n l))*C
  refine (sum_le_sum (fun i _ => (le_abs_self _).trans (diff_bound p hn ht hl.2 hx i))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((total_sum hn a p.pos).sum_le_tsum s
    (fun v _ => total_nn a T v)) (exp_pos _).le
end
end HeatKernel.FirstFoot.Bridge
