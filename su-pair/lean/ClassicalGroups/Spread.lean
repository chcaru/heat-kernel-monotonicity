/-
The centered Weyl energy increases under expansion of consecutive gaps.
-/
import ClassicalGroups.Labels
import FirstFoot.TorusLaplacian
import FirstFoot.WeylTrivial

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open Gaussian Lattice

def spread (m : Fin n → ℤ) := ∑ i, ∑ j, ((m i:ℝ) - (m j:ℝ))^2

theorem spread_eq (hn : 0 < n) (m : Fin n → ℤ) :
    spread m = 2*n*(casimir m + rhoSq n) := by
  simp only [spread,casimir,squares,Int.cast_sum,sub_sq,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem expand_nonneg {m d : Fin n → ℤ} (hm : Monotone m) (hd : Monotone d) (i j : Fin n) :
    ((m i:ℝ) - m j)^2 + ((d i:ℝ) - d j)^2 ≤
      (((m i + d i : ℤ):ℝ) - (m j + d j : ℤ))^2 := by
  push_cast
  have h : 0 ≤ ((m i:ℝ) - m j) * ((d i:ℝ) - d j) := by
    rcases le_total i j with hij|hij
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hm hij))
        (sub_nonpos.mpr (by exact_mod_cast hd hij))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm hij))
        (sub_nonneg.mpr (by exact_mod_cast hd hij))
  linarith

theorem expand_lower (hn : 0 < n) {m d : Fin n → ℤ} (hm : Monotone m) (hd : Monotone d) :
    2*n*casimir m + spread d ≤ 2*n*casimir (m + d) := by
  have h : spread m + spread d ≤ spread (m + d) := by
    simp only [spread,← Finset.sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => expand_nonneg hm hd i j
  rw [spread_eq hn m,spread_eq hn (m + d)] at h
  linarith

theorem rigid (hn : 0 < n) {m d : Fin n → ℤ} (hm : Monotone m) (hd : Monotone d)
    (he : casimir (m+d) ≤ casimir m) : ∃ z : ℤ, ∀ i, d i = z := by
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(n:ℝ) by positivity)
  have hz : spread d ≤ 0 := by linarith [expand_lower hn hm hd]
  let b : Fin n := ⟨0,hn⟩
  refine ⟨d b,fun i => ?_⟩
  have hs : ((d i:ℝ)-d b)^2 ≤ spread d := calc
    _ ≤ ∑ j, ((d i:ℝ)-d j)^2 := single_le_sum (fun j _ => sq_nonneg _) (mem_univ b)
    _ ≤ spread d := single_le_sum (f := fun j => ∑ k, ((d j:ℝ)-d k)^2)
      (fun j _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ i)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hs.trans hz) (sq_nonneg _)))


theorem energy_shift (hn : 0 < n) (m : Fin n → ℤ) (c : ℤ) :
    casimir (fun i => m i + c) = casimir m := by
  have h : spread (fun i => m i + c) = spread m := by simp [spread]
  rw [spread_eq hn,spread_eq hn] at h
  exact add_right_cancel (mul_left_cancel₀ (by positivity) h)

theorem expand_ge (hn : 0 < n) {m d : Fin n → ℤ} (hm : Monotone m) (hd : Monotone d) :
    casimir m ≤ casimir (m + d) := by
  by_contra! h
  obtain ⟨c,hc⟩ := rigid hn hm hd h.le
  have hh : m + d = fun i => m i + c := funext fun i => by rw [Pi.add_apply,hc]
  rw [hh,energy_shift hn] at h
  exact lt_irrefl _ h
end
end HeatKernel.FirstFoot.Transitions
