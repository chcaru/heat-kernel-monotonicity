/-
Detailed balance for the scaled monomials. This gives the Jacobi
moment recursion without any integration across a chamber wall.
-/
import ClassicalGroups.Moments

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

def gram (m k : ℕ) := G.mean fun x => G.q m x * G.q k x

theorem gram_eq (m k : ℕ) :
    G.gram m k = G.scale m * G.scale k * G.moment (m+k) := by
  rw [gram, moment,← mean_smul]
  congr 1
  funext x
  rw [q,q,pow_add]
  ring

theorem gram_comm (m k : ℕ) : G.gram m k = G.gram k m := by
  rw [gram_eq,gram_eq,add_comm k m,mul_comm (G.scale m)]

theorem scale_rate (m : ℕ) :
    G.rate m * G.scale (m-1) = m * ((m:ℝ)-1+G.alpha) * G.scale m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one, scale_step,rate]
    push_cast
    have := G.alpha_pos
    field_simp
    ring

theorem moment_rate (m k : ℕ) :
    (G.rate m - G.rate k) * G.moment (m+k) =
    (m*((m:ℝ)-1+G.alpha)-k*((k:ℝ)-1+G.alpha)) * G.moment (m+k-1) := by
  by_cases h : m+k = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp
  have hh := G.moment_step (m+k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ m+k by omega), Nat.cast_sub (show 1 ≤ m+k by omega),
    Nat.cast_one, Nat.cast_add] at hh
  rw [rate,rate]
  linear_combination ((m:ℝ)-k) * hh

theorem lower_gram (m k : ℕ) : G.rate m * G.gram (m-1) k =
    m * ((m:ℝ)-1+G.alpha) * G.scale m * G.scale k * G.moment (m+k-1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [gram_eq, ← mul_assoc, ← mul_assoc, scale_rate,
      show m+1-1+k = m+1+k-1 by omega]

theorem balance (m k : ℕ) :
    G.rate m * G.gram (m-1) k - G.rate k * G.gram m (k-1) =
    (G.rate m - G.rate k) * G.gram m k := by
  rw [G.gram_comm m (k-1),lower_gram,lower_gram,gram_eq,add_comm k m]
  linear_combination -G.scale m * G.scale k * G.moment_rate m k

theorem gram_limit (k : ℕ) : Tendsto (fun m => G.gram m k) atTop (𝓝 (G.scale k)) := by
  induction k with
  | zero =>
    have h (m : ℕ) : G.gram m 0 = G.scale 0 := by
      rw [gram_eq,Nat.add_zero,mul_right_comm,normalized,one_mul]
    simp_rw [h]
    exact tendsto_const_nhds
  | succ k ih =>
    have h (m : ℕ) : G.gram m (k+1) =
        G.gram m k * ((m + (k:ℝ)+G.alpha) / (m + k+G.shift+1)) *
        ((k + (G.shift:ℝ)+1) / (k + G.alpha)) := by
      rw [gram_eq,gram_eq,scale_step,← add_assoc]
      have he := G.moment_step (m+k)
      push_cast at he
      rw [show G.moment (m + k + 1) = _ from (eq_div_iff (by positivity)).mpr
        ((mul_comm ..).trans he)]
      ring
    have hl : Tendsto (fun m : ℕ => (m + (k:ℝ)+G.alpha) / (m+k+G.shift+1)) atTop (𝓝 1) := by
      have hm : Tendsto (fun m : ℕ => (m:ℝ)+k+G.shift+1) atTop atTop :=
        tendsto_atTop_mono (fun m => by grind [Nat.cast_nonneg]) tendsto_natCast_atTop_atTop
      have hh := (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := G.alpha - G.shift - 1)).div_atTop hm)
      rw [add_zero] at hh
      refine hh.congr fun m => ?_
      field_simp
      ring
    simp_rw [h]
    rw [scale_step]
    simpa only [mul_one] using (ih.mul hl).mul_const (((k:ℝ)+G.shift+1) / (k + G.alpha))
end Family
end
end HeatKernel.ClassicalGroups
