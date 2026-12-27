/-
The finite Fourier average over 0,...,n−1 selects the unshifted winding.
-/
import FirstFoot.WeylFourier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Complex (I)

def root (j : Fin n) := oscillation 1 (j.val/(n:ℝ))

theorem root_pow (j : Fin n) (k : ℕ) :
    oscillation (k:ℤ) (j.val/(n:ℝ)) = root j ^ k := by
  simp only [root,oscillation,freq,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem root_order (j : Fin n) : root j ^ n = 1 := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_le j.val |>.trans_lt j.isLt).ne'
  rw [← root_pow,oscillation,← osc_period (j.val:ℤ)]
  congr 1
  unfold freq
  push_cast
  field_simp

theorem root_ne [NeZero n] (j : Fin n) (hj : j ≠ 0) : root j ≠ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hp : (2*π*I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  intro h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  have he : (j.val:ℝ)/n = k := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    apply mul_left_cancel₀ hp
    simpa only [freq,Int.cast_one,mul_one,mul_comm (k:ℂ)] using hk
  have h0 : (0:ℝ) < k := by
    rw [← he]
    exact div_pos (by exact_mod_cast (Nat.pos_of_ne_zero (show j.val ≠ 0 from fun h => hj (Fin.ext h)))) hn
  have h1 : (k:ℝ) < 1 := by
    rw [← he]
    exact (div_lt_one hn).mpr (by exact_mod_cast j.isLt)
  have : (0:ℤ) < k := by exact_mod_cast h0
  have : k < 1 := by exact_mod_cast h1
  omega

theorem average [NeZero n] (j : Fin n) :
    (∑ h : Fin n, oscillation (h.val:ℤ) (j.val/(n:ℝ))) = if j = 0 then (n:ℂ) else 0 := by
  simp only [root_pow]
  split
  · rename_i hj
    subst j
    simp [root,osc_zero]
  rename_i hj
  rw [Fin.sum_univ_eq_sum_range (fun k => root j ^ k)]
  apply (mul_eq_zero.mp ((geom_sum_mul (root j) n).trans (by rw [root_order,sub_self]))).resolve_right
  exact sub_ne_zero.mpr (root_ne j hj)

end
end HeatKernel.FirstFoot.Weyl
