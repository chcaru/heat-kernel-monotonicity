/-
Rescaling by the leading power and the speed, with the exact factorial ratio.
-/
import ClassicalGroups.PeakJets

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


def weight (m : ℕ) (T : ℝ) :=
  (m.factorial:ℝ)/(2*T)^m/prefactor m T

theorem weight_pos (m : ℕ) (ht : 0 < T) : 0 < weight m T := by
  have := prefactor_pos m ht
  unfold weight;positivity

def adjust (m q : ℕ) := (m.factorial:ℝ)*↑(m+1:ℕ)^q/↑(m+q).factorial

theorem adjust_succ (m q : ℕ) :
    adjust m (q+1) = adjust m q * ((↑(m+q+1:ℕ):ℝ)/↑(m+1:ℕ))⁻¹ := by
  rw [adjust,adjust,← add_assoc,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem adjust_limit (q : ℕ) :
    Tendsto (fun m => adjust m q) atTop (𝓝 1) := by
  induction q with
  | zero =>
    have he (m : ℕ) : adjust m 0 = 1 := by
      rw [adjust,pow_zero,mul_one,add_zero,div_self (by positivity)]
    simp [he]
  | succ q ih =>
    have h := ih.mul ((ratio_limit (q+1)).inv₀ one_ne_zero)
    simp only [adjust_succ,add_assoc]
    simpa only [inv_one,mul_one] using h

def scaled (m : ℕ) (q : ℕ) (f : ℝ → ℝ) :=
  J q f * weight m (selected m) / speed m (selected m)^q

theorem exact_profile (h : Peak (m+1) T) (q : ℕ) :
    J q (profile m T) * weight m T / speed m T^q =
      q.factorial * (-1:ℝ)^q * adjust m q * core m T (m+q) := by
  have hp := prefactor_pos m h.pos
  have ht := h.pos
  rw [J,profile_derivative h.plateau.toWindow,weight,speed,amp,adjust,core,Nat.add_comm q m,
    pow_add,show -2*T = -(2*T) by ring,neg_pow (2*T),neg_pow (2*T),div_pow]
  have he : (-1:ℝ)^m * (-1)^m = 1 := by rw [← mul_pow];simp
  field_simp

  rw [sq,he,one_mul]

abbrev P (m : ℕ) := profile m (selected m)
abbrev H (m : ℕ) := K m (selected m)
abbrev V (m : ℕ) := speed m (selected m)
abbrev Y (m : ℕ) := weight m (selected m)

theorem profile_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun m => scaled m q (P m)) atTop (𝓝 (q.factorial * (-1:ℝ)^q * exp (-1))) := by
  have hh := ((adjust_limit q).const_mul (q.factorial * (-1:ℝ)^q)).mul (core_limit hq)
  rw [mul_one] at hh
  exact hh.congr' (at_peak.mono fun m h => (exact_profile h q).symm)

theorem Vpos (m : ℕ) : 0 < V m := speed_pos _ (selected_pos _)

theorem Ypos (m : ℕ) : 0 < Y m := weight_pos _ (selected_pos _)

theorem mass_limit : Tendsto (fun m => H m 0 * Y m) atTop (𝓝 (exp (-1))) := by
  have hh := (profile_limit (by decide : 0 < 1)).neg
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [at_peak] with m h
  rw [scaled,P,prof_first h,pow_one]
  have := Vpos m
  change -(-V m * H m 0 * Y m / V m) = _
  field_simp
end
end HeatKernel.FirstFoot.EdgeJets
