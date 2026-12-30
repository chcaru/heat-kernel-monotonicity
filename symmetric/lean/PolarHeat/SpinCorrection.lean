/-
In the selected parity class both the cosine product and the sine correction have positive sign.
-/
import PolarHeat.SpinProduct

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {p q : Finset (Fin (n+1))}

open Complex (I)

open scoped Classical

lemma select_sign (p : Finset (Fin (n+1))) :
    1 + (-1:ℂ)^((n+1)/2) * (-1:ℂ)^#p = if selected p then 2 else 0 := by
  rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two #p]
  unfold selected
  rcases Nat.mod_two_eq_zero_or_one ((n+1)/2) with he|he <;>
    rcases Nat.mod_two_eq_zero_or_one #p with hp|hp <;> norm_num [he,hp]

lemma select_phase (he : Even (n+1)) :
    (-1:ℂ)^((n+1)/2) * (2*I)^(n+1) = (2:ℂ)^(n+1) := by
  let k := (n+1)/2
  have ha : n+1 = 2*k := by have := Nat.even_iff.mp he;unfold k;omega
  change (-1:ℂ)^k * _ = _
  rw [mul_pow,mul_left_comm,ha,pow_mul I,Complex.I_sq,← mul_pow]
  norm_num

theorem spin_sum_eq (he : Even (n+1)) (x : V) :
    spinSum r f x = 2^n * (spinCos r f x + spinSin r f x) := by
  have ha := congrArg (fun z : ℂ => (-1:ℂ)^((n+1)/2) * z)
    (spin_alternating (r := r) (f := f) x)
  have ht := congrArg₂ (· + ·) (spin_total (r := r) (f := f) x) ha
  rw [← mul_assoc,select_phase he,mul_sum,← sum_add_distrib,
    ← mul_add,← Complex.ofReal_add] at ht
  have hh (p : Finset (Fin (n+1))) (z : ℂ) :
      z+(-1:ℂ)^((n+1)/2)*((-1:ℂ)^#p*z) = if selected p then 2*z else 0 := by
    rw [← mul_assoc,← one_add_mul,select_sign]
    split <;> simp
  simp_rw [hh,← sum_filter,← mul_sum] at ht
  rw [pow_succ',mul_assoc] at ht
  have hu := congrArg Complex.re (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) ht)
  rw [Complex.re_sum,← Complex.ofReal_ofNat,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re] at hu
  simpa only [wave_real,spinSum,paritySet] using hu

end
end PolarHeat.ClassicalType
