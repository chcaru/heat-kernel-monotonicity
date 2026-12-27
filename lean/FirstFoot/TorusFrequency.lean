/-
Plane waves on the unit cube. Translating the function multiplies
the Fourier coefficient by one explicit phase.
-/
import FirstFoot.TorusDirections

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

variable {f : Vec n → ℂ}

def rate (q : Fin n → ℤ) (v : Vec n) := ∑ i, Weyl.freq (q i) * (v i:ℂ)

def coefficient (q : Fin n → ℤ) (f : Vec n → ℂ) :=
  ∫ x, f x * conj (Weyl.wave q x) ∂cube n

theorem rate_unit (q : Fin n → ℤ) (i : Fin n) : rate q (unit i) = Weyl.freq (q i) := by
  rw [rate,sum_eq_single i]
  · simp [unit]
  · intro j _ h
    simp [unit,Pi.single_eq_of_ne h]
  · simp

theorem rate_ones (q : Fin n → ℤ) : rate q 1 = Weyl.freq (∑ i, q i) := by
  simp [rate,Weyl.freq,Int.cast_sum,mul_sum]

theorem wave_shift (q : Fin n → ℤ) (v x : Vec n) :
    Weyl.wave q (v+x) = Weyl.wave q v * Weyl.wave q x := by
  simp only [Weyl.wave,Weyl.oscillation,Pi.add_apply,Complex.ofReal_add,mul_add,
    Complex.exp_add,prod_mul_distrib]

theorem wave_period (q : Fin n → ℤ) : Periodic (Weyl.wave q) := by
  intro k x
  have h : Weyl.wave q (integerMap n k) = 1 := by
    refine prod_eq_one fun i _ => ?_
    change Complex.exp (Weyl.freq (q i) * (((k i:ℤ):ℝ):ℂ)) = 1
    rw [Complex.ofReal_intCast,mul_comm,Complex.exp_int_mul,osc_period,one_zpow]
  rw [wave_shift,h,one_mul]

theorem wave_line (q : Fin n → ℤ) (v : Vec n) :
    HasDerivAt (fun s : ℝ => Weyl.wave q (s • v)) (rate q v) 0 := by
  have he : (fun s : ℝ => Weyl.wave q (s • v)) =
      fun s : ℝ => Complex.exp (rate q v * s) := by
    funext s
    simp only [Weyl.wave,rate,Weyl.oscillation,← Complex.exp_sum,Pi.smul_apply,smul_eq_mul,
      Complex.ofReal_mul,sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  simpa using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (rate q v)).cexp)

theorem test_period (hp : Periodic f) (q : Fin n → ℤ) :
    Periodic (fun x => f x * conj (Weyl.wave q x)) := by
  intro k x
  simp only [hp k x,wave_period q k x]

theorem translate_coeff (hp : Periodic f) (q : Fin n → ℤ) (v : Vec n) :
    coefficient q (fun x => f (v+x)) = Weyl.wave q v * coefficient q f := by
  have he : Weyl.wave q v * conj (Weyl.wave q v) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_norm]
    simp
  unfold coefficient
  rw [← translate (test_period hp q) v,← integral_const_mul]
  simp only [wave_shift,map_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm (Weyl.wave _ _),← mul_assoc (Weyl.wave _ _),he,one_mul]

end
end HeatKernel.FirstFoot.Torus
