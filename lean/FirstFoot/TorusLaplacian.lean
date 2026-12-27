/-
The multiplier for the conjugated radial heat operator. It is
invariant under integer shifts and permutations of the frequencies.
-/
import FirstFoot.TorusPartial

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Complex (I)

theorem freq_sq (k : ℤ) : Weyl.freq k ^ 2 = -(4 * (π:ℂ)^2) * (k:ℂ)^2 := by
  rw [Weyl.freq,mul_pow,mul_pow,Complex.I_sq]
  ring

theorem multiplier (q : Fin n → ℤ) :
    ((∑ i : Fin n, rate q (unit i)^2) - rate q 1 ^ 2 / n) / (4 * (π:ℂ)^2)
      + (rhoSq n:ℂ) = -(casimir q:ℂ) := by
  have hn : (4 * (π:ℂ)^2) ≠ 0 := mul_ne_zero (by norm_num)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pi_ne_zero))
  simp only [rate_unit,rate_ones,freq_sq,← mul_sum,mul_div_assoc,casimir,squares,
    Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_intCast,
    Complex.ofReal_div,Complex.ofReal_natCast]
  rw [← mul_sub,neg_mul,neg_div,mul_div_cancel_left₀ _ hn]
  ring

theorem casimir_relative (b : Fin n) (q : Fin n → ℤ) :
    casimir (relative b q) = casimir q := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by have := b.isLt; omega : n ≠ 0)
  have hs : squares (relative b q) =
      squares q - 2*q b*(∑ i, (q i:ℝ)) + n*(q b:ℝ)^2 := by
    unfold squares relative
    simp only [Int.cast_sub,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
    ring
  simp only [casimir,hs,relative,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem casimir_permute (q : Fin n → ℤ) (p : Equiv.Perm (Fin n)) :
    casimir (q ∘ p) = casimir q := by
  have hs : squares (q ∘ p) = squares q := Equiv.sum_comp p (fun i => (q i:ℝ)^2)
  simp only [casimir,hs,Function.comp_apply,Equiv.sum_comp p q]

theorem coefficient_radial {f : Vec n → ℂ} (hf : ContDiff ℝ 2 f) (hp : Periodic f)
    (q : Fin n → ℤ) :
    coefficient q (radial f) = -(casimir q:ℂ) * coefficient q f := by
  have hw : Continuous (fun x => conj (Weyl.wave q x)) := continuous_star.comp (wave_cont q)
  have hi (v : Vec n) : Integrable (fun x => second v f x * conj (Weyl.wave q x)) (cube n) :=
    cube_int ((second_cont hf v).mul hw)
  have hj := integrable_finsetSum univ (fun i _ => hi (unit i))
  have ha := (hj.sub ((hi 1).div_const (n:ℂ))).div_const (4*(π:ℂ)^2)
  have hb := (cube_int (hf.continuous.mul hw)).const_mul (rhoSq n:ℂ)
  simp only [Pi.sub_apply,Pi.mul_apply] at ha hb
  rw [← multiplier]
  simp only [coefficient,radial,add_mul,div_mul_eq_mul_div,sub_mul,sum_mul,mul_assoc]
  rw [integral_add ha hb,integral_div,integral_sub hj ((hi 1).div_const _),
    integral_finsetSum _ (fun i _ => hi (unit i)),integral_div,integral_const_mul]
  have hs := second_coeff hf hp q
  unfold coefficient at hs
  simp only [hs]

end
end HeatKernel.FirstFoot.Torus
