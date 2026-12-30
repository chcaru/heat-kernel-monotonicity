/-
Factorization of the complex plane wave of a signed half-frequency.
-/
import PolarHeat.SelectedLayer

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

def phase (u : ℝ) := Complex.exp ((u:ℂ)*I)
def spinAngle (r : ℝ) (f : Fin (n+1) → V) (x : V) (i) := π * entry r f x i
def spinCos (r : ℝ) (f : Fin (n+1) → V) (x : V) := ∏ i,cos (spinAngle r f x i)
def spinSin (r : ℝ) (f : Fin (n+1) → V) (x : V) := ∏ i,sin (spinAngle r f x i)

lemma phase_prod {α : Type} (a : α → ℝ) (p : Finset α) :
    ∏ i ∈ p,phase (a i) = phase (∑ i ∈ p,a i) := by
  simp [phase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

lemma phase_add (u : ℝ) : phase u + phase (-u) = 2*↑(cos u) := by
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_cos]
  ring

lemma phase_sub (u : ℝ) : phase u - phase (-u) = 2*I*↑(sin u) := by
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_sin]
  ring

lemma spin_factor (p : Finset (Fin (n+1))) (x : V) :
    exponential (signedSpin r f p) x =
      (∏ i ∈ univ \ p, phase (spinAngle r f x i)) *
        ∏ i ∈ p, phase (-spinAngle r f x i) := by
  rw [phase_prod,phase_prod,phase,phase,← Complex.exp_add,← add_mul,
    ← Complex.ofReal_add,exponential]
  congr 3
  rw [sum_neg_distrib,← sub_eq_add_neg,eq_sub_iff_add_eq.mpr
    (sum_sdiff (f := spinAngle r f x) (subset_univ p))]
  simp only [signedSpin,spinor,inner_sub_left,real_inner_smul_left,sum_inner,spinAngle,
    entry,← mul_sum]
  ring

lemma wave_real (v x : V) : (exponential v x).re = Harmonic.wave v x := by
  rw [exponential,Complex.exp_mul_I,Harmonic.wave,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]

end
end PolarHeat.ClassicalType
