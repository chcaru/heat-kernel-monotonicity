/-
The linear exponent, its physical rate, its norm and the absolute convergence of each derivative.
-/
import PolarHeat.PolarSpectrum

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

namespace Spectrum

variable [FiniteDimensional ℝ V] (D : Spectrum V ι)

def phase (i : ι) : ℝ × V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((-D.rate i) • ContinuousLinearMap.fst ℝ ℝ V) +
    Complex.I • (Complex.ofRealCLM.comp
      ((InnerProductSpace.toDual ℝ V (D.freq i)).comp (ContinuousLinearMap.snd ℝ ℝ V)))

lemma phase_apply (i : ι) (z : ℝ × V) :
    D.phase i z = ((-D.rate i * z.1 : ℝ) : ℂ) + Complex.I * (⟪D.freq i,z.2⟫ : ℂ) := rfl

lemma phase_norm (i : ι) : ‖D.phase i‖ ≤ D.rate i + ‖D.freq i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (D.nonneg _) (norm_nonneg _))
  intro y
  rw [D.phase_apply, add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real,norm_mul,norm_neg,Real.norm_of_nonneg (D.nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_fst_le y) (D.nonneg i)
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg _))

def term (i : ι) (z : ℝ × V) := D.coeff i * Complex.exp (D.phase i z)

def traceAt (z : ℝ × V) : ℂ := ∑' i, D.term i z

lemma term_norm (i : ι) (z : ℝ × V) :
    ‖D.term i z‖ = ‖D.coeff i‖ * exp (-D.rate i * z.1) := by
  rw [term,norm_mul,Complex.norm_exp,D.phase_apply]
  simp

lemma term_sum (hz : 0 < z.1) : Summable (fun i => D.term i z) :=
  Summable.of_norm_bounded (D.trace z.1 hz) fun i => (D.term_norm i z).le

lemma diff_term (i : ι) (z : ℝ × V) :
    HasFDerivAt (D.term i) (D.term i z • D.phase i) z := by
  rw [term, mul_smul]
  exact (D.phase i).hasFDerivAt.cexp.const_smul (D.coeff i)

lemma diff_bound (i : ι) (ht : t ≤ z.1) :
    ‖D.term i z • D.phase i‖ ≤ D.majorant t i := by
  have he : ‖D.term i z • D.phase i‖ ≤ ‖D.term i z‖ * ‖D.phase i‖ := by
    apply ContinuousLinearMap.opNorm_le_bound (D.term i z • D.phase i) (mul_nonneg (norm_nonneg (D.term i z)) (norm_nonneg (D.phase i)))
    intro v
    rw [_root_.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((D.phase i).le_opNorm v) (norm_nonneg _)
  refine he.trans ?_
  rw [term_norm,majorant]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (D.nonneg i))))
    (norm_nonneg _)) (D.phase_norm i) (norm_nonneg (D.phase i))
      (mul_nonneg (norm_nonneg _) (exp_pos _).le)

end Spectrum
end
end PolarHeat
