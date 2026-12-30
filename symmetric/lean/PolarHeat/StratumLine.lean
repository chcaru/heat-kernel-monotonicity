/-
Contracting the line, differentiating its amplitude, and removing all incident factors.
-/
import PolarHeat.WallShift
import PolarHeat.StarCell

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

variable (h : Line R q d)
include h

omit [Fintype ι] in
lemma Line.incident (i : ι) (hz : ⟪(R i).a,q⟫ = 0 ∨ |⟪(R i).a,q⟫| = 1) :
    ⟪(R i).a,d⟫ = 0 := by
  apply h.tangent
  rcases hz with hz|hz
  · simp [hz]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hz with hz|hz <;> simp [hz]

omit [Fintype ι] in
lemma Line.interior {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Star R (u • q) := by
  intro i
  rw [real_inner_smul_right,abs_mul,abs_of_pos hu]
  exact (mul_le_of_le_one_right hu.le (h.bounds i)).trans_lt hu'

lemma Line.derivative :
    HasDerivAt (fun s : ℝ => amp R (q+s • d)) (amp R q * ampSlope R q d) 0 := by
  have hh : HasDerivAt (fun s : ℝ => logAmp R (q+s • d)) (ampSlope R q d) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    by_cases he : ⟪(R i).a,d⟫ = 0
    · simp only [inner_add_right,real_inner_smul_right,he,mul_zero,add_zero]
      exact hasDerivAt_const _ _
    have hv := mt (h.tangent i) he
    simpa only [Function.comp_def,mul_assoc,smul_eq_mul] using!
      ((logFactor_deriv (Or.inr hv)).comp_of_eq 0
        (linear_derivative (R i).a q d) (by simp)).const_mul ((R i).m / 2)
  simpa [amp] using hh.exp

lemma Line.amplitude (s : ℝ) :
    amp R (q + s • d) =
      ∏ i ∈ univ.filter (fun i => 0 < |⟪(R i).a,q⟫| ∧ |⟪(R i).a,q⟫| < 1),
        exp ((R i).m / 2 * logFactor ⟪(R i).a,q+s • d⟫) := by
  rw [amp,logAmp,Real.exp_sum]
  symm
  apply prod_subset (subset_univ _)
  intro i _ hi
  have hz : ⟪(R i).a,q⟫ = 0 ∨ |⟪(R i).a,q⟫| = 1 := by
    by_cases he : ⟪(R i).a,q⟫ = 0
    · exact .inl he
    exact .inr ((h.bounds i).eq_or_lt.resolve_right
      (fun ht => hi (mem_filter.mpr ⟨mem_univ _,abs_pos.mpr he,ht⟩)))
  rw [inner_add_right,real_inner_smul_right,h.incident i hz,mul_zero,add_zero]
  rcases hz with hz|hz
  · simp [hz,logFactor]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hz with hz|hz <;>
    simp [hz,logFactor,sinc_of_ne_zero,pi_ne_zero]
end
end PolarHeat.Stratum
