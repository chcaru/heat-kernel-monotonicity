/-
Integrate a centered kernel against a continuous test at an arbitrary
pole. Near zero use only positivity and the two unit masses. At
infinity use the first spectral rate, uniformly in the group variable.
-/
import CommonRay.Fractional
import Mathlib.MeasureTheory.Integral.Gamma

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {β t : ℝ} {f : SU n → ℝ}

def pairing (hn : 0 < n) (a : SU n) (f : SU n → ℝ) (t : ℝ) :=
  ∫ x, (heat t a x - 1) * f x ∂haar hn

theorem paired_cont (hn : 0 < n) (a : SU n) (hf : Continuous f) :
    ContinuousOn (fun p : ℝ × SU n => (heat p.1 a p.2 - 1) * f p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hu := (heat_from hn (canonical_frame ⟨0,hn⟩) a).joint
  exact (hu.sub continuousOn_const).mul (hf.comp continuous_snd).continuousOn

theorem paired_slice (hn : 0 < n) (a : SU n) (hf : Continuous f) (ht : 0 < t) :
    Integrable (fun x => (heat t a x - 1) * f x) (haar hn) := by
  have hu := ((heat_from hn (canonical_frame ⟨0,hn⟩) a).regular _ ht).cont
  exact haar_integrable hn ((hu.sub continuous_const).mul hf)

theorem paired_bound (hn : 2 ≤ n) (a : SU n) (hf : Continuous f) :
    let hp : 0 < n := by omega
    ∃ M : ℝ, ∀ t, 0 < t →
      (∫ x, ‖(heat t a x - 1) * f x‖ ∂haar hp) ≤ M * weight n 0 t := by
  have hp : 0 < n := by omega
  haveI := su_compact hp
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hA' : 0 ≤ A := (norm_nonneg _).trans (hA a trivial)
  obtain ⟨C,hC,hb⟩ := density_decay hn
  refine ⟨max C 2 * A,fun t ht => ?_⟩
  have hi := (paired_slice hp a hf ht).norm
  rw [weight]
  split
  · rename_i hu
    refine (integral_mono hi (integrable_const _) (g :=
      fun _ => max C 2 * A * fast n t) ?_).trans_eq ?_
    · intro x
      dsimp only
      rw [norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul (hb t hu (a⁻¹*x)) (hA x trivial) (norm_nonneg _)
        (mul_nonneg hC (exp_pos _).le)).trans (by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA')
            (exp_pos _).le)
    rw [integral_const,probReal_univ,one_smul]
  · have hj := haar_integrable hp ((heat_from hp (canonical_frame ⟨0,hp⟩) a).regular t ht).cont
    refine (integral_mono hi ((hj.add (integrable_const 1)).mul_const A)
      (g := fun x => (heat t a x + 1) * A) ?_).trans ?_
    · intro x
      have hx := (heat_pos hp ht a x).le
      dsimp only
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg hx,abs_one]))
        (hA x trivial) (norm_nonneg _) (add_nonneg hx zero_le_one)
    rw [integral_mul_const,integral_add hj (integrable_const 1),heat_mass hp ht,integral_const,
      probReal_univ,one_smul,one_add_one_eq_two,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA'

theorem paired_integrable (hn : 2 ≤ n) (a : SU n) (hf : Continuous f) (hb : 0 < β) :
    let hp : 0 < n := by omega
    Integrable (fun p : ℝ × SU n => (heat p.1 a p.2 - 1) * f p.2)
      ((powerLaw β).prod (haar hp)) := by
  have hp : 0 < n := by omega
  have hs := (power_admissible hn hb).support
  have hm := (paired_cont hp a hf).aestronglyMeasurable (μ := (powerLaw β).prod (haar hp))
    (measurableSet_Ioi.prod MeasurableSet.univ)
  have hu : ∀ᵐ p ∂(powerLaw β).prod (haar hp), p ∈ Set.Ioi (0:ℝ) ×ˢ Set.univ :=
    (Measure.quasiMeasurePreserving_fst.ae hs).mono fun _ ht => ⟨ht,trivial⟩
  rw [Measure.restrict_eq_self_of_ae_mem hu] at hm
  obtain ⟨A,hA⟩ := paired_bound hn a hf
  refine (integrable_prod_iff hm).mpr ⟨hs.mono fun _ ht => paired_slice hp a hf ht,
    ((power_integral hn hb).const_mul A).mono' hm.norm.integral_prod_right' ?_⟩
  filter_upwards [hs] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hA t ht

end
end HeatKernel.FirstFoot.CommonRay
