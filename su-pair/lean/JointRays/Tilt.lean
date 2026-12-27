/-
A nondecreasing change of density preserves the weighted late mass
condition. The density may vanish on an entire initial interval.
-/
import JointRays.Weight

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

def Tilt (ν μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ENNReal, Measurable f ∧ (∀ t, f t < ⊤) ∧
    MonotoneOn f (Set.Ioi 0) ∧ μ = ν.withDensity f

def signed (n : ℕ) (b a t : ℝ) :=
  envelope n b t - 2 * (Set.Ici a).indicator (envelope n b) t

theorem signed_integral (hν : Admissible n ν) (hb : 0 < b) (a : ℝ) :
    Integrable (signed n b a) ν ∧
    (∫ t, signed n b a t ∂ν) = mass n b ν - 2 * late n b a ν := by
  have h₁ := hν.moment b hb
  have h₂ := (late_int hν hb a).const_mul 2
  refine ⟨h₁.sub h₂,?_⟩
  unfold signed
  rw [integral_sub h₁ h₂,integral_const_mul,mass,late]

theorem sign_change {f : ℝ → ENNReal} (hf : ∀ t, f t < ⊤) (hm : MonotoneOn f (Set.Ioi 0))
    (n : ℕ) (b : ℝ) (ha : 0 < a) (ht : 0 < t) :
    signed n b a t * (f t).toReal ≤ (f a).toReal * signed n b a t := by
  rw [mul_comm (signed _ _ _ _),signed]
  rcases le_or_gt a t with h|h
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr h)]
    exact mul_le_mul_of_nonpos_right (ENNReal.toReal_mono (hf t).ne (hm ha ht h))
      (by linarith [envelope_pos n b t])
  rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr h.not_ge),mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (hf a).ne (hm ht ha h.le))
    (envelope_pos _ _ _).le

theorem Tilt.retains (h : Tilt ν μ) (hν : Admissible n ν) (hμ : Admissible n μ)
    (hb : 0 < b) (ha : 0 < a) (he : Balance n b a 2 ν) : Balance n b a 2 μ := by
  obtain ⟨f,hf,ht,hm,rfl⟩ := h
  obtain ⟨hi,hj⟩ := signed_integral hν hb a
  obtain ⟨hk,hl⟩ := signed_integral hμ hb a
  have hp : ∀ᵐ t ∂ν, f t < ⊤ := ae_of_all _ ht
  rw [integral_withDensity_eq_integral_toReal_smul hf hp] at hl
  rw [integrable_withDensity_iff hf hp] at hk
  apply sub_nonpos.mp
  rw [← hl]
  have hh := integral_mono_ae hk (hi.const_mul (f a).toReal)
    (hν.support.mono fun _ hx => sign_change ht hm n b ha hx)
  rw [integral_const_mul,hj] at hh
  simp only [smul_eq_mul,mul_comm (f _).toReal]
  exact hh.trans (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (sub_nonpos.mpr he))

end
end HeatKernel.FirstFoot.JointRays
