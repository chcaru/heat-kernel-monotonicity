/-
Use a subtraction only on [1,∞). This permits every real Mellin
order, including zero and arbitrarily large negative orders. Raising
the order is a nondecreasing change of density.
-/
import JointRays.Tilt

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {α β : ℝ}

theorem weighted_int {f : ℝ → ℝ} (β : ℝ) :
    Integrable f (powerLaw β) ↔ Integrable (fun t => t^(β-1) * f t) rayVolume := by
  rw [powerLaw,integrable_withDensity_iff (power_measurable β) (power_finite β)]
  exact integrable_congr ((power_ae β).mono fun t ht => by dsimp only; rw [ht,mul_comm])

theorem weighted_integral (β : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂powerLaw β) = ∫ t in Set.Ioi (0:ℝ), t^(β-1) * f t := by
  rw [powerLaw,integral_withDensity_eq_integral_toReal_smul (power_measurable β)
    (power_finite β)]
  apply integral_congr_ae
  exact (power_ae β).mono fun _ ht => by dsimp only; rw [ht,smul_eq_mul]

theorem shift (h : α ≤ β) : Tilt (powerLaw α) (powerLaw β) := by
  let f := powerDensity (β-α+1)
  have hf : Measurable f := power_measurable _
  refine ⟨f,hf,fun _ => ENNReal.ofReal_lt_top,?_,?_⟩
  · intro x hx y _ hxy
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (Set.mem_Ioi.mp hx).le hxy (by linarith))
  rw [powerLaw,powerLaw,← withDensity_mul _ (power_measurable _) hf]
  apply withDensity_congr_ae
  filter_upwards [rayVolume_pos] with t ht
  rw [Pi.mul_apply,powerDensity,powerDensity,show f t = ENNReal.ofReal (t^(β-α+1-1)) from rfl,
    ← ENNReal.ofReal_mul (rpow_pos_of_pos ht _).le,← rpow_add ht,show α-1+(β-α+1-1)=β-1 by ring]

theorem early_power (hb : 0 < b) (β : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, t^(β-1)*damp b t ≤ A := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1-β)
  refine ⟨(k.factorial:ℝ)/b^k,by positivity,fun t ht => ?_⟩
  apply (mul_le_mul_of_nonneg_left (damp_le_power hb ht.1 k)
    (rpow_pos_of_pos ht.1 _).le).trans
  rw [mul_left_comm,← rpow_natCast t k,← rpow_add ht.1]
  exact mul_le_of_le_one_right (by positivity) (rpow_le_one ht.1.le ht.2.le (by linarith))

theorem all_orders (hn : 2 ≤ n) (β : ℝ) : Admissible n (powerLaw β) := by
  rcases lt_or_ge 0 β with hβ|hβ
  · exact power_admissible hn hβ
  refine ⟨power_nonzero β,
    (withDensity_absolutelyContinuous rayVolume (powerDensity β)).ae_le rayVolume_pos,fun b hb => ?_⟩
  obtain ⟨A,hA,he⟩ := early_power hb β
  have hi := (weighted_int 1).mp (power_integral hn zero_lt_one)
  simp only [sub_self,rpow_zero,one_mul] at hi
  apply (weighted_int β).mpr
  refine (hi.const_mul (max A 1)).mono' ?_ ?_
  · exact ((measurable_id.pow_const (β-1)).mul
      (envelope_measurable n b)).aestronglyMeasurable
  filter_upwards [rayVolume_pos] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (rpow_pos_of_pos ht _) (envelope_pos _ _ _)),
    envelope,weight]
  split
  · rename_i h
    have hh := rpow_le_rpow_of_exponent_le h (show β-1 ≤ 0 by linarith)
    rw [rpow_zero] at hh
    exact mul_le_mul_of_nonneg_right (hh.trans (le_max_right _ _)) (exp_pos _).le
  rename_i h
  rw [pow_zero,mul_one]
  exact (he _ ⟨ht,lt_of_not_ge h⟩).trans (le_max_left _ _)

def orderKernel (β : ℝ) (g : SU n) := mixture (powerLaw β) g

theorem order_integral (hn : 2 ≤ n) (β : ℝ) {g : SU n} (hg : g ≠ 1) :
    IntegrableOn (fun t => t^(β-1) * (density t g - offset 1 t)) (Set.Ioi (0:ℝ)) ∧
    orderKernel β g = ∫ t in Set.Ioi (0:ℝ), t^(β-1) * (density t g - offset 1 t) :=
  ⟨(weighted_int β).mp (mixture_integrable hn (all_orders hn β) hg),
    weighted_integral β (fun t => density t g - offset 1 t)⟩

end
end HeatKernel.FirstFoot.JointRays
