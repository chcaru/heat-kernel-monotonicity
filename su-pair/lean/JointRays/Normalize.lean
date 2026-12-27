/-
The weighted integral at orders β>0 stays above half the heat
weight at time two. Use the interval (1,2) for this, and (0,1)
to control the loss in replacing it by the spectral normalization.
-/
import JointRays.Scale

open Filter Real MeasureTheory
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.JointRays
noncomputable section

open Turns (Mat SU)
open Weyl (density)
open MatrixHeat (heat heat_pos)
open MetricHeat CommonRay SmallRanks

variable {n d : ℕ} {ν μ : Measure ℝ} {a b t C : ℝ}

variable {β : ℝ}

def box (a c : ℝ) := (Set.Ioo a (a+1)).indicator (fun _ => c)

theorem box_integral (ha : 0 ≤ a) (c : ℝ) :
    Integrable (box a c) rayVolume ∧ (∫ t, box a c t ∂rayVolume) = c := by
  have hs : Set.Ioo a (a+1) ⊆ Set.Ioi 0 := fun _ ht => ha.trans_lt ht.1
  have hμ := Measure.restrict_restrict_of_subset (μ := volume) hs
  unfold box rayVolume
  rw [integrable_indicator_iff measurableSet_Ioo,IntegrableOn,hμ,
    integral_indicator measurableSet_Ioo,hμ,setIntegral_const,measureReal_def,
    Real.volume_Ioo,add_sub_cancel_left,ENNReal.toReal_ofReal zero_le_one,one_smul]
  apply And.intro _ rfl
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem minimum_mass (hn : 2 ≤ n) (hb : 0 < b) (hβ : 0 < β) :
    fast n 2/2 ≤ mass n b (powerLaw β) := by
  have hi := (weighted_int β).mp ((all_orders hn β).moment b hb)
  obtain ⟨hj,he⟩ := box_integral zero_le_one (fast n 2/2)
  rw [mass,weighted_integral,← he]
  refine integral_mono_ae hj hi ?_
  filter_upwards [rayVolume_pos] with t ht
  unfold box
  by_cases h : t ∈ Set.Ioo (1:ℝ) (1+1)
  · rw [Set.indicator_of_mem h,envelope,if_pos h.1.le,div_eq_mul_inv,mul_comm]
    have hu : t ≤ 2 := by linarith [h.2]
    refine mul_le_mul ?_ ?_ (exp_pos _).le (rpow_pos_of_pos ht _).le
    · have hv := rpow_le_rpow_of_exponent_le h.1.le (show -1 ≤ β-1 by linarith)
      rw [rpow_neg_one] at hv
      exact (inv_anti₀ ht hu).trans hv
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (gap_pos hn).le)
  rw [Set.indicator_of_notMem h]
  exact (mul_pos (rpow_pos_of_pos ht _) (envelope_pos _ _ _)).le

theorem budget (hn : 2 ≤ n) (hβ : 0 < β) (ht : 0 < t) (b : ℝ) :
    t^(β-1) * window (CommonRay.gap n) t ≤ box 0 (CommonRay.gap n) t +
      t^(β-1) * envelope n b t := by
  have hq := gap_pos hn
  rcases lt_or_ge t 1 with hh|hh
  · refine le_add_of_le_of_nonneg ?_ (mul_pos (rpow_pos_of_pos ht _) (envelope_pos _ _ _)).le
    rw [box,zero_add,Set.indicator_of_mem (show t ∈ Set.Ioo (0:ℝ) 1 from ⟨ht,hh⟩)]
    refine (mul_le_mul_of_nonneg_left (window_positive hq ht).2 (rpow_pos_of_pos ht _).le).trans ?_
    rw [mul_left_comm,Real.rpow_sub ht,Real.rpow_one,div_mul_cancel₀ _ ht.ne']
    exact mul_le_of_le_one_right hq.le (rpow_le_one ht.le hh.le hβ.le)
  have hz : 0 ≤ box 0 (CommonRay.gap n) t := Set.indicator_nonneg (fun _ _ => hq.le) _
  refine le_add_of_nonneg_of_le hz (mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos ht _).le)
  rw [envelope,if_pos hh,window,fast,neg_mul,mul_comm t]
  exact sub_le_self _ (exp_pos _).le

theorem normalized (hn : 2 ≤ n) (hb : 0 < b) (hβ : 0 < β) :
    multiplier n β * Gamma β ≤ CommonRay.gap n + mass n b (powerLaw β) := by
  obtain ⟨h₁,h₂⟩ := scale_integral hn hβ
  obtain ⟨hi,he⟩ := box_integral (le_refl (0:ℝ)) (CommonRay.gap n)
  have hj := (weighted_int β).mp ((all_orders hn β).moment b hb)
  have hv := integral_mono_ae ((weighted_int β).mp h₁) (hi.add hj)
    (rayVolume_pos.mono fun _ ht => budget hn hβ ht b)
  simp only [Pi.add_apply,integral_add hi hj,he] at hv
  rw [← h₂,weighted_integral,mass,weighted_integral]
  exact hv

end
end HeatKernel.FirstFoot.JointRays
