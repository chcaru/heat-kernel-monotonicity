/-
Integrating the signed counts. Absolute convergence follows from the
series of endpoint evaluations since each interval has a single sign.
-/
import FirstFoot.Counts
import FirstFoot.FoldIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory Set
open scoped Interval

variable {f : ℝ → ℝ} {a b : ℝ}

theorem signed_eval (h : IntervalIntegrable f volume a b) :
    Integrable (fun t => f t*signedInterval a b t) ∧
    (∫ t, f t*signedInterval a b t) = ∫ t in a..b, f t := by
  rcases le_total a b with hab|hab
  · have he : (fun t => f t*signedInterval a b t) = (Set.Ioo a b).indicator f := by
      funext t
      simp only [signedInterval,Set.indicator,Set.mem_Ioo]
      split_ifs <;> grind
    rw [he,integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab]
    exact ⟨(h.1.mono_set Set.Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo,rfl⟩
  · have he : (fun t => f t*signedInterval a b t) = fun t => -((Set.Ioo b a).indicator f t) := by
      funext t
      simp only [signedInterval,Set.indicator,Set.mem_Ioo]
      split_ifs <;> grind
    rw [he,integral_neg,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_symm,intervalIntegral.integral_of_le hab]
    exact ⟨((h.2.mono_set Set.Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo).neg,rfl⟩

theorem signed_abs (hf : ∀ t, 0 ≤ f t) (a b : ℝ) :
    (∫ t, ‖f t*signedInterval a b t‖) = |∫ t, f t*signedInterval a b t| := by
  rcases le_total a b with h|h
  · have he (t : ℝ) : 0 ≤ f t*signedInterval a b t := by
      refine mul_nonneg (hf t) ?_
      unfold signedInterval
      split_ifs <;> grind
    simp only [Real.norm_eq_abs,abs_of_nonneg (he _),abs_of_nonneg (integral_nonneg (f := fun t => f t*signedInterval a b t) he)]
  · have he (t : ℝ) : f t*signedInterval a b t ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (hf t) ?_
      unfold signedInterval
      split_ifs <;> grind
    simp only [Real.norm_eq_abs,abs_of_nonpos (he _),abs_of_nonpos (integral_nonpos he), integral_neg]

namespace Count

variable {X : ℤ → ℝ} {c L : ℝ} {k : ℤ}

theorem integral (hf : ∀ t, 0 ≤ f t)
    (hi : ∀ i : ℤ, IntervalIntegrable f volume (X i-c) (c-X (k-i)))
    (hs : HasSum (fun i : ℤ => ∫ t in (X i-c)..(c-X (k-i)), f t) L) :
    Integrable (fun t => f t * count X k c t) ∧
    (∫ t, f t * count X k c t) = L := by
  let F := fun (i : ℤ) t => f t*signedInterval (X i-c) (c-X (k-i)) t
  have h1 (i) : Integrable (F i) := (signed_eval (hi i)).1
  have h2 : HasSum (fun i => ∫ t, F i t) L :=
    hs.congr_fun fun i => (signed_eval (hi i)).2
  have h3 : Summable (fun i => ∫ t, ‖F i t‖) :=
    h2.summable.abs.congr fun i => (signed_abs hf _ _).symm
  have he : (fun t => f t * count X k c t) = fun t => ∑' i, F i t := by
    funext t
    exact tsum_mul_left.symm
  rw [he]
  exact ⟨integrable_series h1 h3,(hasSum_integral_of_summable_integral_norm h1 h3).unique h2⟩

theorem measurable (X : ℤ → ℝ) (k : ℤ) (c : ℝ) : Measurable (count X k c) := by
  unfold count
  apply Measurable.tsum
  intro i
  exact Measurable.ite measurableSet_Ioo measurable_const
    (Measurable.ite measurableSet_Ioo measurable_const measurable_const)

theorem wrap_eq {n : ℕ} {T : ℝ} (hr : OrderedLift n T X) (c t : ℝ) (k : ℤ)
    (f : ℝ → ℝ) :
    wrapped T (fun y => f y*count X k c y) t = wrapped T f t * count X k c t := by
  unfold wrapped
  rw [← tsum_mul_right]
  refine tsum_congr fun j => ?_
  have h := (periodic hr k c).zsmul j t
  rw [zsmul_eq_mul] at h
  simp only [h]

theorem fold {n : ℕ} {T : ℝ} (ht : 0 < T) (hr : OrderedLift n T X)
    (he : ∀ t, f (-t) = f t) (hi : Integrable (fun t => f t*count X k c t)) :
    IntegrableOn (fun t => wrapped T f t*count X k c t) (Set.Ioc 0 T) ∧
    2*(∫ t in Set.Ioc 0 T, wrapped T f t*count X k c t) = ∫ t, f t*count X k c t := by
  have h := fold_half ht hi (fun t => by rw [he,even])
  rw [show wrapped T (fun t => f t*count X k c t) =
      (fun t => wrapped T f t*count X k c t) from funext fun t => wrap_eq hr c t k f] at h
  exact h

end Count

end
end HeatKernel.FirstFoot
