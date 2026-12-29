/-
Leading term after summing ties. The dominated convergence bound
comes from the given convergence at a single fixed positive time.
-/
import PolarHeat.HeatSeries

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



namespace HeatSeries

variable {ι : Type*} (D : HeatSeries ι)

lemma scaled_eq (t a b : ℝ) :
    exp (a * t) * (D.mass b * exp (-b * t)) = D.mass b * exp (-((b-a)*t)) := by
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

theorem asymptotic {a : ℝ} (ha : ∀ b, b < a → D.mass b = 0) :
    Tendsto (fun t => exp (a * t) * D.value t) atTop (𝓝 (D.mass a)) := by
  let f := fun t b => exp (a * t) * (D.mass b * exp (-b * t))
  let g := fun b => if b = a then D.mass a else 0
  have ht (b : ℝ) : Tendsto (fun t => f t b) atTop (𝓝 (g b)) := by
    simp only [f, g, scaled_eq]
    rcases lt_trichotomy b a with h | rfl | h
    · simp [ha b h, h.ne]
    · simp
    simp only [if_neg h.ne']
    have hi := tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (sub_pos.mpr h) (tendsto_id (α := ℝ)))
    simpa using hi.const_mul (D.mass b)
  have hf : Summable (fun b => ‖f 1 b‖) :=
    ((D.grouped zero_lt_one).summable.mul_left _).norm
  have hb : ∀ᶠ t in atTop, ∀ b, ‖f t b‖ ≤ ‖f 1 b‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht b
    simp only [f, scaled_eq, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    rcases lt_or_ge b a with h | h
    · simp [ha b h]
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)))) (norm_nonneg _)
  have h := tendsto_tsum_of_dominated_convergence hf ht hb
  have hg : ∑' b, g b = D.mass a := by simp [g]
  rw [hg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact ((D.grouped ht).mul_left _).tsum_eq

lemma zero_iff : (∀ t, 0 < t → D.value t = 0) ↔ ∀ a, D.mass a = 0 := by
  constructor
  · intro hz c
    by_contra hc
    obtain ⟨a, hne, ha⟩ := D.first hc
    have he : Tendsto (fun t => exp (a * t) * D.value t) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [hz t ht]
    exact hne (tendsto_nhds_unique (D.asymptotic ha) he)
  · intro h t ht
    rw [← (D.grouped ht).tsum_eq]
    simp [h]

/-- The leading nonzero *grouped* coefficient controls the eventual sign. -/
theorem sign :
    (∀ t, 0 < t → D.value t = 0) ∨ (∀ᶠ t in atTop, D.value t < 0) ∨
      ∀ᶠ t in atTop, 0 < D.value t := by
  rw [D.zero_iff]
  by_cases h : ∀ a, D.mass a = 0
  · exact .inl h
  push Not at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, hne, ha⟩ := D.first hc
  have ht := D.asymptotic ha
  right
  rcases hne.lt_or_gt with h | h
  · left
    filter_upwards [ht.eventually (gt_mem_nhds h)] with t he
    exact neg_of_mul_neg_right he (exp_pos _).le
  · right
    filter_upwards [ht.eventually (lt_mem_nhds h)] with t he
    exact pos_of_mul_pos_right he (exp_pos _).le

end HeatSeries
end
end PolarHeat
