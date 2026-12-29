/-
Local exponential rates from interpolation on an exponentially short segment.
-/
import PolarHeat.HeatUpper
import PolarHeat.SpectralCurvature

open Finset Real Filter
open scoped Topology ContDiff

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open Metric PDE

variable {V : Type} [NormedAddCommGroup V] {ι : Type}
    {x : V} {a b c t u : ℝ} {F G H : ℝ → V → ℝ}

def LocalRate (F : ℝ → V → ℝ) (x : V) (a : ℝ) :=
  ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, |F p.1 p.2| ≤ exp (-a/(4*p.1))

lemma LocalRate.weaken (h : LocalRate F x a) (he : b ≤ a) : LocalRate F x b := by
  filter_upwards [h,tendsto_fst.eventually self_mem_nhdsWithin] with p hp ht
  change 0 < p.1 at ht
  exact hp.trans (exp_le_exp.mpr (by gcongr))

lemma step_estimate {f g h : ℝ → ℝ} {A B : ℝ} (hu : 0 < u)
    (df : ∀ s, HasDerivAt f (g s) s) (dg : ∀ s, HasDerivAt g (h s) s)
    (hf : ∀ s ∈ Set.Icc 0 u, |f s| ≤ A) (hh : ∀ s ∈ Set.Icc 0 u, |h s| ≤ B) :
    |g 0| ≤ 2*A/u + B*u := by
  obtain ⟨d,hd,he⟩ := exists_hasDerivAt_eq_slope _ _ hu
    (continuous_iff_continuousAt.mpr (fun s => (df s).continuousAt)).continuousOn
    (fun s _ => df s)
  have hm := (convex_Icc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (dg s).hasDerivWithinAt) (C := B)
    (fun s hs => by rw [Real.norm_eq_abs];exact hh s hs)
    (Set.left_mem_Icc.mpr hu.le) (Set.Ioo_subset_Icc_self hd)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos hd.1] at hm
  have hn := (abs_nonneg _).trans (hh 0 (Set.left_mem_Icc.mpr hu.le))
  have hj : |g d| ≤ 2*A/u := by
    rw [he,sub_zero,abs_div,abs_of_pos hu]
    gcongr
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf u (Set.right_mem_Icc.mpr hu.le))
      (hf 0 (Set.left_mem_Icc.mpr hu.le)))
  simpa only [sub_sub_cancel] using (abs_sub (g d) (g d-g 0)).trans
    (add_le_add hj (hm.trans (mul_le_mul_of_nonneg_left hd.2.le hn)))

variable [NormedSpace ℝ V]

lemma LocalRate.segment (h : LocalRate F x a) (v : V) (hb : 0 < b) :
    ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x, ∀ s ∈ Set.Icc 0 (exp (-b/(4*p.1))),
      |F p.1 (p.2 + s • v)| ≤ exp (-a/(4*p.1)) := by
  obtain ⟨P,hP,Q,hQ,hpq⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp hQ
  have hs := (Bridge.exponential_decay hb).mul_const ‖v‖
  rw [zero_mul] at hs
  filter_upwards [tendsto_fst.eventually hP,tendsto_fst.eventually
    (hs.eventually (gt_mem_nhds (half_pos hr))),tendsto_snd.eventually
      (eventually_mem_set.mpr (ball_mem_nhds x (half_pos hr)))] with p hp hu hv s hs
  refine hpq hp (hr' (p.2 + s • v) ?_)
  rw [mem_ball,dist_eq_norm,add_sub_right_comm]
  apply lt_of_le_of_lt (norm_add_le ..)
  rw [norm_smul,Real.norm_of_nonneg hs.1]
  rw [mem_ball,dist_eq_norm] at hv
  exact (add_lt_add hv ((mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)).trans_lt hu)).trans_eq
    (add_halves _)
end
end PolarHeat
