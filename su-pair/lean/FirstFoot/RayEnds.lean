/-
Uniform angular bounds up to the negative real axis.
-/
import FirstFoot.RayAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {t y : ℝ}

theorem atom_pos (t y : ℝ) : 0 < atom t y := sub_pos.mpr (arctan_lt_pi_div_two _)

theorem atom_lt (ht : t ∈ Heights) (y : ℝ) : atom t y < t := by
  linarith only [Atom.refl ht y,atom_pos t (-y)]

theorem atom_sine (ht : t ∈ Heights) (y : ℝ) :
    sin (atom t y) = exp y * sin (t-atom t y) := by
  obtain ⟨r,hr⟩ := bern_face ht y
  have hp : 0 < 1+exp y := by positivity
  have hc := (eq_div_iff hp.ne').mp (hr.re.symm.trans (bern_cos _ t))
  have hs := (eq_div_iff hp.ne').mp (hr.im.symm.trans (bern_sin _ t))
  apply mul_left_cancel₀ (mul_pos hr.pos hp).ne'
  rw [sin_sub]
  linear_combination (1+exp y*cos t)*hs - exp y*sin t*hc

theorem atom_bound (ht : t ∈ Heights) (y : ℝ) : atom t y ≤ π * exp y := by
  rcases le_total 0 y with hy|hy
  · exact ((atom_lt ht y).trans ht.2).le.trans
      (le_mul_of_one_le_right pi_pos.le (one_le_exp_iff.mpr hy))
  have hm := (Atom.strict ht).monotone (show y ≤ -y by linarith)
  have hb := mul_le_sin (atom_pos t y).le
    (show atom t y ≤ π/2 by linarith only [hm,Atom.refl ht y,ht.2])
  rw [atom_sine ht,div_mul_eq_mul_div] at hb
  have he := (div_le_iff₀ pi_pos).mp (hb.trans (mul_le_of_le_one_right (exp_pos _).le
    (sin_le_one _)))
  linarith only [he,atom_pos t y]

theorem term_bound (U : ℤ → ℝ) (ht : t ∈ Heights) (x : ℝ) (i : ℤ) :
    ‖angleTerm U x t i‖ ≤ π * odds U x i := by
  rw [Real.norm_eq_abs,odds]
  split
  next hi =>
    rw [angleTerm_neg hi ht,abs_neg,abs_of_pos (atom_pos _ _)]
    exact atom_bound ht _
  next hi =>
    rw [angleTerm,if_neg hi,sub_zero,abs_of_pos (atom_pos _ _)]
    exact atom_bound ht _

theorem inside_top : ∀ᶠ t in 𝓝[<] π, t ∈ Heights :=
  Ioo_mem_nhdsLT pi_pos

theorem atom_top (hy : y < 0) :
    Tendsto (fun t => atom t y) (𝓝[<] π) (𝓝 0) := by
  have hp (u : ℝ) : 0 < exp (-y)+cos u := by
    linarith only [one_lt_exp_iff.mpr (neg_pos.mpr hy),neg_one_le_cos u]
  have h : ContinuousAt (fun t => arctan (sin t / (exp (-y)+cos t))) π :=
    continuous_arctan.continuousAt.comp (continuous_sin.continuousAt.div
      (continuousAt_const.add continuous_cos.continuousAt) (hp π).ne')
  have he := h.continuousWithinAt (s := Set.Iio π)
  rw [ContinuousWithinAt, sin_pi,zero_div,arctan_zero] at he
  refine he.congr' ?_
  filter_upwards [inside_top] with u hu
  rw [atom,← arctan_inv_of_pos (div_pos (hp u) (sin_pos_of_pos_of_lt_pi hu.1 hu.2)),inv_div]

theorem atom_supp_top (y : ℝ) : Tendsto (fun t => atom (π-t) y) (𝓝[<] π) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ?_ (Eventually.of_forall (fun _ => (atom_pos _ _).le))
    (inside_top.mono fun _ ht => (atom_lt (supplement ht) y).le)
  simpa only [sub_self] using
    ((show Tendsto (fun x : ℝ => x) (𝓝[<] π) (𝓝 π) from nhdsWithin_le_nhds).const_sub π)

end RayCount

end
end HeatKernel.FirstFoot
