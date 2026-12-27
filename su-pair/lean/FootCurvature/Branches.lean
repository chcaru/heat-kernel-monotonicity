/-
On a fixed neighborhood in the radius, curvature gives two uniquely
located crossings as the endpoint moves. This step uses physical time.
-/
import FootCurvature.Pattern

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}
variable {a b v : ℝ}
variable {c δ : ℝ} {F G : ℝ → ℝ}

def backwards (d : ℕ) (t u v : ℝ) := slope d t (projection d-u) (1-v)

theorem back_deriv (d : ℕ) (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (backwards d t u) (-bend d t (projection d-u) (1-v)) v := by
  simpa only [mul_neg,mul_one] using!
    (second d ht (projection d-u) (1-v)).comp v ((hasDerivAt_id' v).const_sub 1)

theorem jump_deriv (d : ℕ) (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (jump d t u) (backwards d t u v) v := by
  have hh := (first d ht (projection d-u) (1-v)).comp v ((hasDerivAt_id' v).const_sub 1)
  simpa only [mul_neg,mul_one,neg_neg] using!
    hh.const_sub (lane d t (projection d-u) 1)

theorem rectangle {F : ℝ × ℝ → ℝ} (hc : Continuous F) (hb : 0 < F (y,1)) :
    ∃ δ ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ x ∈ Set.Ioo (0:ℝ) δ, 0 < F (y-u,1-x) := by
  have h : ∀ᶠ p in 𝓝 (y,1), 0 < F p := (hc.tendsto _).eventually (lt_mem_nhds hb)
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l,r,⟨hl,hr⟩,hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨δ,hp,he⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hl))
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy := hu.const_sub y
  rw [sub_zero] at hy
  refine ⟨δ,⟨hp,(lt_min_iff.mp he).1⟩,?_⟩
  filter_upwards [hy.eventually hU] with u hu
  intro x hx
  have hx' : 1-x ∈ V := hlr ⟨by linarith [hx.2,(lt_min_iff.mp he).2],by linarith [hx.1]⟩
  exact hsub (show (y-u,1-x) ∈ U ×ˢ V from ⟨hu,hx'⟩)

theorem block (d : ℕ) (ht : 0 < t) (hb : 0 < bend d t (projection d) 1) :
    ∃ δ ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ u in 𝓝[>] (0:ℝ),
      StrictAntiOn (backwards d t u) (Set.Icc 0 δ) := by
  obtain ⟨δ,hδ,hh⟩ := rectangle (y := projection d) (continuous_bend d ht) hb
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hh] with u hu
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun x _ => (back_deriv d ht u x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(back_deriv d ht u x).deriv,neg_lt_zero]
  exact hu x hx

theorem gain_neg (hb : 0 < bend d t (projection d) 1) :
    gain d t w < 0 ↔ critical d t < w :=
  sub_neg.trans (div_lt_iff₀ hb).symm

theorem gain_pos (hb : 0 < bend d t (projection d) 1) :
    0 < gain d t w ↔ w < critical d t :=
  sub_pos.trans (lt_div_iff₀ hb).symm

theorem dip (hd : 2 ≤ d) (ht : 0 < t) (hb : 0 < bend d t (projection d) 1) (hw : 0 < w)
    (hc : 2*critical d t < w) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), backwards d t u (w*u) < 0 ∧ jump d t u (w*u) < 0 := by
  have hn := (gain_neg hb).mpr (show critical d t < w by linarith)
  have hn' := (gain_neg hb).mpr (show critical d t < w/2 by linarith)
  filter_upwards [self_mem_nhdsWithin,(linear_limit hd ht hw).eventually (gt_mem_nhds hn),
    (chord_limit hd ht hw).eventually (gt_mem_nhds hn')] with u hu hg hf
  have hp : 0 < u := hu
  constructor
  · simpa only [zero_mul,backwards] using (div_lt_iff₀ hp).mp hg
  · simpa only [zero_mul] using (div_lt_iff₀ (by positivity : 0 < w*u^2)).mp hf

end
end HeatKernel.FirstFoot.FootCurvature
