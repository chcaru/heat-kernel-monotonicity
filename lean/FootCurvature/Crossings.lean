/-
At fixed early time the width up to the local minimum is asymptotic
to χu. The width at which the two values agree is asymptotic to 2χu.
-/
import FootCurvature.Ratios
import FootCurvature.Local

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

theorem crossings (hd : 2 ≤ d) (ht : 0 < t) (hb : 0 < bend d t (projection d) 1) :
    ∃ δ ∈ Set.Ioo (0:ℝ) 1, ∃ a b : ℝ → ℝ,
      (∀ᶠ u in 𝓝[>] (0:ℝ), Pattern (jump d t u) (backwards d t u) δ (a u) (b u)) ∧
      Tendsto (fun u => a u/u) (𝓝[>] (0:ℝ)) (𝓝 (critical d t)) ∧
      Tendsto (fun u => b u/u) (𝓝[>] (0:ℝ)) (𝓝 (2*critical d t)) := by
  obtain ⟨δ,hδ,hh⟩ := local_roots hd ht hb
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp hh
  choose! a b h using hs'
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), Pattern (jump d t u) (backwards d t u) δ (a u) (b u) :=
    mem_of_superset hs fun x hx => h x hx
  have hc := critical_pos hd ht hb
  refine ⟨δ,hδ,a,b,hp,root_ratio hc ?_ ?_,root_ratio (mul_pos two_pos hc) ?_ ?_⟩
  · intro w hw hw'
    have hh := (linear_limit hd ht hw).eventually (lt_mem_nhds ((gain_pos hb).mpr hw'))
    filter_upwards [hp,hh,small hw hδ.1] with u h₁ h₂ h₃
    exact (h₁.slopePos _ h₃.2).mp ((div_pos_iff_of_pos_right h₃.1).mp h₂)
  · intro w hw hw'
    have hh := (linear_limit hd ht hw).eventually (gt_mem_nhds ((gain_neg hb).mpr hw'))
    filter_upwards [hp,hh,small hw hδ.1] with u h₁ h₂ h₃
    apply (h₁.slopeNeg _ h₃.2).mp
    simpa only [zero_mul,backwards] using (div_lt_iff₀ h₃.1).mp h₂
  · intro w hw hw'
    have hh := (chord_limit hd ht hw).eventually (lt_mem_nhds
      ((gain_pos hb).mpr (show w/2 < critical d t by linarith)))
    filter_upwards [hp,hh,small hw hδ.1] with u h₁ h₂ h₃
    exact (h₁.valuePos _ h₃.2).mp
      ((div_pos_iff_of_pos_right (mul_pos hw (pow_pos h₃.1 2))).mp h₂)
  intro w hw hw'
  have hh := (chord_limit hd ht hw).eventually (gt_mem_nhds
    ((gain_neg hb).mpr (show critical d t < w/2 by linarith)))
  filter_upwards [hp,hh,small hw hδ.1] with u h₁ h₂ h₃
  apply (h₁.valueNeg _ h₃.2).mp
  simpa only [zero_mul] using (div_lt_iff₀ (mul_pos hw (pow_pos h₃.1 2))).mp h₂

theorem early_crossings (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < critical d t ∧
      ∃ δ ∈ Set.Ioo (0:ℝ) 1, ∃ a b : ℝ → ℝ,
        (∀ᶠ u in 𝓝[>] (0:ℝ), Pattern (jump d t u) (backwards d t u) δ (a u) (b u)) ∧
        Tendsto (fun u => a u/u) (𝓝[>] (0:ℝ)) (𝓝 (critical d t)) ∧
        Tendsto (fun u => b u/u) (𝓝[>] (0:ℝ)) (𝓝 (2*critical d t)) := by
  filter_upwards [self_mem_nhdsWithin,convex_early hd] with t ht hb
  exact ⟨critical_pos hd ht hb,crossings hd ht hb⟩

end
end HeatKernel.FirstFoot.FootCurvature
