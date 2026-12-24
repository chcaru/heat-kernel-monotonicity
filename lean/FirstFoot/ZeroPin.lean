/-
The period sum pins the common shift, so a local prediction follows its original label.
-/
import FirstFoot.ZeroLabels

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {T a : ℝ} {X : ℝ → ℤ → ℝ}

theorem stable {k : ℝ → ℤ} {i : ℤ} (h : Tendsto (fun t => (k t:ℝ)) (𝓝 T) (𝓝 (i:ℝ))) :
    ∀ᶠ t in 𝓝 T, k t = i := by
  filter_upwards [h.eventually (lt_mem_nhds (sub_one_lt (i:ℝ))),
    h.eventually (gt_mem_nhds (lt_add_one (i:ℝ)))] with t ha hb
  have h1 : i-1 < k t := by exact_mod_cast ha
  have h2 : k t < i+1 := by exact_mod_cast hb
  omega

theorem exact_label (hr : ∀ t, 0 < t → OrderedLift n t (X t))
    (hs : ∀ t, 0 < t → trace n (X t) = a*t)
    (ht : 0 < T) (i : ℤ) (k : ℕ → ℝ → ℤ)
    (hl : ∀ j, Tendsto (fun t => X t (k j t)) (𝓝 T) (𝓝 (X T (j+i)))) :
    ∀ᶠ t in 𝓝 T, k 0 t = i := by
  have hh := tendsto_finsetSum (range n) (f := fun j t => X t (k j t))
    (a := fun j => X T (j+i)) (fun j _ => hl j)
  have he : (∑ j ∈ range n, X T (j+i)) = a*T+2*T*i := by
    have hz := shift_trace (hr T ht) i
    rw [hs T ht] at hz
    exact hz
  rw [he] at hh
  have hd : Tendsto (fun t : ℝ => t) (𝓝 T) (𝓝 T) := tendsto_id
  have ha := (hh.sub (hd.const_mul a)).div (hd.const_mul 2) (by positivity)
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity : 2*T ≠ 0)] at ha
  apply stable
  refine ha.congr' ?_
  filter_upwards [eventually_gt_nhds ht,local_labels hr ht i k hl] with t hp hv
  have hz := shift_trace (hr t hp) (k 0 t)
  rw [hs t hp] at hz
  have hu : ∑ j ∈ range n, X t (k j t) = a*t+2*t*k 0 t := by
    rw [← hz,trace]
    exact sum_congr rfl fun j hj => by rw [hv j hj]
  simp only [Pi.div_apply,hu,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (by positivity : 2*t ≠ 0)]

end ThetaRows

end
end HeatKernel.FirstFoot
