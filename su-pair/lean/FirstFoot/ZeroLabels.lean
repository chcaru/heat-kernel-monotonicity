/-
A locally ordered set of one period of predictions can move only by a common integer shift.
-/
import FirstFoot.ZeroPredict

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ}

theorem consecutive_labels {k : ℕ → ℤ} (hn : 0 < n)
    (ha : ∀ j ∈ range (n-1), k j < k (j+1))
    (hb : k (n-1) < k 0+n) (j : ℕ) (hj : j < n) : k j = j+k 0 := by
  have he (u d : ℕ) (hd : u+d < n) : k u + d ≤ k (u+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hh := ha (u+d) (mem_range.mpr (by omega))
      specialize ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have h0 := he 0 j (by omega)
  have h1 := he j (n-1-j) (by omega)
  rw [show j+(n-1-j) = n-1 by omega] at h1
  rw [zero_add] at h0
  omega

theorem local_labels {X : ℝ → ℤ → ℝ} (hr : ∀ t, 0 < t → OrderedLift n t (X t))
    (ht : 0 < T) (i : ℤ) (k : ℕ → ℝ → ℤ)
    (hl : ∀ j, Tendsto (fun t => X t (k j t)) (𝓝 T) (𝓝 (X T (j+i)))) :
    ∀ᶠ t in 𝓝 T, ∀ j ∈ range n, k j t = j+k 0 t := by
  have hn := (hr T ht).degree_pos ht
  have ha : ∀ᶠ t in 𝓝 T, ∀ j ∈ range (n-1), X t (k j t) < X t (k (j+1) t) := by
    rw [Finset.eventually_all]
    exact fun j _ => (hl j).eventually_lt (hl (j+1)) ((hr T ht).strict (by omega))
  have hh : X T (((n-1:ℕ):ℤ)+i) < X T (((0:ℕ):ℤ)+i)+2*T := by
    rw [← (hr T ht).shift]
    exact (hr T ht).strict (by omega)
  have hb := (hl (n-1)).eventually_lt ((hl 0).add
    ((tendsto_id : Tendsto id (𝓝 T) (𝓝 T)).const_mul 2)) hh
  filter_upwards [eventually_gt_nhds ht,ha,hb] with t hT h1 h2 j hj
  refine consecutive_labels (k := fun u => k u t) hn
    (fun u hu => (hr t hT).strict.lt_iff_lt.mp (h1 u hu)) ?_ j (mem_range.mp hj)
  apply (hr t hT).strict.lt_iff_lt.mp
  rw [(hr t hT).shift]
  exact h2

end ThetaRows

end
end HeatKernel.FirstFoot
