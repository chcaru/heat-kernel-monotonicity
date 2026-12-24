/-
One independent ordered product at each time already gives differentiability of its labels.
-/
import FirstFoot.ZeroPin

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m r σ : ℕ} {y T : ℝ} {X : ℝ → ℤ → ℝ}

theorem select_label (h : ∀ t (ht : 0 < t), Roots m r σ y ht (X t)) (b : ℝ → ℝ) :
    ∃ k : ℝ → ℤ, ∀ s, 0 < s → ∀ z, (bank m (σ+1) y r).eval s z = 0 →
      |X s (k s)-b s| ≤ |z-b s| := by
  let f := bank m (σ+1) y r
  suffices hs : ∀ s, ∃ i : ℤ, 0 < s → ∀ z, f.eval s z = 0 →
      |X s i-b s| ≤ |z-b s| by
    choose k hk using hs
    exact ⟨k,hk⟩
  intro s
  by_cases hp : 0 < s
  · have hz : f.eval s (X s 0) = 0 := ((h s hp).detects _).mpr ⟨0,rfl⟩
    have hc : Continuous (f.eval s) :=
      continuous_iff_continuousAt.mpr fun x => (f.derivative hp x).continuousAt
    obtain ⟨u,hu,he⟩ := nearest hc ⟨_,hz⟩ (b s)
    obtain ⟨j,rfl⟩ := ((h s hp).detects _).mp hu
    exact ⟨j,fun _ => he⟩
  exact ⟨0,fun hs => False.elim (hp hs)⟩

theorem label_velocity (h : ∀ t (ht : 0 < t), Roots m r σ y ht (X t)) (i : ℤ)
    (ht : 0 < T) :
    HasDerivAt (fun t => X t i) (speed (bank m (σ+1) y r) T (X T i)) T := by
  let f := bank m (σ+1) y r
  let v (j : ℕ) := speed f T (X T (j+i))
  choose k hk using fun j : ℕ => select_label h (ray T (X T (j+i)) (v j))
  have hp (j : ℕ) : X T (k j T) = X T (j+i) ∧
      HasDerivAt (fun t => X t (k j t)) (v j) T :=
    heat_predict ht (((h T ht).detects _).mpr ⟨_,rfl⟩) ((h T ht).simple (j+i)) (hk j)
  have hl (j : ℕ) : Tendsto (fun t => X t (k j t)) (𝓝 T) (𝓝 (X T (j+i))) := by
    rw [← (hp j).1]
    exact (hp j).2.continuousAt
  have he := exact_label (fun t ht => (h t ht).row) (fun t ht => (h t ht).trace_sum) ht i k hl
  have hh := (hp 0).2
  simp only [v,Nat.cast_zero,zero_add] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [he] with t hs
  rw [hs]

end ThetaRows

end
end HeatKernel.FirstFoot
