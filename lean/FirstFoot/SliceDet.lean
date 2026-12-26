/-
Pointwise entry limits suffice for convergence of the transformed determinant.
-/
import FirstFoot.SliceColumns

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j : ℕ} {A : ℝ → Mat m} {B : Mat m}

theorem det_limit (h : ∀ i k, Tendsto (fun t => A t i k) atTop (𝓝 (B i k))) :
    Tendsto (fun t => (A t).det) atTop (𝓝 B.det) := by
  have hc : Continuous (fun x : Mat m => x.det) := continuous_id.matrix_det
  have ha : Tendsto A atTop (𝓝 B) := tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun k => h i k
  exact (hc.tendsto B).comp ha

theorem ladder_tends {f : ℝ → ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (h : ∀ k, Tendsto (fun t => f t k) atTop (𝓝 (g k))) (b a : ℕ) :
    Tendsto (fun t => ladder c (f t) b a) atTop (𝓝 (ladder c g b a)) := by
  induction b generalizing a with
  | zero => exact h a
  | succ b ih => exact (ih (a+1)).add ((ih a).const_mul c)

theorem test_limit {A : ℝ → Mat (d+j+1)} {B : Mat (d+j+1)}
    (h : ∀ i k, Tendsto (fun t => A t i k) atTop (𝓝 (B i k))) :
    Tendsto (fun t => (testCols d j (A t)).det) atTop (𝓝 (testCols d j B).det) := by
  apply det_limit
  intro i k
  exact ladder_tends (f := fun t r => A t i (atOrder (d+j) r))
    (g := fun r => B i (atOrder (d+j) r)) (fun r => h _ _) _ _

end SliceLimit

end
end HeatKernel.FirstFoot
