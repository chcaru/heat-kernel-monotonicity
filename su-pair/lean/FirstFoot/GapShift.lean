/-
Compare a trajectory with a time translate. No derivative limits are needed.
-/
import FirstFoot.GapComparison
import FirstFoot.Fold

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

open GapOrder

variable {n : ℕ} (m : Trajectory n)

def slide (a : ℝ) (ha : 0 ≤ a) : Solution where
  X := fun t => m.X (t+a)
  v := fun t => m.v (t+a)
  F := fun t => m.F (t+a)
  cont := fun i => (m.cont i).comp (continuousOn_id.add continuousOn_const)
    (fun _ ht => add_nonneg ht ha)
  strict := fun t h => (m.row (t+a) (add_pos_of_pos_of_nonneg h ha)).strict
  law := fun t h => m.law (t+a) (add_pos_of_pos_of_nonneg h ha)
  velocity := fun i t h =>
    (m.velocity i _ (add_pos_of_pos_of_nonneg h ha)).comp_add_const t a
  accel := fun i t h =>
    (m.accel i _ (add_pos_of_pos_of_nonneg h ha)).comp_add_const t a

theorem slide_limit (i : ℤ) {s : ℝ}
    (h : Tendsto (fun t => m.X t i/t) atTop (𝓝 s)) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t => m.X (t+a) i/t) atTop (𝓝 s) := by
  have he := h.comp (tendsto_atTop_add_const_right _ a tendsto_id)
  have h₁ := (tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ))
  have hx := he.mul (h₁.const_add 1)
  rw [add_zero, mul_one] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hu := add_pos_of_pos_of_nonneg ht ha
  simp only [Function.comp_apply, id_eq]
  field_simp

theorem forward (hn : 0 < n)
    (hl : ∀ i, ∃ s, Tendsto (fun t => m.X t i/t) atTop (𝓝 s))
    {a T : ℝ} (ha : 0 < a) (ht : 0 < T) :
    Monotone (step (m.X T) (m.X (T+a))) := by
  have hu := Solution.compare_slopes (m.slide 0 le_rfl) (m.slide a ha.le) hn
    (s := fun _ => 0)
    (fun t h => ⟨2*(t+a-(t+0)),by linarith,affine_step
      (m.row _ (by linarith : 0 < t+0)) (m.row _ (add_pos h ha))⟩)
    (fun i j hij => by
      simp only [slide, step, zero_add, m.zero, sub_zero]
      exact (m.row _ ha).strict.monotone hij)
    monotone_const
    (fun i => by
      obtain ⟨s,h⟩ := hl i
      simp only [step, slide, add_zero, sub_div]
      have hs := (m.slide_limit i h a ha.le).sub h
      rw [sub_self] at hs
      exact hs)
    ht
  simpa only [slide,add_zero] using hu

end Trajectory

end
end HeatKernel.FirstFoot
