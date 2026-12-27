/-
Order of terminal slopes gives pointwise order of the trajectories.
-/
import FirstFoot.FlatInterlace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

variable {n : ℕ} {T : ℝ}
variable (A B : Trajectory n)

theorem sub_mod (ht : 0 < T) (i : ℤ) :
    A.X T (i%n)-B.X T (i%n) = A.X T i-B.X T i := by
  have he (P : Trajectory n) :
      P.X T i = P.X T (i%n)+↑(i/n)*(2*T) := by
    have h := (P.row T ht).shift_int (i%n) (i/n)
    rw [mul_comm (i/(n:ℤ)),show i%(n:ℤ)+n*(i/n)=i by rw [Int.emod_def];ring] at h
    exact h
  linarith only [he A,he B]

theorem position_le
    (hu : ∀ i ∈ labels n, ∃ x y, Tendsto (fun t => A.X t i/t) atTop (𝓝 x) ∧
      Tendsto (fun t => B.X t i/t) atTop (𝓝 y) ∧ x ≤ y)
    (ht : 0 < T) (i : ℤ) : A.X T i ≤ B.X T i := by
  have hn := (A.row T ht).degree_pos ht
  rw [← sub_nonpos,← A.sub_mod B ht]
  refine family_barrier (labels n)
    (fun i t => A.X t i-B.X t i)
    (fun i t => A.v t i-B.v t i)
    (fun i t => A.F t i-B.F t i) (fun j _ => (A.cont j).sub (B.cont j))
    (fun j _ => by simp [A.zero,B.zero]) ?_
    (fun j _ t h => (A.velocity j t h).fun_sub (B.velocity j t h))
    (fun j _ t h => (A.accel j t h).fun_sub (B.accel j t h)) ?_ _ (mod_mem hn) T ht
  · intro j hj ε hε
    obtain ⟨x,y,hx,hy,hle⟩ := hu j hj
    simpa only [sub_div] using (hx.sub hy).eventually
      (eventually_lt_nhds (show x-y < ε by linarith))
  intro j _ t h _ hm
  refine sub_nonneg.mpr (hasSum_le ?_ (B.law _ h j) (A.law _ h j))
  intro k
  have he : A.X t k-B.X t k ≤ A.X t j-B.X t j := by
    rw [← A.sub_mod B h k];exact hm _ (mod_mem hn)
  rcases lt_trichotomy j k with h₁|rfl|h₁
  · exact force_anti (sub_pos.mpr ((A.row t h).strict h₁))
      (sub_pos.mpr ((B.row t h).strict h₁)) (by linarith only [he])
  · simp
  rw [← neg_sub (B.X t j),← neg_sub (A.X t j),force_neg,force_neg,neg_le_neg_iff]
  exact force_anti (sub_pos.mpr ((B.row t h).strict h₁))
    (sub_pos.mpr ((A.row t h).strict h₁)) (by linarith only [he])

end Trajectory

end
end HeatKernel.FirstFoot
