/-
Equality of the two extreme limiting heights forces exact reflection symmetry.
-/
import FirstFoot.ProfileStrict

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Trajectory

variable {n : ℕ} (m : Trajectory n) {a : ℤ} {T : ℝ}
  {U : ℤ → ℝ} (hn : 0 < n)
  (hu : ∀ i ∈ representatives n a,
    Tendsto (fun t => pairCenter (m.X t) a i / t) atTop (𝓝 (U i)))
  (ho : AntitoneOn U ↑(representatives n a))

include hn hu ho

theorem equal_profile (hl : U ((a+n)/2) = U ((a+1)/2)) (ht : 0 < T) (k : ℤ) :
    pairCenter (m.X T) a k = pairCenter (m.X T) a ((a+1)/2) := by
  let i := (a+1)/2
  let j := (a+n)/2
  have hr (t : ℝ) (h : 0 < t) : CenterRange (m.X t) a i j :=
    (m.reflect U hu ho h).range (m.row t h) hn rfl rfl
  have hs : Tendsto (fun t => centerSpan (m.X t) a i j/t) atTop (𝓝 0) := by
    have h := (hu i (mem_reps.mpr (by unfold i; omega))).sub
      (hu j (mem_reps.mpr (by unfold j; omega)))
    rw [show U j = U i from hl,sub_self] at h
    simpa only [centerSpan,sub_div] using h
  have hh := barrier (w := fun t => centerSpan (m.X t) a i j)
    (v := fun t => centerSpan (m.v t) a i j) (f := fun t => centerSpan (m.F t) a i j)
    ((m.continuous_center _ _).sub (m.continuous_center _ _))
    (by simp [centerSpan,pairCenter,m.zero]) hs
    (fun t h => (m.velocity_center a i t h).fun_sub (m.velocity_center a j t h))
    (fun t h => (m.accel_center a i t h).fun_sub (m.accel_center a j t h))
    (fun t h hp => sub_pos.mpr (((hr t h).extreme_lift (m.row t h) (m.law t h)).1.trans_lt
      ((hr t h).strict_lift (m.row t h) (m.law t h) hp))) T ht
  exact le_antisymm (hr T ht k).2 ((sub_nonpos.mp hh).trans (hr T ht k).1)

end Trajectory

end
end HeatKernel.FirstFoot
