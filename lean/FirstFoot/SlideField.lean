/-
Shift an infinite field by a fixed integer. A regular part also carries an additive change of origin.
-/
import FirstFoot.SlideFold
import FirstFoot.FromMotion

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n p : ℕ} {a : ℤ} {X Y g : ℤ → ℝ} {K : ℝ → ℝ}

theorem Field.slide (h : Field K X Y) (a : ℤ) :
    Field K (FirstFoot.slide a X) (FirstFoot.slide a Y) := by
  intro i
  exact (Equiv.addRight a).hasSum_iff.mpr (h (i+a))

def restore (p : ℕ) (g : ℤ → ℝ) (i : ℤ) : ℝ := g (i-p)+p

theorem correction_restore (p : ℕ) (g : ℤ → ℝ) :
    correction (restore p g) = slide (-(p:ℤ)) (correction g) := by
  funext i
  unfold correction slide restore
  rw [← sub_eq_add_neg]
  push_cast
  ring

theorem restore_field (hg : Field signedBose (slide p X) (correction g)) :
    Field signedBose X (correction (restore p g)) := by
  have hh := hg.slide (-(p:ℤ))
  rw [correction_restore]
  have he : slide (-(p:ℤ)) (slide p X) = X := by
    funext i
    simp [slide]
  rw [he] at hh
  exact hh

def Trajectory.labels (m : Trajectory n) (a : ℤ) : Trajectory n where
  X t := FirstFoot.slide a (m.X t)
  v t := FirstFoot.slide a (m.v t)
  F t := FirstFoot.slide a (m.F t)
  row t ht := (m.row t ht).slide a
  law t ht := Field.slide (K := force) (m.law t ht) a
  cont i := m.cont (i+a)
  zero i := m.zero (i+a)
  velocity i := m.velocity (i+a)
  accel i := m.accel (i+a)

end
end HeatKernel.FirstFoot
