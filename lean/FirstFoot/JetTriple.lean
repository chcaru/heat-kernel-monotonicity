/-
The three neighboring determinants at a first foot.
-/
import FirstFoot.JetNeighbors

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Ends {n : ℕ} (X : Path n) : Prop where
  cont_v : ∀ i, ContinuousOn (fun t => X.v t i) (Set.Ici 0)
  initial : ∀ i, X.v 0 i = baseSpeed n i
  terminal : ∀ i : ℤ, 0 ≤ i → i < n →
    Tendsto (fun t => X.X t i/t) atTop (𝓝 (if i = n-1 then 1+2*foot n else 1))

/-- Order and products are inputs. No force law, velocities at
positive times or phase information are prescribed. -/
structure Triple (m : ℕ) where
  degree : 3 ≤ m
  Y : Path m
  X : Path (m+1)
  Z : Path (m+2)
  ends : Ends X
  flat : ∀ i : ℤ, 0 ≤ i → i < m → Tendsto (fun t => Y.X t i/t) atTop (𝓝 1)
  middle : Neighbors X Y (foot (m+1)) 0 1
  left : Neighbors Y X 0 (foot (m+1)) (-1)
  right : Neighbors Z X (2*foot (m+1)) (foot (m+1)) 1

namespace Triple

variable {m : ℕ} (h : Triple m)

def motion : Motion (m+1) where
  X := h.X.X
  v := h.X.v
  F t := pull (h.X.X t)
  row t ht := ⟨h.X.row t ht,by have := h.degree; omega⟩
  law _ ht := force_sum (h.X.tail ht)
  cont := h.X.cont
  cont_v := h.ends.cont_v
  zero := h.X.zero
  initial := h.ends.initial
  terminal := h.ends.terminal
  velocity := h.X.velocity
  accel := h.middle.upper.accel

def lower := h.left.lower
def upper := h.right.upper

theorem adjacent : Adjacent (foot (m+1)) h.motion.trajectory h.upper := by
  have he := h.right.adjacent h.middle (by norm_num)
  rw [show 2*foot (m+1)-foot (m+1) = foot (m+1) by ring] at he
  exact he

theorem speed {t : ℝ} (ht : 0 < t) (i : ℤ) :
    h.motion.v t i / 2 = drift (h.X.X t) i + foot (m+1) - (h.motion.tilts h.lower ht i).mean := by
  have he := h.middle.upper_speed ht i
  rw [sub_zero] at he
  exact he

end Triple

end Jets

end
end HeatKernel.FirstFoot
