/-
The three neighboring determinants at a left projection.
-/
import FirstFoot.JetNeighbors

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Ends {n : ℕ} (X : Path n) (D : ℝ) : Prop where
  cont_v : ∀ i, ContinuousOn (fun t => X.v t i) (Set.Ici 0)
  initial : ∀ i, X.v 0 i = baseSpeed n D i
  terminal : ∀ i : ℤ, 0 ≤ i → i < n →
    Tendsto (fun t => X.X t i/t) atTop (𝓝 (if i = n-1 then 1+2*D else 1))

/-- Order and products are inputs. No force law, velocities at
positive times or phase information are prescribed. -/
structure Triple (m : ℕ) (edge : ℕ := 1) where
  degree : 3 ≤ m
  turn : EdgeTurn (m+1) edge
  Y : Path m
  X : Path (m+1)
  Z : Path (m+2)
  ends : Ends X turn.val
  flat : ∀ i : ℤ, 0 ≤ i → i < m → Tendsto (fun t => Y.X t i/t) atTop (𝓝 1)
  middle : Neighbors X Y turn.val 0 1
  left : Neighbors Y X 0 turn.val (-1)
  right : Neighbors Z X (2*turn.val) turn.val 1

namespace Triple

variable {m : ℕ} {edge : ℕ} (h : Triple m edge)

def motion : Motion (m+1) edge where
  turn := h.turn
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

theorem adjacent : Adjacent h.turn.val h.motion.trajectory h.upper := by
  have he := h.right.adjacent h.middle (by norm_num)
  rw [show 2*h.turn.val-h.turn.val = h.turn.val by ring] at he
  exact he

theorem speed {t : ℝ} (ht : 0 < t) (i : ℤ) :
    h.motion.v t i / 2 = drift (h.X.X t) i + h.turn.val - ((h.lower.row t ht).tilt ht (h.motion.X t i)).mean := by
  have he := h.middle.upper_speed ht i
  rw [sub_zero] at he
  exact he

end Triple

end Jets

end
end HeatKernel.FirstFoot
