/-
Construct all initial velocity data of a marked row from its terminal profile.
-/
import FirstFoot.CoolTotal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n m : ℕ}

def Terminal (A : Trajectory n) (D : ℝ) :=
  ∀ i : ℤ, 0 ≤ i → i < n →
    Tendsto (fun t => A.X t i/t) atTop (𝓝 (if i = n-1 then 1+2*D else 1))

theorem Terminal.center {A : Trajectory (m+1)} {D : ℝ} (h : Terminal A D) : Center A D := by
  let u (i : ℕ) := if i = m then 1+2*D else (1:ℝ)
  refine center_of_terminal A (u := u) ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    have he := h i (by omega) (by omega)
    simpa [u] using he
  have he : ∑ i ∈ range m, u i = (m:ℝ) := by
    have : ∑ i ∈ range m, u i = ∑ _i ∈ range m, (1:ℝ) :=
      sum_congr rfl fun _ hi => if_neg (mem_range.mp hi).ne
    simpa using this
  rw [sum_range_succ,he,show u m = 1+2*D from if_pos rfl,Nat.cast_succ]
  ring

structure Data (m : ℕ) (edge : ℕ := 1) where
  degree : 3 ≤ m
  turn : EdgeTurn (m+1) edge
  Y : Jets.Path m
  X : Jets.Path (m+1)
  Z : Jets.Path (m+2)
  flat : ∀ i : ℤ, 0 ≤ i → i < m → Tendsto (fun t => Y.X t i/t) atTop (𝓝 1)
  middle : Jets.Neighbors X Y turn.val 0 1
  left : Jets.Neighbors Y X 0 turn.val (-1)
  right : Jets.Neighbors Z X (2*turn.val) turn.val 1
  terminal : Terminal middle.upper turn.val

namespace Data

variable {edge : ℕ} (h : Data m edge)

def fill : Jets.Path (m+1) where
  X := h.X.X
  v := extended h.middle.upper h.turn.val
  row := h.X.row
  cont := h.X.cont
  zero := h.X.zero
  velocity i t ht := by
    rw [extended,if_pos ht]
    exact h.X.velocity i t ht

def triple : Jets.Triple m edge where
  degree := h.degree
  turn := h.turn
  Y := h.Y
  X := h.fill
  Z := h.Z
  flat := h.flat
  middle := h.middle
  left := h.left
  right := h.right
  ends := ⟨h.terminal.center.cont,fun i => by
    change extended _ _ 0 i = _
    rw [extended,if_neg (lt_irrefl _)]
    rfl,h.terminal⟩

end Data

end Cooling

end
end HeatKernel.FirstFoot
