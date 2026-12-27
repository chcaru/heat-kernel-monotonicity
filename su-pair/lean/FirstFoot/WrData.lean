/-
The two real heat banks with their scalar ray products and terminal positions.
-/
import FirstFoot.WrProducts

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

open Jets IntegerLaw Laurent Contour RayCount Sampling

structure Data (m : ℕ) (edge : ℕ := 1) where
  degree : 3 ≤ m
  turn : EdgeTurn (m+1) edge
  f : Heat (m+2)
  g : Heat (m+2)
  Y : Jets.Path m
  X : Jets.Path (m+1)
  Z : Jets.Path (m+2)
  H : Products Y 0 f.trim.trim g.trim.trim
  A : Products X turn.val g.trim f.trim
  V : Products Z (2*turn.val) f g
  flat : ∀ i : ℤ, 0 ≤ i → i < m → Tendsto (fun t => Y.X t i/t) atTop (𝓝 1)
  terminal : ∀ i : ℤ, 0 ≤ i → i < m+1 →
    Tendsto (fun t => X.X t i/t) atTop (𝓝 (if i = m then 1+2*turn.val else 1))

namespace Data

variable {m : ℕ} {edge : ℕ} (h : Data m edge) {t : ℝ}

def cooling : Cooling.Data m edge where
  degree := h.degree
  turn := h.turn
  Y := h.Y
  X := h.X
  Z := h.Z
  flat := h.flat
  middle := upper (by have := h.degree; omega) h.A h.H
  left := lower (by have := h.degree; omega) h.A h.H
  right := upper (by omega) h.V h.A
  terminal := by
    intro i hi hi'
    rw [Nat.cast_succ,add_sub_cancel_right]
    exact h.terminal i hi (by omega)

def M := h.cooling.triple.motion

theorem neighboring (h : Data m) (ht : 0 < t) (A : Deformation (h.M.P ht))
    (ha : Turn h.f t h.turn.val (h.M.first t) A) :
    ∃ b : ℝ, 0 < b ∧ h.M.AdjacentMinor h.cooling.triple.lower h.cooling.triple.upper ht A.B b := by
  let c := h.M.first t
  obtain ⟨u,hu,hH⟩ := h.H.tilt ht c
  obtain ⟨v,hv,hV⟩ := h.V.tilt ht c
  simp only [zero_add,one_mul] at hH
  have hp : Rapid (h.M.P ht) :=
    rapid_smul (rapid_twist (law_rapid (h.X.tail ht) c)) _
  exact coefficient_identity ht ha hp (law_rapid (h.Y.tail ht) c)
    (law_rapid (h.Z.tail ht) c) hu hv hH hV

end Data

end Wronskians

end
end HeatKernel.FirstFoot
