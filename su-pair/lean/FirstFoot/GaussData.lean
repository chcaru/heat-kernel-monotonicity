/-
Marked row input in terms of the Gaussian products and terminal positions alone.
-/
import FirstFoot.GaussDeform

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

structure Data (m : ℕ) (edge : ℕ := 1) where
  degree : 3 ≤ m
  turn : EdgeTurn (m+1) edge
  Y : Jets.Path m
  X : Jets.Path (m+1)
  Z : Jets.Path (m+2)
  H : Product Y m 0 (m+1) turn.val
  A : Product X m 1 m turn.val
  V : Product Z m 2 (m+1) turn.val
  flat : ∀ i : ℤ, 0 ≤ i → i < m → Tendsto (fun t => Y.X t i/t) atTop (𝓝 1)
  terminal : ∀ i : ℤ, 0 ≤ i → i < m+1 →
    Tendsto (fun t => X.X t i/t) atTop (𝓝 (if i = m then 1+2*turn.val else 1))

namespace Data

variable {m : ℕ} {edge : ℕ} (h : Data m edge) {t : ℝ}

def wr : Wronskians.Data m edge where
  degree := h.degree
  turn := h.turn
  f := bank m (m+1) h.turn.val 2
  g := bank m m h.turn.val 2
  Y := h.Y
  X := h.X
  Z := h.Z
  H := by simpa only [Nat.cast_zero,zero_mul] using! h.H.rays (τ := m) (.inr rfl)
  A := by simpa only [Nat.cast_one,one_mul] using! h.A.rays (τ := m+1) (.inl rfl)
  V := by simpa only [Nat.cast_ofNat] using h.V.rays (τ := m) (.inr rfl)
  flat := h.flat
  terminal := h.terminal

theorem inputs (h : Data m) (ht : 0 < t) :
    ∃ A : Deformation (h.wr.M.P ht),
      Turn h.wr.f t h.turn.val (h.wr.M.first t) A ∧
      ∀ j, h.wr.M.steinAt h.wr.cooling.triple.lower ht A j = tauAt m ht h.turn.val (h.Y.X t j) := by
  let c := h.wr.M.first t
  obtain ⟨hn,hp⟩ := h.A.opposite (τ := m+1) (.inl rfl) ht c
  obtain ⟨A,ha,he⟩ := make_turn m (m+1) ht c _ hn hp
  refine ⟨A,ha,fun j => ?_⟩
  funext u
  change stein (atRadius (h.Y.X t j-c) (A.values u)) = _
  rw [he,actual_weights]
  rfl

end Data

end Gaussian

end
end HeatKernel.FirstFoot
