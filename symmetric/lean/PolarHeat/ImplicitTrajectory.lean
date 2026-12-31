/-
Bounded weak trajectories on all uniform time grids.
-/
import PolarHeat.BackwardEvolution

open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

structure Scheme {D : Submodule ℝ V} (G : D →ₗ[ℝ] V) (l : StrongDual ℝ V) where
  atStep : ℝ → ℕ → StrongDual ℝ V
  start : ∀ h, atStep h 0 = l
  bound : ∀ h n, ‖atStep h n‖ ≤ ‖l‖
  law : ∀ {h : ℝ}, 0 < h → ∀ n, ∀ u : D, atStep h (n+1) u.val - atStep h n u.val =
    h * atStep h (n+1) (G u)

theorem Dissipative.scheme (q : Dissipative G) (l : StrongDual ℝ V) :
    Nonempty (Scheme G l) := by
  choose W hW eW using fun h => q.step (le_max_right h 0)
  let L (h : ℝ) (n : ℕ) := (W h)^[n] l
  have hl (h : ℝ) (n : ℕ) : L h (n+1) = W h (L h n) := Function.iterate_succ_apply' _ _ _
  refine ⟨L,fun _ => rfl,?_,?_⟩
  · intro h n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hl]
      exact (hW h _).trans ih
  intro h hh n u
  rw [hl]
  simpa only [max_eq_left hh.le] using eW h (L h n) u

end
end PolarHeat.Riemann.Diffusion
