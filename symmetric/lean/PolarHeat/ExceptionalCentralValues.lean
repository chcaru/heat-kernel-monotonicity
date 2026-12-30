/-
All extra bisectors are active with the displayed inner products after restoring the scale.
-/
import PolarHeat.ExceptionalRadialCell

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Ray
variable {v : Ray n} (f : Frame r a w) (h : v.Valid T)

theorem minuscule6 : ∀ i, E6.θ i = 1 ↔ i = 0 ∨ i = 5 := by decide +kernel
theorem minuscule7 : ∀ i, E7.θ i = 1 ↔ i = 6 := by decide +kernel
theorem minuscule8 : ∀ i, E8.θ i ≠ 1 := by decide +kernel

theorem pair6 {a : Fin 6 → V} (g : Diagram r a) (i) (hi : E6.θ i = 1) :
    ⟪weights E6 a i,six.point (weights E6 a)⟫ = 2*r/3 ∧ ‖weights E6 a i‖^2 = 4*r/3 := by
  rw [weight_point six (g.gram_dual checked6 orbits6), ← real_inner_self_eq_norm_sq,
    g.gram_dual checked6 orbits6]
  have he : six.pairing (E6.M i) = 12 ∧ E6.M i i = 4 := by
    rcases (minuscule6 i).mp hi with rfl|rfl <;> decide +kernel
  rw [he.1,he.2,show E6.δ=3 by rfl,show six.N=6 by rfl]
  push_cast
  constructor <;> ring

theorem pair7 {a : Fin 7 → V} (g : Diagram r a) (i) (hi : E7.θ i = 1) :
    ⟪weights E7 a i,seven.point (weights E7 a)⟫ = 3*r/4 ∧ ‖weights E7 a i‖^2 = 3*r/2 := by
  rw [weight_point seven (g.gram_dual checked7 orbits7), ← real_inner_self_eq_norm_sq,
    g.gram_dual checked7 orbits7,(minuscule7 i).mp hi,show seven.pairing (E7.M 6) = 12 by decide +kernel,
    show E7.M 6 6=3 by decide +kernel,show E7.δ=2 by rfl,show seven.N=8 by rfl]
  push_cast
  constructor <;> ring

end Ray

end
end PolarHeat.Exceptional
