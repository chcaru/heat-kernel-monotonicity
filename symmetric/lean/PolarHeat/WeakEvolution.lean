/-
Pass all discrete identities to the same limit trajectory. Times are real and independent of the step.
-/
import PolarHeat.GeneratorDifference
import PolarHeat.WeakTimeGrid

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

structure Limit (a : Scheme G l) (A : ℝ → StrongDual ℝ V) : Prop where
  bound : ∀ t, ‖A t‖ ≤ ‖l‖
  along : ∀ t v, Tendsto (fun h => a.atStep h ⌊t/h⌋₊ v) (mesh : Filter ℝ) (𝓝 (A t v))

theorem Scheme.limit (a : Scheme G l) : ∃ A, Limit a A := by
  choose A hA h using fun t : ℝ => weak_selection (fun h => a.atStep h ⌊t/h⌋₊) ‖l‖
    (norm_nonneg _) (fun h => a.bound h _)
  exact ⟨A,hA,h⟩

variable {a : Scheme G l} (b : Limit a A)
include b

theorem Limit.initial : A 0 = l := by
  ext v
  apply tendsto_nhds_unique (b.along 0 v)
  simpa only [zero_div,Nat.floor_zero,a.start] using
    (tendsto_const_nhds (x:=l v) (f:=(mesh : Filter ℝ)))

theorem Limit.remainder (ht : 0 ≤ t) (hs : 0 ≤ s) (u w : D) :
    |A t u.val - A s u.val - (t-s) * A s (G u)| ≤
      |t-s| * (‖l‖ * (2 * ‖G u-w.val‖ + |t-s| * ‖G w‖)) := by
  have d := (left_grid ht).sub (left_grid hs)
  apply le_of_tendsto_of_tendsto
    (((b.along t u.val).sub (b.along s u.val)).sub (d.mul (b.along s (G u)))).abs
    (d.abs.mul (((d.abs.mul_const ‖G w‖).const_add _).const_mul _))
  filter_upwards [mesh_pos] with h hh
  exact a.increment hh _ _ _ _

end
end PolarHeat.Riemann.Diffusion
