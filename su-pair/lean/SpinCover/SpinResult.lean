/-
Both points over minus identity on Spin(2r), r ≥ 3, are nondegenerate strict heat minima for every positive time.
-/
import SpinCover.SpinAntipode

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

/-- The source is the identity. Haar measure is probability, and the frame is
orthonormal for half the real trace form pulled back by the vector cover.
The second-derivative test is on actual one-parameter subgroups. -/
theorem spin_cold (hn : 6 ≤ n) (he : Even n) :
    (blade (n:=n)).range = products n ∧ IsCoveringMap (cover (n:=n)) ∧
    (∃ g h : GroupEl n, g ≠ h ∧ ∀ y : GroupEl n, rep (cover y) = -1 ↔ y = g ∨ y = h) ∧
    ∃ u : ℝ → Space n, (∀ a : Frame n, Fundamental a u) ∧
      (∀ a : Frame n, ∀ v, Fundamental a v → ∀ t : ℝ, 0 < t → v t = u t) ∧
      ∀ t : ℝ, 0 < t → ∀ g : GroupEl n, rep (cover g) = -1 →
        g ∈ Subgroup.center (GroupEl n) ∧ StrictMinimum (u t) g ∧
        0 < deriv (fun s => u s g) t ∧
        (∀ X : Tangent n, deriv (fun r => u t (g * move X r)) 0 = 0) ∧
        (∀ X : Tangent n, X ≠ 0 → 0 < deriv (deriv (fun r => u t (g * move X r))) 0) := by
  have hn' : 0 < n := by omega
  have h₂ : 2 ≤ n := by omega
  obtain ⟨a⟩ := frame_exists n
  obtain ⟨u,p⟩ := exists_kernel h₂ he a
  refine ⟨blade_range hn' he,covering hn' he,over_antipode h₂ he,u,p.intrinsic h₂ he,
    fun b _ q _ ht => q.unique (p.intrinsic h₂ he b) ht,?_⟩
  intro t ht g hg
  refine ⟨central hn' he hg,p.strict hn he ht hg,p.increasing h₂ he ht hg,?_,?_⟩
  · intro X
    rw [ray_first (p.regular t ht),p.critical hn he ht hg]
  intro X hx
  rw [ray_second (p.regular t ht)]
  exact p.positive_definite hn he ht hg X hx
end
end HeatKernel.Spin
