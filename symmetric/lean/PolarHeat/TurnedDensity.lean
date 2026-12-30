/-
The exact two-sphere density and its signed-coordinate root list.
-/
import PolarHeat.TurnedAxes
import PolarHeat.SphereDensity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable {a : Fin 2 → V}

theorem turned_mass (h : Weights r 0 s a R) :
    CubeList R (rescale (2*r) ∘ turn a) := by
  have hf : rescale (2*r) ∘ turn a =
      ![(1/2:ℝ) • (rescale r (a 0)+rescale r (a 1)),
        (1/2:ℝ) • (rescale r (a 0)-rescale r (a 1))] := by
    funext i
    fin_cases i <;> simp [turn,rescale] <;> module
  rw [hf]
  refine paired_list h.short (le_refl 0) ?_
  intro g hg
  rw [h.rows g hg]
  simp [Fin.sum_univ_two]

theorem turned_density {m : ℕ} {N : ι → ℕ} (h : Weights r 0 (m:ℝ) a R)
    (hs : 0 < (m:ℝ)) (p : Simple R) (hn : Natural R N) (u v : ℝ) :
    jac R N (point a u v) = |sin (π*(u+v)) * sin (π*(u-v))| ^ m := by
  obtain ⟨hu,hv⟩ := entries h.toChart u v
  rw [density h hs p hn,Fin.prod_univ_two,hu,hv,abs_mul]

theorem turned_positive (h : Weights r 0 s a R) : PositiveForm R (even a) := by
  rw [parity]
  exact PositiveForm.box _ _ (rotated h.toChart).toSquare (rotated h.toChart).spans (turned_mass h)

end Spheres
end
end PolarHeat.ClassicalType
