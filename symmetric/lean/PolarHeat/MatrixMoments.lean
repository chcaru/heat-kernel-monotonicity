/-
One-variable orthogonality inside a product moment, allowing any spectator factor.
-/
import PolarHeat.MatrixBalance

open Finset Real Filter
open scoped Topology ContDiff
namespace PolarHeat.ClassicalType.Spheres
noncomputable section

variable {s t : ℝ} {j k : ℕ}

theorem matrix {X : Type} (hs : 0 < s) (T : (X → ℝ) →ₗ[ℝ] ℝ) (a H : X → ℝ) :
    Commutes s (fun i j => T (fun x => zonal s i (a x) * zonal s j (a x) * H x)) := by
  intro i j
  dsimp only
  simp only [← smul_eq_mul,← map_smul,← map_add]
  congr 1
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination zonal s i (a x) * H x * split_cos hs j (a x) -
    zonal s j (a x) * H x * split_cos hs i (a x)

end
end PolarHeat.ClassicalType.Spheres
