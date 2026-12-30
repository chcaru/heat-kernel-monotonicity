/-
Compute in the fixed Euclidean basis and its metric dual.
-/
import PolarHeat.DeterminantVariation

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

local notation "N" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

def coefficients (G : Form E) : Matrix N N ℝ := fun i j => G (e i) (e j)

def volumeFactor (G : Form E) := √(coefficients G).det

def dual (G : Form E) (v : E) := G.inverse (innerSL ℝ v)

theorem lower {G : Form E} (p : Positive G) (u v : E) : G u (dual G v) = ⟪v,u⟫ := by
  rw [p.symm,dual,show G (G.inverse (innerSL ℝ v)) = innerSL ℝ v from
    (p.invertible.inverse_apply_eq.mp rfl).symm]
  rfl

def dualMatrix (G : Form E) : Matrix N N ℝ := fun i j => ⟪e i,dual G (e j)⟫

theorem product (G B : Form E) (i j : N) :
    (coefficients G * dualMatrix B) i j = G (e i) (dual B (e j)) := by
  rw [Matrix.mul_apply]
  simpa only [coefficients,dualMatrix,map_sum,map_smul,smul_eq_mul,mul_comm] using
    congrArg (G (e i)) ((e).sum_repr' (dual B (e j)))

theorem gram_identity {G : Form E} (p : Positive G) : coefficients G * dualMatrix G = 1 := by
  ext i j
  rw [product,lower p,real_inner_comm,(e).inner_eq_ite,Matrix.one_apply]
end Flux
end
end PolarHeat.Geometry
