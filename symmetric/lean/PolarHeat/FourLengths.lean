/-
Norms of the four ordered panel vectors in the unit chart.
-/
import PolarHeat.FourClosedAlcove
import PolarHeat.NormalizeFrame

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

def ordered (b : Fin 4 → V) := axes (b 0) (b 1) (b 2) (b 3)
def sizes : Fin 4 → ℝ := ![1,Real.sqrt 3,Real.sqrt 6,Real.sqrt 2]

theorem sizes_eq (h : Chart 1 b) (i) : ‖ordered b i‖ = sizes i := by
  have hs j : 0 ≤ sizes j := by
    fin_cases j <;> simp [sizes]
  apply (sq_eq_sq₀ (norm_nonneg _) (hs i)).mp
  fin_cases i <;>
    simp [sizes,ordered,axes,norm_add_sq_real,norm_sub_sq_real,norm_smul,mul_pow,
      inner_add_left,real_inner_smul_right,h.size,h.hf.ortho,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] <;> norm_num
end
end PolarHeat.Enlarged
