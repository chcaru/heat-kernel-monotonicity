/-
Rotate and divide the double blocks by two to pass back to the D₄ chart.
-/
import PolarHeat.FourCoweightTest
import PolarHeat.DoubleRotationImage

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

def halfBlocks (b : Fin 4 → V) := fun i => (1/2:ℝ) • blocks b i

theorem round_trip (b : Fin 4 → V) : blocks (halfBlocks b) = b := by
  funext i
  fin_cases i <;> simp [halfBlocks,blocks] <;> module

lemma block_chart (h : Chart r b) : Chart (r/2) (halfBlocks b) := by
  obtain ⟨T,ht,hm,_⟩ := h.double_rotation
  have he (i j) : ⟪blocks b i,blocks b j⟫ = 2 * ⟪b i,b j⟫ := by
    have ha := hm (b i + b j)
    rw [map_add,norm_add_sq_real,norm_add_sq_real,hm,hm,ht,ht] at ha
    linarith
  have hl (i) : ‖halfBlocks b i‖^2 = r/2 := by
    rw [halfBlocks,← ht,norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      hm,h.size]
    ring
  refine ⟨⟨⟨fun i => by rw [hl];exact half_pos h.positive,fun i j hij => ?_⟩,hl⟩,?_⟩
  · rw [halfBlocks,halfBlocks,real_inner_smul_left,real_inner_smul_right,he,h.hf.ortho i j hij]
    ring
  apply top_unique
  rw [← space_blocks h.spans]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  convert! (space (halfBlocks b)).smul_mem (2:ℝ) (space_mem (halfBlocks b) i) using 1
  simp [halfBlocks,smul_smul]
end
end PolarHeat.Enlarged
