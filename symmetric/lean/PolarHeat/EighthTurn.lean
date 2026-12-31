/-
Rotation by π/4 in the given ordered axes, with the two metric scales used in B₂ and C₂.
-/
import PolarHeat.RankTwo

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open ClassicalType
variable {a : Fin 2 → V}

def rotate (a : Fin 2 → V) (t : ℝ) : Fin 2 → V :=
  ![cos t • a 0 + sin t • a 1, -(sin t) • a 0 + cos t • a 1]

def diagonal (a : Fin 2 → V) := ![a 0+a 1,a 1-a 0]
def halfDiagonal (a : Fin 2 → V) := fun i => (1/2:ℝ) • diagonal a i

lemma diagonal_scales (a : Fin 2 → V) (i : Fin 2) :
    diagonal a i = √2 • rotate a (π/4) i ∧
    halfDiagonal a i = (√2/2) • rotate a (π/4) i := by
  have he : √2 * (√2/2) = 1 := by rw [← mul_div_assoc,mul_self_sqrt (by norm_num)];norm_num
  have hd : diagonal a i = √2 • rotate a (π/4) i := by
    fin_cases i <;> simp [rotate,diagonal,sin_pi_div_four,cos_pi_div_four,
      smul_add,smul_smul,he]
    abel
  rw [halfDiagonal,hd,smul_smul]
  exact ⟨rfl,by rw [show 1/2*√2 = √2/2 by ring]⟩

omit [InnerProductSpace ℝ V] in
lemma neg_axis (x y : V) : cube ![x,-y] = Submodule.span ℤ ({x,y} : Set V) := by
  rw [cube_two]
  apply le_antisymm <;> apply Submodule.span_le.mpr <;>
    simp [Set.insert_subset_iff]
  · exact ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
  · exact ⟨Submodule.subset_span (by simp),(Submodule.span ℤ ({x,-y} : Set V)).neg_mem_iff.mp
      (Submodule.subset_span (by simp))⟩
end
end PolarHeat.Enlarged
