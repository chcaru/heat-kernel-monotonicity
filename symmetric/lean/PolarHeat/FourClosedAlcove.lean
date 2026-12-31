/-
The closed F₄ panel region in the four coordinates of the paper.
-/
import PolarHeat.FourLengthSystems

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

def alcove (a b c d : ℝ) := a ≤ 1/2 ∧ b+c+d ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 0 ≤ d

theorem four_panel (h : Chart r b) :
    x ∈ region (panels (axes (b 0) (b 1) (b 2) (b 3))) ↔
      alcove (entry r b x 0) (entry r b x 1) (entry r b x 2) (entry r b x 3) := by
  have hr := h.positive
  simp [region,panels,Mirror.Holds,Mirror.cut,axes,h.size,inner_sub_left,alcove,entry,rescale,real_inner_smul_left]
  simp [Fin.forall_fin_succ,inner_add_left,inner_sub_left,real_inner_smul_left]
  field_simp
  constructor
  · rintro ⟨ha,hb,hc,hd,he⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  rintro ⟨ha,hb,hc,hd,he⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
end
end PolarHeat.Enlarged
