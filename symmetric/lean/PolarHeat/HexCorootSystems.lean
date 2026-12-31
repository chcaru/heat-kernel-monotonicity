/-
The two simple roots have the A₂ Cartan matrix, with the third root their sum.
-/
import PolarHeat.HexCoweightCriterion

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

def triangle (A B : V) (d : ℝ) : Prop :=
  0 < d ∧ (A-B)+(A+B) = (2:ℝ) • A ∧ ‖(2:ℝ) • A‖^2 = d ∧
  ‖A-B‖^2 = d ∧ ‖A+B‖^2 = d ∧ 2 * ⟪A-B,A+B⟫ = -d

def periods (A B : V) := Submodule.span ℤ
  ({corootOf ((2:ℝ) • A),corootOf (A-B),corootOf (A+B)} : Set V)

lemma lengths (h : HexFrame r u v) :
    triangle (rescale r u) (rescale r v) (4/r) := by
  have hr := h.pos
  refine ⟨by positivity,by module,?_,?_,?_,?_⟩ <;>
    simp only [rescale,norm_add_sq_real,norm_sub_sq_real,norm_smul,mul_pow,
      inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u v,real_inner_self_eq_norm_sq,h.first,h.last,h.ortho,
      Real.norm_of_nonneg (inv_pos.mpr hr).le,Real.norm_of_nonneg two_pos.le] <;>
    field_simp <;> ring

lemma period_set (h : HexFrame r u v) :
    periods (rescale r u) (rescale r v) = hex u v := by
  have ha : ‖u-v‖^2 = 4*r := by rw [norm_sub_sq_real,h.first,h.last,h.ortho];ring
  have hb : ‖u+v‖^2 = 4*r := by rw [norm_add_sq_real,h.first,h.last,h.ortho];ring
  unfold periods
  rw [dual_double h.pos h.first, show rescale r u-rescale r v = rescale r (u-v) from (smul_sub ..).symm,
    show rescale r u+rescale r v = rescale r (u+v) from (smul_add ..).symm,
    dual_scaled h.pos (by norm_num : (0:ℝ)<4) ha,
    dual_scaled h.pos (by norm_num : (0:ℝ)<4) hb,show (2/4:ℝ) = 1/2 by norm_num]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    obtain ⟨hu,hw⟩ := in_hex u v
    rintro _ (rfl|rfl|hz)
    · exact hu
    · convert! (hex u v).sub_mem hu hw using 1
      module
    rw [Set.mem_singleton_iff.mp hz]
    exact hw
  exact Submodule.span_mono (by simp [Set.subset_def])
end
end PolarHeat.Enlarged
