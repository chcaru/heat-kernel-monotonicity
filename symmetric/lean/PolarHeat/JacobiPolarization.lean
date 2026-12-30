/-
Polarization isolates the contribution of each root space without an a priori orthogonality hypothesis.
-/
import PolarHeat.JacobiFrame

open Filter Real Module Finset Submodule
open scoped Topology RealInnerProductSpace

namespace PolarHeat.JacobiFrame
noncomputable section
open PDE
attribute [local instance] normed inner finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
    {Q : ι → Factor V} (J : JacobiFrame Q) {x : V} {w : J.E}

lemma disjoint_row {i : ι} (hw : w ∈ J.root i) :
    J.axis.toLinearMap.range.starProjection w = 0 ∧
    ∀ j, j ≠ i → (J.root j).starProjection w = 0 := by
  classical
  have he := J.resolve w
  rw [← add_sum_erase _ _ (mem_univ i),starProjection_eq_self_iff.mpr hw] at he
  have ha : 0 ≤ ∑ j ∈ univ.erase i, ‖(J.root j).starProjection w‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hb := sq_nonneg ‖J.axis.toLinearMap.range.starProjection w‖
  have hz : ‖J.axis.toLinearMap.range.starProjection w‖^2 = 0 := by linarith only [ha,hb,he]
  refine ⟨by simpa using hz,?_⟩
  intro j hj
  have hm := (sum_eq_zero_iff_of_nonneg (s := univ.erase i) (f := fun j =>
      ‖(J.root j).starProjection w‖^2) fun _ _ => sq_nonneg _).mp
    (by linarith only [ha,hb,he]) j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  simpa using hm

lemma polarization {i : ι} (hw : w ∈ J.root i) (x : V) (z : J.E) :
    J.form x (w+z) - J.form x z - J.form x w =
      sinc (π * ⟪(Q i).a,x⟫)^2 * (2*⟪w,z⟫) := by
  obtain ⟨ha,hb⟩ := J.disjoint_row hw
  simp only [form,map_add,ha,zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_sub_add_left_eq_sub,← sum_sub_distrib]
  rw [sum_eq_single i]
  · have hi : ⟪w,(J.root i).starProjection z⟫ = ⟪w,z⟫ := by
      rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hw]
    rw [starProjection_eq_self_iff.mpr hw,← real_inner_self_eq_norm_sq,
      real_inner_add_add_self,hi,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  · intro j _ hj
    simp [hb j hj]
  simp

end
end PolarHeat.JacobiFrame
