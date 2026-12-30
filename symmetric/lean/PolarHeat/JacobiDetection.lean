/-
Each nontrivial root subspace is detected by at least one matching root in the other frame.
-/
import PolarHeat.AlignedFrames

open Filter Real Module Finset Submodule
open scoped Topology RealInnerProductSpace

namespace PolarHeat.JacobiFrame
noncomputable section
open PDE
attribute [local instance] normed inner finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
    {Q : ι → Factor V} {J : JacobiFrame Q} {x : V} {w : J.E}

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {κ : Type} [Fintype κ] {P : κ → Factor W} {K : JacobiFrame P}
    {A : V ≃ₗᵢ[ℝ] W} {B : J.E ≃ₗᵢ[ℝ] K.E}

lemma detection (U : Submodule ℝ J.E) (w : J.E) (hh : U.starProjection w ≠ 0) :
    ⟪w,U.starProjection w⟫ ≠ 0 := by
  have he := (real_inner_self_pos.mpr hh).ne'
  rwa [U.inner_starProjection_left_eq_right w (U.starProjection w),
    starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)] at he

namespace Aligned
variable (h : Aligned J K A B) {i : ι} {j : κ} {z : K.E}
include h

theorem perpendicular_axis (hw : w ∈ J.root i) :
    K.axis.toLinearMap.range.starProjection (B w) = 0 := by
  by_contra hn
  have he := detection _ _ hn
  obtain ⟨u,hu⟩ := K.axis.toLinearMap.range.starProjection_apply_mem (B w)
  obtain ⟨v,rfl⟩ := A.surjective u
  change K.axis (A v) = _ at hu
  apply he
  rw [← hu,h.axis,B.inner_map_map]
  have hi := J.disjoint_row hw
  have ha := J.axis.toLinearMap.range.inner_starProjection_left_eq_right w (J.axis v)
  rwa [hi.1,starProjection_eq_self_iff.mpr
    (show J.axis v ∈ J.axis.toLinearMap.range from ⟨v,rfl⟩),inner_zero_left,eq_comm] at ha

theorem hits (hw : w ∈ J.root i) (hn : (K.root j).starProjection (B w) ≠ 0) :
    A (Q i).a = (P j).a ∨ A (Q i).a = -(P j).a :=
  h.sign hw ((K.root j).starProjection_apply_mem _) (detection _ _ hn)

theorem occurs (p : Simple Q) (i : ι) :
    ∃ j, A (Q i).a = (P j).a ∨ A (Q i).a = -(P j).a := by
  have h₀ : J.root i ≠ ⊥ := by
    intro he
    have hh := p.positive i
    rw [← J.rank,he] at hh
    simp at hh
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₀
  by_contra he
  have hz (j : κ) : (K.root j).starProjection (B v) = 0 :=
    by_contra fun hu => he ⟨j,h.hits hv hu⟩
  have hh := K.resolve (B v)
  rw [h.perpendicular_axis hv] at hh
  simp [hz] at hh
  exact hn hh
end Aligned
end
end PolarHeat.JacobiFrame
