/-
The differential intertwines corresponding joint subspaces, preserving their dimensions.
-/
import PolarHeat.JacobiDetection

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

omit [Fintype ι] [InnerProductSpace ℝ V] in
lemma signs_unique (s : Simple Q) {i j : ι} (ha : x = (Q i).a ∨ x = -(Q i).a)
    (hb : x = (Q j).a ∨ x = -(Q j).a) : i = j := by
  apply s.distinct
  rcases ha with rfl|rfl
  · exact hb
  rcases hb with he|he
  · exact Or.inr (by rw [← he,neg_neg])
  exact Or.inl (neg_injective he)

lemma reverse_sign {x : V} {y : W} (ha : A x = y ∨ A x = -y) :
    A.symm y = x ∨ A.symm y = -x := by
  rcases ha with he|he
  · exact .inl (by rw [← he,A.symm_apply_apply])
  right
  apply A.injective
  rw [A.apply_symm_apply,map_neg,he,neg_neg]

namespace Aligned
variable (h : Aligned J K A B) {i : ι} {j : κ} {z : K.E}
include h

theorem maps (p : Simple P) (ha : A (Q i).a = (P j).a ∨ A (Q i).a = -(P j).a)
    (hw : w ∈ J.root i) : B w ∈ K.root j := by
  have hz (k : κ) (hk : k ≠ j) : (K.root k).starProjection (B w) = 0 :=
    by_contra fun hv => hk (signs_unique p (h.hits hw hv) ha)
  have hh := K.resolve (B w)
  rw [h.perpendicular_axis hw,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    sum_eq_single j] at hh
  · rw [mem_iff_norm_starProjection]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh.symm
  · intro k _ hk
    simp [hz k hk]
  simp

theorem multiplicity (s : Simple Q) (p : Simple P)
    (ha : A (Q i).a = (P j).a ∨ A (Q i).a = -(P j).a) : (Q i).m = (P j).m := by
  have he : (J.root i).map (B.toLinearEquiv : J.E →ₗ[ℝ] K.E) = K.root j := by
    apply le_antisymm
    · rintro _ ⟨w,hw,rfl⟩
      exact h.maps p ha hw
    intro z hz
    exact ⟨_,h.symm.maps s (reverse_sign ha) hz,B.apply_symm_apply z⟩
  have hi := (B.toLinearEquiv.ofSubmodules _ _ he).finrank_eq
  rw [← J.rank,← K.rank,hi]
end Aligned
end
end PolarHeat.JacobiFrame
