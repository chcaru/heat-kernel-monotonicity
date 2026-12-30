/-
Two Jacobi frames with the same metric pullback can mix only equal roots up to sign.
-/
import PolarHeat.JacobiPolarization
import PolarHeat.FrequencyRecovery
import PolarHeat.RootMass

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

structure Aligned (J : JacobiFrame Q) (K : JacobiFrame P)
    (A : V ≃ₗᵢ[ℝ] W) (B : J.E ≃ₗᵢ[ℝ] K.E) : Prop where
  axis : ∀ v : V, K.axis (A v) = B (J.axis v)
  lengths : ∀ x w, K.form (A x) (B w) = J.form x w

namespace Aligned
variable (h : Aligned J K A B) {i : ι} {j : κ} {z : K.E}
include h

theorem symm : Aligned K J A.symm B.symm where
  axis w := by
    apply B.injective
    rw [B.apply_symm_apply,← h.axis,A.apply_symm_apply]
  lengths x z := by rw [← h.lengths,A.apply_symm_apply,B.apply_symm_apply]

theorem sign (hw : w ∈ J.root i) (hz : z ∈ K.root j) (hn : ⟪B w,z⟫ ≠ 0) :
    A (Q i).a = (P j).a ∨ A (Q i).a = -(P j).a := by
  obtain ⟨u,rfl⟩ := B.surjective z
  rw [B.inner_map_map] at hn
  have he (x : V) : sinc (π * ⟪(Q i).a,x⟫)^2 = sinc (π * ⟪(P j).a,A x⟫)^2 := by
    have h₁ := J.polarization hw x u
    have h₂ := K.polarization hz (A x) (B w)
    rw [← map_add,add_comm u w,h.lengths,h.lengths,h.lengths,B.inner_map_map,
      real_inner_comm w u] at h₂
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hn)
    linarith only [h₁,h₂]
  apply shape
  intro y
  obtain ⟨x,rfl⟩ := A.surjective y
  rw [A.inner_map_map]
  have hh (t : ℝ) := he (t • x)
  simp only [real_inner_smul_right,map_smul] at hh
  exact le_antisymm (freq_le hh) (freq_le (fun t => (hh t).symm))
end Aligned
end
end PolarHeat.JacobiFrame
