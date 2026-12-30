/-
Every frame is a rotation of the base frame. A spare reflection corrects orientation.
-/
import PolarHeat.GrassmannColumns

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

attribute [local instance] frobenius

variable {A B : Frame}

theorem pole (D : G) (a : Nine) (i : Three) : (D * axes 0) a i = D a (front i) := by
  simp [axes,Matrix.mul_apply]

theorem spare : reflect 8 * axes 0 = axes 0 := by
  ext a i
  have hi : (8 : Nine) ≠ front i := by
    intro h
    have hv : 8 = i.val := congrArg (fun j : Nine => j.val) h
    have := i.isLt
    omega
  rw [pole]
  simp [reflect,diagonal_apply,axes]
  split_ifs <;> grind

theorem Stiefel.reached (h : Stiefel A) : ∃ g : SO, g.val * axes 0 = A := by
  obtain ⟨D,hd,hc⟩ := h.columns
  have he : D * axes 0 = A := by
    ext a i
    rw [pole]
    exact congrArg (fun w : Ambient => w a) (hc i)
  rcases orient hd with ho|ho
  · exact ⟨⟨D,ho⟩,he⟩
  have ht : D.det = -1 := by
    have := (mem_specialOrthogonalGroup_iff.mp ho).2
    rw [det_neg,Fintype.card_fin] at this
    norm_num at this
    linarith
  have hg : D * reflect 8 ∈ specialOrthogonalGroup Nine ℝ := by
    rw [mem_specialOrthogonalGroup_iff]
    refine ⟨(orthogonalGroup Nine ℝ).mul_mem hd (reflection 8),?_⟩
    rw [det_mul,ht,reflect,det_diagonal]
    simp [prod_ite_eq]
  exact ⟨⟨_,hg⟩,by change D * reflect 8 * axes 0 = _; rw [Matrix.mul_assoc,spare,he]⟩

end
end PolarHeat.Grassmann
