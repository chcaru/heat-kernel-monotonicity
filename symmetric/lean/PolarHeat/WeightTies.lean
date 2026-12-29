/-
The three lifts tie exactly and lie on distinct sheets.
-/
import PolarHeat.WeightContact

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


namespace Frame
variable (h : Frame r e)
include h

lemma no_one (i) : e i ∉ coroots e := by
  simpa using h.q_small (s := {i}) (by simp) (by simp; have := h.rank;omega)

lemma no_two (hij : i ≠ j) : e i + e j ∉ coroots e := by
  simpa [hij] using h.q_small (s := {i,j}) (by simp [hij]) (by simp [hij]; have := h.rank;omega)

lemma weight_triple [FiniteDimensional ℝ V] [DiscreteTopology (weights e)] (hij : i ≠ j) :
    Triple (weights e) (triangle e i j) (e i) (e i + e j) := by
  have h₁ : e i ≠ 0 := fun e' => h.no_one i (e' ▸ (coroots e).zero_mem)
  have h₂ : e i + e j ≠ 0 := fun e' => h.no_two hij (e' ▸ (coroots e).zero_mem)
  have h₃ : e i ≠ e i + e j := fun e' => h.no_one j
    (by rw [show e j = 0 by simpa using e'.symm]; exact (coroots e).zero_mem)
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · have hv : 2*⟪triangle e i j,e i⟫ = ‖e i‖^2 := by
      have ht := h.triangle_pair i j {i}
      have hn := h.norm {i}
      simp [vertex,Ne.symm hij] at ht hn
      rw [ht,hn]
      ring
    have hw : 2*⟪triangle e i j,e i+e j⟫ = ‖e i+e j‖^2 := by
      have ht := h.triangle_pair i j {i,j}
      have hn := h.norm {i,j}
      simp [vertex,hij] at ht hn
      rw [ht,hn]
      ring
    obtain ⟨w,hw'⟩ := exists_nearest (weights e) (triangle e i j)
    have hc : InCell (weights e) (triangle e i j) := by
      have he : 2*⟪triangle e i j,w⟫ = ‖w‖^2 := by
        rcases h.weight_nearest hij hw' with rfl|rfl|rfl
        · simp
        · exact hv
        · exact hw
      apply cell_iff.mpr
      intro y hy
      have hb := pow_le_pow_left₀ (norm_nonneg _) (hw'.2 _ hy) 2
      rw [norm_sub_sq_real,norm_sub_sq_real,he] at hb
      linarith
    intro z
    refine ⟨h.weight_nearest hij,?_⟩
    rintro (rfl|rfl|rfl)
    · exact hc
    · exact (hc.nearest_iff (weight e i)).mpr hv
    exact (hc.nearest_iff ((weights e).add_mem (weight e i) (weight e j))).mpr hw
  obtain ⟨ha,hb⟩ := h.reciprocals
  exact ⟨1/(n:ℝ),(1-1/(n:ℝ))/2,ha,by linarith,by linarith,by unfold triangle;module⟩

end Frame
end
end PolarHeat.TypeA
