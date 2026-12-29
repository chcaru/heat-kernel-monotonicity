/-
The four axis operations and the half-integral reflection generating the enlarged symmetries.
-/
import PolarHeat.FourLists

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


inductive Action (T : V ≃ₗᵢ[ℝ] V) (A B C D : V) : Prop
  | first : T A = -A →
      T B = B →
      T C = C →
      T D = D → Action T A B C D
  | last : T A = A →
      T B = B →
      T C = C →
      T D = -D → Action T A B C D
  | middle : T A = A →
      T B = C →
      T C = B →
      T D = D → Action T A B C D
  | endSwap : T A = A →
      T B = B →
      T C = D →
      T D = C → Action T A B C D
  | half : T A = (1/2:ℝ) • (A+B+C+D) →
      T B = (1/2:ℝ) • (A+B-C-D) →
      T C = (1/2:ℝ) • (A-B+C-D) →
      T D = (1/2:ℝ) • (A-B-C+D) → Action T A B C D

lemma Action.scale (h : Action T A B C D) (r : ℝ) :
    Action T (rescale r A) (rescale r B) (rescale r C) (rescale r D) := by
  cases h with
  | first e₁ e₂ e₃ e₄ =>
    apply Action.first <;> simp only [rescale,map_smul,e₁,e₂,e₃,e₄,smul_neg]
  | last e₁ e₂ e₃ e₄ =>
    apply Action.last <;> simp only [rescale,map_smul,e₁,e₂,e₃,e₄,smul_neg]
  | middle e₁ e₂ e₃ e₄ =>
    apply Action.middle <;> simp only [rescale,map_smul,e₁,e₂,e₃,e₄]
  | endSwap e₁ e₂ e₃ e₄ =>
    apply Action.endSwap <;> simp only [rescale,map_smul,e₁,e₂,e₃,e₄]
  | half e₁ e₂ e₃ e₄ =>
    apply Action.half <;> simp only [rescale,map_smul,e₁,e₂,e₃,e₄] <;> module

lemma Quad.half (h : Quad r u v w z) (he : m.n = u-(v+w+z)) :
    Action m.linear u v w z := by
  have hr := h.pos
  have hn : ‖m.n‖ ^ 2 = 4*r := by
    rw [he]
    simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,h.hu,h.hv,
      h.hw,h.hz,h.uv,h.uw,h.uz,h.vw,h.vz,h.wz]
    ring
  have h1 : ⟪m.n,u⟫ = r := by
    rw [he,real_inner_comm,inner_sub_right,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,h.hu,h.uv,h.uw,h.uz]; ring
  have h2 : ⟪m.n,v⟫ = -r := by
    simp [he,inner_sub_left,inner_add_left,real_inner_comm v w,real_inner_comm v z,h.uv,h.vw,h.vz,h.hv]
  have h3 : ⟪m.n,w⟫ = -r := by
    simp [he,inner_sub_left,inner_add_left,real_inner_comm w z,h.uw,h.vw,h.wz,h.hw]
  have h4 : ⟪m.n,z⟫ = -r := by
    simp [he,inner_sub_left,inner_add_left,h.uz,h.vz,h.wz,h.hz]
  have he₁ : 2*r/(4*r) = 1/2 := by field_simp; norm_num
  have he₂ : 2*(-r)/(4*r) = -1/2 := by field_simp; norm_num
  apply Action.half
  · rw [Mirror.linear_eq,hn,h1,he₁,he]; module
  · rw [Mirror.linear_eq,hn,h2,he₂,he]; module
  · rw [Mirror.linear_eq,hn,h3,he₂,he]; module
  · rw [Mirror.linear_eq,hn,h4,he₂,he]; module
end
end PolarHeat.PDE.Four
