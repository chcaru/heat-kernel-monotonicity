/-
Forty-five degree rotation for simultaneous antipodes and the two-dimensional interchange of B and C.
-/
import PolarHeat.PositiveForms
import PolarHeat.Simultaneous

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v x A B : V} {w : Mirror V} {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma span_turn (hs : space ![u,v] = ⊤) : space ![u+v,u-v] = ⊤ := by
  apply top_unique
  rw [← hs]
  let W := space ![u+v,u-v]
  have h₁ : u+v ∈ W := space_mem ![u+v,u-v] 0
  have h₂ : u-v ∈ W := space_mem ![u+v,u-v] 1
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · convert! W.smul_mem (1/2:ℝ) (W.add_mem h₁ h₂) using 1
    change u = _
    module
  convert! W.smul_mem (1/2:ℝ) (W.sub_mem h₁ h₂) using 1
  change v = _
  module

lemma paired_list {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ∀ g : V → ℝ, Function.Even g → mass R g = a*(g A+g B) + b*pair g A B) :
    CubeList R ![(1/2:ℝ) • (A+B),(1/2:ℝ) • (A-B)] := by
  refine list_two (le_refl 0) hb ha ?_
  intro g hg
  rw [he _ hg,zero_mul,zero_add,pair,pair,
    show (2:ℝ) • ((1/2:ℝ) • (A+B)) = A+B by module,
    show (2:ℝ) • ((1/2:ℝ) • (A-B)) = A-B by module,
    show (1/2:ℝ) • (A+B) - (1/2:ℝ) • (A-B) = B by module,
    show (1/2:ℝ) • (A+B) + (1/2:ℝ) • (A-B) = A by module]
  ring

theorem positive_diagonal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hu : ‖u‖^2 = r) (hv : ‖v‖^2 = r) (ho : ⟪u,v⟫ = 0)
    (hs : space ![u,v] = ⊤)
    (he : ∀ g : V → ℝ, Function.Even g →
      mass R g = a*(g (rescale r u)+g (rescale r v)) + b*pair g (rescale r u) (rescale r v)) :
    PositiveForm R (Submodule.span ℤ ({u+v,u-v} : Set V)) := by
  rw [← cube_two]
  refine PositiveForm.box _ (2*r) (square_two (by positivity) ?_ ?_ ?_) (span_turn hs) ?_
  · rw [norm_add_sq_real,hu,hv,ho];ring
  · rw [norm_sub_sq_real,hu,hv,ho];ring
  · rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_comm u v,ho,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv];ring
  have hf : rescale (2*r) ∘ ![u+v,u-v] =
      ![(1/2:ℝ) • (rescale r u+rescale r v),(1/2:ℝ) • (rescale r u-rescale r v)] := by
    funext i
    fin_cases i <;> simp [rescale] <;> module
  rw [hf]
  exact paired_list ha hb he


open Deck

omit [Fintype ι] in
lemma rescale_axis {L Q : Submodule ℤ V} (h : Periods R L Q) (i : ι) :
    rescale (‖axis R i‖ ^ 2) (axis R i) = (R i).a := by
  rw [h.length,rescale,inv_inv,axis,smul_smul,mul_inv_cancel₀ (h.pos_sq i).ne',one_smul]

theorem positive_lock {L Q : Submodule ℤ V} {i j : ι} (h : Lock R L i j)
    (p : Periods R L Q) (hij : ∀ k, k = i ∨ k = j)
    (hs : space ![axis R i,axis R j] = ⊤) : PositiveForm R (diagonal R i j) := by
  classical
  have hr : 0 < ‖axis R i‖ ^ 2 := by rw [p.length];exact inv_pos.mpr (p.pos_sq i)
  refine positive_diagonal (p.pos i).le (le_refl 0) hr rfl (h.size p).symm h.inner hs ?_
  intro g _
  have he : (univ : Finset ι) = {i,j} := by ext k; simp [hij k]
  rw [mass,he,sum_pair h.ne,zero_mul,add_zero,mul_add,h.multiplicity,
    rescale_axis p i,h.size p,rescale_axis p j]
end
end PolarHeat.PDE
