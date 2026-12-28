/-
Free caloric functions on the positive time half-plane. The calculus below includes normally convergent families.
-/
import ClassicalGroups.FreeDeriv

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

structure Caloric (F : Scalar) : Prop where
  horiz : ∀ t, 0 < t → ∀ y, ContDiff ℝ 2 (fun x => F t x y)
  vert : ∀ t, 0 < t → ∀ x, ContDiff ℝ 2 (F t x)
  heat : ∀ t, 0 < t → ∀ x y, HasDerivAt (fun r => F r x y) (diffusion F t x y) t

theorem Caloric.dx_at (h : Caloric F) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun r => F t r y) (dx F t x y) x :=
  ((h.horiz t ht y).differentiable (by norm_num) x).hasDerivAt

theorem Caloric.dy_at (h : Caloric F) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (F t x) (dy F t x y) y :=
  ((h.vert t ht x).differentiable (by norm_num) y).hasDerivAt

theorem Caloric.flat (hf : Flat F) : Caloric F :=
  ⟨fun t _ => hf.x t,fun t _ => hf.y t,fun t _ => hf.heat t⟩

theorem Caloric.transfer (h : Caloric F) (he : ∀ t, 0 < t → F t = G t) : Caloric G := by
  refine ⟨fun t ht y => by rw [← he t ht]; exact h.horiz t ht y,
    fun t ht x => by rw [← he t ht]; exact h.vert t ht x,fun t ht x y => ?_⟩
  have hd : diffusion G t x y = diffusion F t x y := by
    unfold diffusion dx dy
    rw [he t ht]
  rw [hd]
  exact (h.heat t ht x y).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun r hr => by simp only [he r hr])

theorem regular_of_two {f g l : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s, HasDerivAt g (l s) s) (hl : Differentiable ℝ l) :
    ContDiff ℝ 2 f := by
  rw [show (2:ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_deriv,
    show deriv f = g from funext fun s => (hf s).deriv,contDiff_one_iff_deriv,
    show deriv g = l from funext fun s => (hg s).deriv]
  exact ⟨fun s => (hf s).differentiableAt,by simp,fun s => (hg s).differentiableAt,
    hl.continuous⟩

variable {ι : Type} {u v : ι → ℝ} {c : ι → ℂ}

theorem Fast.caloric (h : Fast c u v) : Caloric (modes c u v) := by
  refine ⟨?_,?_,fun _ ht => h.heat ht⟩
  · intro t ht y
    exact regular_of_two (fun s => h.horiz ht s y)
      (fun s => h.x.horiz ht s y) (fun s => (h.x.x.horiz ht s y).differentiableAt)
  · intro t ht x
    exact regular_of_two (h.vert ht x)
      (h.y.vert ht x) (fun s => (h.y.y.vert ht x s).differentiableAt)

structure Free (F : Scalar) : Prop where
  value : Caloric F
  first : Caloric (dx F)
  second : Caloric (dy F)

theorem Free.flat (h : Flat F) : Free F :=
  ⟨.flat h,.flat h.dx,.flat h.dy⟩

theorem Fast.free (h : Fast c u v) : Free (modes c u v) :=
  ⟨h.caloric,h.x.caloric.transfer (fun _ ht => (h.hdx ht).symm),
    h.y.caloric.transfer (fun _ ht => (h.hdy ht).symm)⟩

theorem Free.transfer (h : Free F) (he : ∀ t, 0 < t → F t = G t) : Free G := by
  refine ⟨h.value.transfer he,h.first.transfer (fun t ht => ?_),h.second.transfer (fun t ht => ?_)⟩
  · unfold dx
    rw [he t ht]
  · unfold dy
    rw [he t ht]
end
end HeatKernel.FirstFoot.Triangle
