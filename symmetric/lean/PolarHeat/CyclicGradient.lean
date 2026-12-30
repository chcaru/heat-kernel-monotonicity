/-
Parallelism of the gradient, including at the perpendicular point on the cyclic edge.
-/
import PolarHeat.CyclicEdgeSymmetry
import PolarHeat.CyclicStratum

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

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

lemma Frame.parallel (h : Frame r e)
    (F : StrongDual ℝ V) (he : ∀ l, l ≠ j → F (e l) = F (e i)) :
    ∃ a : ℝ, ∀ x, F x = a * ⟪direction e j,x⟫ := by
  refine ⟨(F (e i) - F (e j))/((n:ℝ)*r),fun x => ?_⟩
  have hh (l) : F (e l) = F (e i) + (if l = j then F (e j)-F (e i) else 0) := by
    split
    · subst l;ring
    · simpa using he l (by assumption)
  have hf : F x = (∑ l, atIndex r e x l * F (e l)) := by
    conv_lhs => rw [← h.reconstruct x,map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul]
  rw [hf]
  conv_lhs => arg 2; ext l;rw [hh l,mul_add]
  rw [sum_add_distrib,← sum_mul,h.coord_sum,zero_mul,zero_add,direction,real_inner_smul_left,h.value]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  have := h.pos
  have := h.size
  field_simp
  ring

lemma Frame.gradient (h : Frame r e) (lo : coroots e ≤ L)
    {f : V → ℝ} (hp : Periodic L f)
    (hs : ∀ a b : Fin n, ∀ v, f (Harmonic.reflect (root r e a b) v) = f v)
    (hij : i ≠ j) (u : ℝ) (hf : DifferentiableAt ℝ f (track e i j u)) :
    ∃ a : ℝ, ∀ x, fderiv ℝ f (track e i j u) x = a * ⟪direction e j,x⟫ :=
  h.parallel (i := i) _ fun _ hl => h.tied_deriv lo hp hs _ _ u hf hl hij

end
end PolarHeat.TypeA
