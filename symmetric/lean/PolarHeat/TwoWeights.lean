/-
The incident walls of an edge span its normal space in fundamental coordinates.
-/
import PolarHeat.EdgeCell

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}


lemma Frame.pair_expand (h : Frame r a w) (he : e.i ≠ e.j)
    (hx : ∀ k, k ≠ e.i → k ≠ e.j → ⟪a k,x⟫ = 0) :
    x = label r a x e.i • w e.i + label r a x e.j • w e.j := by
  calc
    _ = ∑ k,label r a x k • w k := h.expand x
    _ = ∑ k ∈ ({e.i,e.j} : Finset _), label r a x k • w k := by
      symm
      apply sum_subset (subset_univ _)
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      rw [label,rescale,real_inner_smul_left,hx k hk.1 hk.2,mul_zero,zero_smul]
    _ = _ := sum_pair he

lemma Frame.edge_span (h : Frame r a w) (hv : e.Valid)
    (hi : l e.i = e.c) (hj : l e.j = e.b)
    (hx : ∀ k, k ≠ e.i → k ≠ e.j → ⟪a k,x⟫ = 0)
    (hl : ⟪combine a l,x⟫ = 0) (hd : ⟪e.direction w,x⟫ = 0) : x = 0 := by
  have he := h.pair_expand hv.distinct hx
  let u := label r a x e.i
  let v := label r a x e.j
  have hf : (e.c:ℝ)*u+e.b*v = 0 := by
    apply mul_left_cancel₀ h.pos.ne'
    rw [mul_zero]
    conv_lhs at hl => rhs;rw [he]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,h.combination,h.combination,
      hi,hj] at hl
    unfold u v
    linarith only [hl]
  have hc : 0 < (e.c:ℝ) := by exact_mod_cast hv.cpos
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply mul_left_cancel₀ hc.ne'
  rw [mul_zero,← real_inner_smul_left]
  have ht : (e.c:ℝ) • x = v • e.direction w := by
    conv_lhs => rhs; rw [he]
    change (e.c:ℝ) • (u • _ + v • _) = _
    simp only [Position.direction,smul_add,smul_sub,smul_smul]
    rw [eq_neg_of_add_eq_zero_left hf,mul_comm (e.b:ℝ),mul_comm (e.c:ℝ),neg_smul]
    abel
  rw [ht,real_inner_smul_left,hd,mul_zero]
end
end PolarHeat.Exceptional
