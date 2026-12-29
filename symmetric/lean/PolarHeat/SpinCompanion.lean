/-
Recover the conjugate half-spin basis and the full dual lattice, including all roots.
-/
import PolarHeat.SpinBasis

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V} {u v w A B C D : V}


omit [InnerProductSpace ℝ V] in
lemma even_sign_aux {a : Fin (n+1) → V} (he : ∀ i, a i = f i ∨ a i = -f i) :
    even a ≤ even f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,rfl⟩
  rcases he i with hi|hi <;> rcases he j with hj|hj <;> rw [hi,hj]
  · exact sum_mem f i j
  · rw [← sub_eq_add_neg];exact diff_mem f i j
  · rw [add_comm,← sub_eq_add_neg];exact diff_mem f j i
  rw [← neg_add];exact (even f).neg_mem (sum_mem _ _ _)

lemma OrbitD.other_positive (h : OrbitD r m b R) (hf : Chart r b) (hm : 0 ≤ m) :
    PositiveForm R (even b ⊔ Submodule.span ℤ {halfSum b - b 0}) := by
  obtain ⟨T,ha,ht,hi⟩ := hf.flip_first
  have he : even (T ∘ b) = even b := by
    apply le_antisymm <;> apply even_sign_aux <;> intro i <;>
      by_cases e : i = 0 <;> simp [e,hi,ht]
  have hd : halfSum (T ∘ b) = halfSum b - b 0 := by
    rw [halfSum,halfSum,Fin.sum_univ_four,Fin.sum_univ_four]
    simp only [Function.comp_apply,ht,
      hi 1 (by decide),hi 2 (by decide),hi 3 (by decide)]
    module
  rw [← he,← hd]
  exact (h.turn ha).spin_positive (hf.transform T) hm

lemma dual_grid (b : Fin 4 → V) : half b = lattice (b 0) (b 1) (b 2) (b 3) := by
  let W := lattice (b 0) (b 1) (b 2) (b 3)
  have ht : halfSum b = Four.midpoint (b 0) (b 1) (b 2) (b 3) := by rw [halfSum,Fin.sum_univ_four,Four.midpoint]
  have hm : halfSum b ∈ W := by rw [ht];exact Submodule.subset_span (by simp)
  have h1 : b 1 ∈ W := Submodule.subset_span (by simp)
  have h2 : b 2 ∈ W := Submodule.subset_span (by simp)
  have h3 : b 3 ∈ W := Submodule.subset_span (by simp)
  have h0 : b 0 ∈ W := by
    convert! W.sub_mem (W.add_mem hm hm) (W.add_mem (W.add_mem h1 h2) h3) using 1
    rw [ht,Four.midpoint];module
  refine le_antisymm (sup_le (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm))) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  rw [← ht]
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  · exact cube_le b (unit_mem b 1)
  · exact cube_le b (unit_mem b 2)
  · exact cube_le b (unit_mem b 3)

lemma OrbitD.dual_positive (h : OrbitD r m b R) (hf : Chart r b) (hm : 0 ≤ m) :
    PositiveForm R (half b) := by
  rw [dual_grid]
  refine PositiveForm.four _ _ _ _ r hf.quad hf.axes_span ⟨m,0,hm,le_rfl,?_⟩
  intro g hg
  rw [h g hg,zero_mul,add_zero]
end
end PolarHeat.ClassicalType
