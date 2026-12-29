/-
The two half-spin extensions in rank four are rotated orthogonal grids.
-/
import PolarHeat.FourRows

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


lemma spin_basis (ht : T (b 0) = halfSum b)
    (hi : ∀ i,i ≠ 0 → T (b i) = b 0 + b i - halfSum b) :
    even b ⊔ Submodule.span ℤ {halfSum b} = cube (T ∘ b) := by
  let W := cube (T ∘ b)
  have hm (i) : T (b i) ∈ W := unit_mem (T ∘ b) i
  have h0 : halfSum b ∈ W := ht ▸ hm 0
  have he (i) (h : i ≠ 0) : b 0 + b i ∈ W := by simpa [hi i h] using W.add_mem (hm i) h0
  have hh : b 0 + b 0 ∈ W := by
    convert! W.sub_mem (W.add_mem (W.add_mem (he 1 (by decide)) (he 2 (by decide)))
      (he 3 (by decide))) (W.add_mem h0 h0) using 1
    rw [halfSum,Fin.sum_univ_four];module
  refine le_antisymm (sup_le (even_below hh ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h0))) (Submodule.span_le.mpr ?_)
  · intro i
    by_cases hi' : i = 0
    · simp [hi']
    convert! W.sub_mem hh (he i hi') using 1
    abel
  rintro _ ⟨i,rfl⟩
  rw [Function.comp_apply]
  have h1 : halfSum b ∈ Submodule.span ℤ {halfSum b} := Submodule.subset_span rfl
  by_cases he' : i = 0
  · rw [he',ht];exact Submodule.mem_sup_right h1
  rw [hi _ he']
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (sum_mem _ _ _)) (Submodule.mem_sup_right h1)

lemma OrbitD.spin_positive (h : OrbitD r m b R) (hf : Chart r b) (hm : 0 ≤ m) :
    PositiveForm R (even b ⊔ Submodule.span ℤ {halfSum b}) := by
  obtain ⟨T,ha,ht,hi⟩ := hf.hadamard
  rw [spin_basis ht hi]
  exact (h.turn ha).box (hf.transform T) hm

lemma Chart.flip_first (h : Chart r b) :
    ∃ T : V ≃ₗᵢ[ℝ] V, Action T (b 0) (b 1) (b 2) (b 3) ∧
      T (b 0) = -b 0 ∧ ∀ i, i ≠ 0 → T (b i) = b i := by
  let a : Mirror V := ⟨b 0,0⟩
  have he : a.linear (b 0) = -b 0 := mirror_neg one_ne_zero (by simp [a])
  have hi (i) (e : i ≠ 0) : a.linear (b i) = b i := by
    rw [Mirror.linear_eq]
    simp [a,h.hf.ortho 0 i (Ne.symm e)]
  exact ⟨a.linear,Action.first he (hi _ (by decide)) (hi _ (by decide))
    (hi _ (by decide)),he,hi⟩
end
end PolarHeat.ClassicalType
