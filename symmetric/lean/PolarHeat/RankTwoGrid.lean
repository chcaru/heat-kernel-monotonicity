/-
The two additional period bases in rank two.
-/
import PolarHeat.AllD4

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


variable {a : Fin 2 → V}

omit [InnerProductSpace ℝ V] in
lemma even_two (a : Fin 2 → V) : even a =
    Submodule.span ℤ ({a 0+a 1,a 0-a 1} : Set V) := by
  let W := Submodule.span ℤ ({a 0+a 1,a 0-a 1} : Set V)
  have hp : a 0+a 1 ∈ W := Submodule.subset_span (by simp)
  have hm : a 0-a 1 ∈ W := Submodule.subset_span (by simp)
  have ht : a 0+a 0 ∈ W := by convert! W.add_mem hp hm using 1;abel
  refine le_antisymm (even_below ht ?_) (Submodule.span_le.mpr ?_)
  · intro i
    fin_cases i
    · simp
    exact hm
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact sum_mem _ _ _
  · exact diff_mem _ _ _

lemma half_two (a : Fin 2 → V) : half a =
    Submodule.span ℤ ({(1/2:ℝ) • a 0 + (1/2:ℝ) • a 1,
      (1/2:ℝ) • a 0 - (1/2:ℝ) • a 1} : Set V) := by
  let W := Submodule.span ℤ ({(1/2:ℝ) • a 0 + (1/2:ℝ) • a 1,
    (1/2:ℝ) • a 0 - (1/2:ℝ) • a 1} : Set V)
  have hp : (1/2:ℝ) • a 0 + (1/2:ℝ) • a 1 ∈ W := Submodule.subset_span (by simp)
  have hm : (1/2:ℝ) • a 0 - (1/2:ℝ) • a 1 ∈ W := Submodule.subset_span (by simp)
  have ht : halfSum a = (1/2:ℝ) • a 0 + (1/2:ℝ) • a 1 := by rw [halfSum,Fin.sum_univ_two,smul_add]
  refine le_antisymm (sup_le (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · convert! W.add_mem hp hm using 1
      change a 0 = _
      module
    · convert! W.sub_mem hp hm using 1
      change a 1 = _
      module
  · change halfSum a ∈ W
    rwa [ht]
  have h₀ : halfSum a ∈ half a := Submodule.mem_sup_right (Submodule.subset_span rfl)
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rw [ht] at h₀
  rcases hx with rfl|rfl
  · exact h₀
  convert! (half a).sub_mem h₀ (cube_le a (unit_mem a 1)) using 1
  module
end
end PolarHeat.ClassicalType
