/-
An exact finite enumeration of the thirteen real zero directions, with multiplicities removed.
-/
import ClassicalGroups.SaddleThree

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open MatrixHeat
abbrev Perm3 := Equiv.Perm (Fin 3)

def corners : Finset (Fin 3 → ℤ) := univ.biUnion fun p : Perm3 =>
  {0,![3,0,-3] ∘ p,![4,-2,-2] ∘ p,![2,2,-4] ∘ p}

def sixth (m : Fin 3 → ℤ) : Vec 3 := fun i => (m i:ℝ)/6

def zeros : Finset (Vec 3) := corners.image sixth

theorem count : zeros.card = 13 := by
  have hinj : Function.Injective sixth := by
    intro u v he
    funext i
    have h := congrFun he i
    simp [sixth] at h
    exact h
  rw [zeros,card_image_of_injective _ hinj]
  decide +kernel

theorem list (u : Vec 3) :
    u ∈ zeros ↔ ∃ p : Perm3, u ∘ p = triple 0 0 ∨ u ∘ p = triple π 0 ∨
      u ∘ p = triple π (π/3) ∨ u ∘ p = triple π (-(π/3)) := by
  have he0 : triple 0 0 = sixth 0 := by funext i; fin_cases i <;> simp [triple,sixth]
  have he1 : triple π 0 = sixth ![3,0,-3] := by
    funext i; fin_cases i <;> norm_num [triple,sixth] <;> field_simp
  have he2 : triple π (π/3) = sixth ![4,-2,-2] := by
    funext i; fin_cases i <;> norm_num [triple,sixth] <;> field_simp <;> ring
  have he3 : triple π (-(π/3)) = sixth ![2,2,-4] := by
    funext i; fin_cases i <;> norm_num [triple,sixth] <;> field_simp <;> ring
  rw [he0,he1,he2,he3,zeros,mem_image]
  simp only [corners,mem_biUnion,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨m,⟨p,h⟩,rfl⟩
    refine ⟨p.symm,?_⟩
    have he (v : Fin 3 → ℤ) : sixth (v ∘ p) ∘ p.symm = sixth v := by
      funext i; simp [sixth]
    rcases h with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl (he _))
    · exact .inr (.inr (.inl (he _)))
    · exact .inr (.inr (.inr (he _)))
  rintro ⟨p,h⟩
  have he (v : Fin 3 → ℤ) (hv : u ∘ p = sixth v) : sixth (v ∘ p.symm) = u := by
    funext i
    change sixth v (p.symm i) = _
    rw [← hv]
    simp
  rcases h with h|h|h|h
  · exact ⟨0,⟨p,.inl rfl⟩,he _ h⟩
  · exact ⟨_,⟨p.symm,.inr (.inl rfl)⟩,he _ h⟩
  · exact ⟨_,⟨p.symm,.inr (.inr (.inl rfl))⟩,he _ h⟩
  · exact ⟨_,⟨p.symm,.inr (.inr (.inr rfl))⟩,he _ h⟩
end
end HeatKernel.FirstFoot.Triangle
