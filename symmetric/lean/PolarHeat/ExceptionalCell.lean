/-
Positive Gram entries reduce the full Dirichlet test to the fundamental bisectors.
-/
import PolarHeat.ExceptionalDominantCell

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

variable {T : Table n} {u : Row n}

open Harmonic

namespace Frame
variable (f : Frame r a w) (p : Central r a L Q)
include f p

theorem compare_all (hw : ∀ i j,0 ≤ ⟪w i,w j⟫) (hx : x ∈ L)
    (hd : ∀ i,0 ≤ label r a x i) (hb : ∀ i,2 * ⟪w i,q⟫ ≤ ‖w i‖^2) :
    2 * ⟪x,q⟫ ≤ ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => arg 2;lhs;rw [f.expand x]
  conv_rhs => lhs;rw [f.expand x]
  rw [sum_inner,sum_inner,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_left,mul_left_comm]
  by_cases e : label r a x i = 0
  · simp [e]
  obtain ⟨b,h⟩ := p.integer _ hx i
  have h₁ := lt_of_le_of_ne (hd i) (Ne.symm e)
  have h₂ : 0 < b := by exact_mod_cast h ▸ h₁
  have hi : 1 ≤ label r a x i := by rw [h];exact_mod_cast (show 1 ≤ b by omega)
  apply mul_le_mul_of_nonneg_left _ (hd i)
  refine (hb i).trans ?_
  conv_rhs => rhs;rw [f.expand x]
  rw [inner_sum,← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_right]
  exact (le_mul_of_one_le_left (hw i i) hi).trans
    (single_le_sum (f := fun j => label r a x j * ⟪w i,w j⟫)
      (fun j _ => mul_nonneg (hd j) (hw i j)) (mem_univ i))

theorem cell [FiniteDimensional ℝ V] [DiscreteTopology L]
    (hw : ∀ i j,0 ≤ ⟪w i,w j⟫) (hq : ∀ i,0 ≤ label r a q i)
    (hb : ∀ i,2 * ⟪w i,q⟫ ≤ ‖w i‖^2) : InCell L q := by
  refine ⟨L.zero_mem,fun x hx => ?_⟩
  obtain ⟨y,hy,he,ht,hd⟩ := f.ascent p hq hx
  rw [sub_zero,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,
    real_inner_comm]
  linarith only [he,ht,f.compare_all p hw hy hd hb]

end Frame

end
end PolarHeat.Exceptional
