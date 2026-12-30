/-
In a scaled orthogonal chart the parity test for the coroot lattice is exact.
-/
import PolarHeat.SignedPairing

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

open Harmonic

namespace Chart
variable (h : Chart r f)
include h

lemma spin_integer : integerOn (even f) (spinor r f) :=
  h.on_even.mpr (.inr (by rw [sub_self];exact fun _ _ => ⟨0,by simp⟩))

lemma unit_out (i) : f i ∉ even f := by
  intro hi
  obtain ⟨a,ha⟩ := h.spin_integer _ hi
  rw [h.spin_value] at ha
  have h₀ : 0 < a := by exact_mod_cast (by linarith : (0:ℝ) < a)
  have h₁ : a < 1 := by exact_mod_cast (by linarith : (a:ℝ) < 1)
  omega

lemma even_iff : x ∈ even f ↔ x ∈ cube f ∧ ∃ a : ℤ, ∑ i, entry r f x i = 2*a := by
  have e : ⟪spinor r f,x⟫ = (1/2)*∑ i, entry r f x i := by
    rw [spinor,real_inner_smul_left,sum_inner];rfl
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := h.spin_integer _ hx
    exact ⟨even_le _ hx,a,by linarith⟩
  rintro ⟨hx,a,ha⟩
  rw [cube_eq f 0] at hx
  apply (parity (double_mem f 0) hx).resolve_right
  intro hy
  obtain ⟨b,hb⟩ := h.spin_integer _ hy
  rw [inner_sub_right,h.spin_value] at hb
  have hd : ((a-b:ℤ):ℝ) = 1/2 := by rw [Int.cast_sub];linarith
  have hl : 0 < a-b := by exact_mod_cast (by linarith : (0:ℝ) < ((a-b:ℤ):ℝ))
  have hu : a-b < 1 := by exact_mod_cast (by linarith : ((a-b:ℤ):ℝ) < 1)
  omega

lemma at_halfSum (i) : entry r f (halfSum f) i = 1/2 := by
  simp [entry,halfSum,real_inner_smul_right,inner_sum,h.dual]

lemma halfSum_out : halfSum f ∉ cube f := by
  intro he
  obtain ⟨z,hz⟩ := h.cube_entry he 0
  rw [h.at_halfSum] at hz
  have hl : 0 < z := by exact_mod_cast (by linarith : (0:ℝ) < z)
  have hu : z < 1 := by exact_mod_cast (by linarith : (z:ℝ) < 1)
  omega

end Chart

end
end PolarHeat.ClassicalType
