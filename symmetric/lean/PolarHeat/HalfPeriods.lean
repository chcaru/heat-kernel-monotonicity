/-
Shortest nonintegral periods have every coordinate equal in absolute value to one half.
-/
import PolarHeat.Parity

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


structure Spin (r : ℝ) (f : Fin (n+1) → V) (z : V) : Prop where
  at_half : ∀ i, entry r f z i = 1/2 ∨ entry r f z i = -(1/2)

namespace Chart

variable (h : Chart r f)
include h

lemma half_entry (hz : z ∈ half f) (hn : z ∉ cube f) (i) :
    ∃ k : ℤ, entry r f z i = k + (1/2:ℝ) := by
  obtain ⟨k,hk⟩ := h.cube_entry (half_cases hz hn) i
  refine ⟨k,?_⟩
  rw [entry,inner_sub_right,real_inner_smul_right,inner_sum] at hk
  simpa [h.dual,entry] using eq_add_of_sub_eq hk

lemma spin (lo : even f ≤ L) (hi : L ≤ half f)
    (hz : Outside L (L ⊓ cube f) z) : Spin r f z := by
  constructor
  intro i
  have hm : (2:ℤ) • f i ∈ L ⊓ cube f :=
    ⟨lo (double_mem f i),even_le f (double_mem f i)⟩
  have hb := hz.bound hm
  have ha := hz.bound ((L ⊓ cube f : Submodule ℤ V).neg_mem hm)
  rw [inner_neg_right,norm_neg] at ha
  rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,norm_smul,
    Int.cast_ofNat,Real.norm_of_nonneg two_pos.le,mul_pow,h.size,
    real_inner_comm (f i) z,h.value] at ha hb
  have hu : entry r f z i ≤ 1 := by
    apply le_of_mul_le_mul_left _ h.positive;linarith only [hb]
  have hl : -1 ≤ entry r f z i := by
    apply le_of_mul_le_mul_left _ h.positive;linarith only [ha]
  obtain ⟨k,hk⟩ := h.half_entry (hi hz.mem) (fun e => hz.away ⟨hz.mem,e⟩) i
  have h1 : (k:ℝ) < 1 := by linarith
  have h2 : -2 < (k:ℝ) := by linarith
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -2 < k := by exact_mod_cast h2
  rcases (show k = 0 ∨ k = -1 by omega) with rfl|rfl <;> norm_num at hk <;> simp [hk]

lemma spin_length (hz : Spin r f z) : ‖z‖^2 = r * ((n:ℝ)+1) / 4 := by
  have ht (i) : entry r f z i ^ 2 = 1/4 := by
    rcases hz.at_half i with he|he <;> rw [he] <;> norm_num
  rw [h.squares]
  simp [ht]
  ring

lemma signed (hz : Spin r f z) (i) :
    ∃ u : V, (u = f i ∨ u = -f i) ∧ ⟪u,z⟫ = r/2 ∧ ‖u‖^2 = r := by
  rcases hz.at_half i with he|he
  · exact ⟨f i,.inl rfl,by rw [h.value,he];ring,h.size i⟩
  exact ⟨-f i,.inr rfl,by rw [inner_neg_left,h.value,he];ring,by rw [norm_neg,h.size]⟩

end Chart
end
end PolarHeat.ClassicalType
