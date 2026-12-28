/-
Dominant central phases, invariance under integral translations and the singular weights.
-/
import ClassicalGroups.Band

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem root_power (j k : ℤ) (n : ℕ) :
    root n j ^ k = Turns.phase ((k:ℝ)*(j:ℝ)/n) := by
  rw [root,Turns.phase,← Complex.exp_int_mul,Turns.phase]
  push_cast
  congr 1
  ring

theorem cos_eq (m : Fin n → ℤ) :
    cosine 1 m = cos (((∑ i, m i) - (Weyl.degree n:ℤ):ℤ) * (2*π) / n) := by
  rw [cosine,root_power,Turns.phase,Complex.exp_re]
  simp
  congr 1
  ring

theorem cos_abs (j : ℤ) (m : Fin n → ℤ) : |cosine j m| ≤ 1 := by
  rw [cosine,root_power,Turns.phase,Complex.exp_re]
  simpa using abs_cos_le_one (((((∑ i, m i) - (Weyl.degree n:ℤ):ℤ):ℝ)*j/n)*(2*π))

theorem cos_shift (hn : 0 < n) (m : Fin n → ℤ) (c : ℤ) :
    cosine 1 (fun i => m i + c) = cosine 1 m := by
  rw [cosine,cosine,root_power,root_power]
  congr 1
  apply same_phase.mpr
  refine ⟨c,?_⟩
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem first_cos_pos (hn : 5 ≤ n) : 0 < cos (2*π/n) := by
  have h : (4:ℝ) < n := by exact_mod_cast (show 4 < n by omega)
  have hp := Real.pi_pos
  exact cos_pos_of_mem_Ioo ⟨by linarith [show 0 < 2*π/n by positivity],
    by rw [div_lt_iff₀ (by positivity)]; nlinarith⟩

theorem band_phase (hn : 0 < n) {k : ℕ} (hk : k = 1 ∨ k+1 = n) :
    cosine 1 (band n k) = cos (2*π/n) := by
  rw [cos_eq,band_total (show k ≤ n by omega)]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [sub_right_comm,sub_self,zero_sub,Int.cast_neg,Int.cast_natCast,neg_mul,neg_div,Real.cos_neg]
  rcases hk with rfl|he
  · simp
  have h : (k:ℝ)+1 = n := by exact_mod_cast he
  rw [show (k:ℝ) * (2*π) / n = -(2*π/n-2*π) by rw [← h]; rw [← h] at hn'; field_simp; ring,
    Real.cos_neg,Real.cos_sub_two_pi]


theorem nonsingular (m : Fin n → ℤ) : size m ≠ 0 ↔ Function.Injective m := by
  have hs : size m ≠ 0 ↔ dimension m ≠ 0 := by rw [← dimension_real]; simp
  rw [hs,dimension,vandermonde_product,div_ne_zero_iff]
  have hf : (Weyl.factorials n : ℂ) ≠ 0 := by exact_mod_cast (Weyl.factorials_pos n).ne'
  simp only [hf,not_false_eq_true,and_true,prod_ne_zero_iff,mem_univ,true_implies,mem_Ioi,sub_ne_zero,Ne,
    Int.cast_inj]
  constructor
  · intro h i j e
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (h i j hij e).elim
    · exact hij
    · exact (h j i hij e.symm).elim
  · exact fun h i j hij e => hij.ne (h e)
end
end HeatKernel.FirstFoot.Transitions
