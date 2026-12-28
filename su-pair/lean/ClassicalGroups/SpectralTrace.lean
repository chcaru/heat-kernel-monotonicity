/-
Recover a character identity through collisions by extracting the first alternating coefficient.
-/
import ClassicalGroups.ColdScale

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Spectral
noncomputable section

open Wronskians Weyl Turns Transitions
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n k : ℕ} {m : Fin n → ℤ} {u v : Vec n} {t s : ℝ}

theorem extend (hn : 0 < n) {a b : Fin n → ℤ} {F : Vec n → ℂ}
    (hf : Continuous F)
    (h : ∀ u : Vec n, ∑ i, u i = 0 → alternant a u = F u*alternant b u)
    (hu : ∑ i, u i = 0) : character u a = F u*character u b := by
  have he : shifted u a =ᶠ[𝓝[≠] 0] fun e => F (Weyl.slide u e)*shifted u b e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    have h0 : e ≠ 0 := he
    have eq := h _ (Weyl.slide_sum hn hu e)
    rw [Weyl.slide_det,Weyl.slide_det,mul_left_comm (F _)] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h0)) eq
  have hd := tendsto_nhds_unique_of_eventuallyEq (shifted_limit u a)
    (((hf.tendsto _).comp (slide_limit u)).mul (shifted_limit u b)) he
  rw [character_ratio hu,character_ratio hu,hd,mul_div_assoc]

theorem shift_phase (hu : ∑ i, u i = 0) (c : ℤ) :
    (∏ i, Weyl.oscillation c (u i)) = 1 := by
  simp only [Weyl.oscillation,← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum,hu]
  simp

theorem same (hn : 0 < n) (hu : ∑ i, u i = 0) (m : Fin n → ℤ) (c : ℤ) :
    character u (fun i => m i+c) = character u m := by
  rw [← one_mul (character u m)]
  refine extend (F := fun _ => 1) hn continuous_const ?_ hu
  intro x hx
  rw [one_mul,alternant,alternant,← one_mul (Matrix.det (Matrix.of fun i j => Weyl.oscillation (m i) (x j))),
    ← shift_phase hx c,← Matrix.det_mul_row]
  congr 1
  ext i j : 1
  simp [add_comm,osc_add]
end
end HeatKernel.FirstFoot.Spectral
