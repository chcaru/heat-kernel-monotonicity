/-
The traceless edge lift and minimality against all lifts in the coroot lattice.
-/
import FirstFoot.SlopeRise

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n d : ℕ} {x c y s : ℝ}

/-- Squared norm in units of a full turn. -/
def normSq (u : Fin n → ℝ) := ∑ j, (u j)^2

def minimal (u : Fin n → ℝ) : Prop :=
  (∑ j, u j) = 0 ∧ ∀ k : Fin n → ℤ, (∑ j, k j) = 0 →
    normSq u ≤ normSq (fun j => u j + k j)

theorem one_lift (hl : c-1/2 ≤ x) (hu : x ≤ c+1/2) (k : ℤ) :
    x^2 + 2*c*k ≤ (x+k)^2 := by
  rcases lt_trichotomy k 0 with h|rfl|h
  · have hk : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) (by linarith : (k:ℝ) ≤ 0)]
  · simp
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ (k:ℝ))]

theorem minimal_of_range {u : Fin n → ℝ} (h : ∑ j, u j = 0)
    (hb : ∀ j, c-1/2 ≤ u j ∧ u j ≤ c+1/2) : minimal u := by
  refine ⟨h,fun k hk => ?_⟩
  have hz : (∑ j, (k j:ℝ)) = 0 := by exact_mod_cast hk
  have he := sum_le_sum (s := univ) (fun j _ => one_lift (hb j).1 (hb j).2 (k j))
  rw [sum_add_distrib,← mul_sum,hz,mul_zero,add_zero] at he
  exact he

def center (d : ℕ) (y : ℝ) := (1+y)/(d+2)

def lift (d : ℕ) (y : ℝ) : Fin (d+2) → ℝ :=
  Fin.cons (y-center d y) (Fin.cons (1-center d y) (fun _ => -center d y))

theorem trace_zero (d : ℕ) (y : ℝ) : ∑ j, lift d y j = 0 := by
  simp only [lift,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,center]
  field_simp
  ring

theorem endpoints (d : ℕ) (hy : 0 ≤ y) (hu : y ≤ 1) (i : Fin (d+2)) :
    -center d y ≤ lift d y i ∧ lift d y i ≤ 1-center d y := by
  cases i using Fin.cases
  · simp only [lift,Fin.cons_zero]
    constructor <;> linarith
  next i =>
    cases i using Fin.cases <;> simp only [lift,Fin.cons_zero,Fin.cons_succ] <;>
      constructor <;> linarith

theorem minimal_path (d : ℕ) (hy : 0 ≤ y) (hu : y ≤ 1) (hs : 0 ≤ s) (hv : s ≤ 1) :
    minimal (s • lift d y) := by
  apply minimal_of_range (c := s*(1/2-center d y))
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,trace_zero,mul_zero]
  intro i
  simp only [Pi.smul_apply,smul_eq_mul]
  obtain ⟨hl,hh⟩ := endpoints d hy hu i
  constructor <;> linarith only [hv,mul_le_mul_of_nonneg_left hl hs,mul_le_mul_of_nonneg_left hh hs]

end Radial

end
end HeatKernel.FirstFoot
