/-
Extend time to the right half-plane. The oscillatory part of the
complex time has norm one. On any bounded strip separated from zero,
half of the remaining damping absorbs the companion growth.
-/
import MatrixHeat.Growth
import FirstFoot.WeylWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Gaussian Lattice RayCount Laurent Contour Sampling
open scoped ContDiff

variable {n : ℕ} {u : Vec n} {t : ℝ}

abbrev Space (n : ℕ) := ℂ × Mat n

def damp (z : ℂ) (m : Fin n → ℤ) :=
  dimension m * Complex.exp (-z * casimir m)

def term (hn : 0 < n) (m : Fin n → ℤ) (p : Space n) :=
  damp p.1 m * chi hn m p.2

def part (hn : 0 < n) (h : ℤ) (p : Space n) :=
  ∑' m : Fiber n h, term hn m.val p

def kernel (hn : 0 < n) (p : Space n) :=
  (∑ h : Fin n, part hn h.val p) / (n.factorial:ℂ)

theorem damp_real (t : ℝ) (m : Fin n → ℤ) :
    damp (t:ℂ) m = weight t m := by
  simp only [damp,Weyl.weight,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

theorem norm_damp (z : ℂ) (m : Fin n → ℤ) :
    ‖damp z m‖ = ‖dimension m‖ * exp (-z.re * casimir m) := by
  rw [damp,norm_mul,Complex.norm_exp,Complex.mul_re]
  simp

theorem term_smooth (hn : 0 < n) (m : Fin n → ℤ) : ContDiff ℂ ∞ (term hn m) :=
  (contDiff_const.mul ((contDiff_fst.neg.mul contDiff_const).cexp)).mul
    ((chi_smooth hn m).comp contDiff_snd)

def factor (n : ℕ) (h : ℤ) (a b B : ℝ) :=
  (n.factorial:ℝ) * exp (costLoss n h a b B)

theorem term_bound (hn : 0 < n) (m : Fin n → ℤ) (p : Space n)
    {a b B : ℝ} (ha : 0 < a) (he : a ≤ p.1.re) (hl : p.1.re ≤ b)
    (hb : gauge p.2*n ≤ B) :
    ‖term hn m p‖ ≤ factor n (∑ i, m i) a b B * ‖weight (a/2) m‖ := by
  have hB : 0 ≤ B := (mul_nonneg (zero_le_one.trans (one_le_gauge _)) (Nat.cast_nonneg _)).trans hb
  have hg := weighted_growth hn m ha he hl hB
  rw [term,norm_mul,norm_damp]
  refine (mul_le_mul_of_nonneg_left (chi_bound hn m p.2 hb) (by positivity)).trans ?_
  rw [← damp_real,norm_damp,Complex.ofReal_re,factor]
  convert mul_le_mul_of_nonneg_left hg
    (show 0 ≤ ‖dimension m‖ * (n.factorial:ℝ) by positivity) using 1 <;> ring

end
end HeatKernel.FirstFoot.MatrixHeat
