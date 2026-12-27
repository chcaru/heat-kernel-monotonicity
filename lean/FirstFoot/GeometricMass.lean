/-
Conservation and strict positivity of the torus mass. Use the
constant character, without assuming a formula for group volume.
-/
import FirstFoot.GeometricFlow

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def sample (b : Fin n) (H : SU n → ℝ) (x : Vec n) :=
  H (groupPoint b x) * ‖den b x‖^2 / (n.factorial:ℝ)

def total (b : Fin n) (H : SU n → ℝ) := ∫ x, sample b H x ∂cube n

theorem total_eq (b : Fin n) (H : SU n → ℝ) :
    momentOf b (staircase n) H = (total b H : ℂ) := by
  rw [total,← integral_complex_ofReal,momentOf]
  simp only [sample,den,character_trivial (chart_sum _ _),map_one,mul_one,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_natCast,integral_div]

theorem sample_cont (b : Fin n) {H : SU n → ℝ} (hc : Continuous H) :
    Continuous (sample b H) :=
  ((hc.comp (groupPoint_cont b)).mul ((den_smooth b).continuous.norm.pow 2)).div_const _

theorem sample_nonneg (b : Fin n) {H : SU n → ℝ} (hp : ∀ g, 0 < H g) (x : Vec n) :
    0 ≤ sample b H x :=
  div_nonneg (mul_nonneg (hp _).le (sq_nonneg _)) (Nat.cast_nonneg _)

theorem den_exists (b : Fin n) : ∃ x ∈ box n, den b x ≠ 0 := by
  by_contra! h
  have hz : (∫ x, density 1 (groupPoint b x) * ‖Weyl.delta (chart b x)‖^2 ∂cube n) = 0 := by
    rw [← integral_zero (μ := cube n) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [cube_ae n] with x hx
    change density 1 (groupPoint b x) * ‖den b x‖^2 = 0
    simp [h x hx]
  have hm := Weyl.mass b zero_lt_one
  rw [hz,zero_div] at hm
  exact zero_ne_one hm

theorem total_pos (b : Fin n) {H : SU n → ℝ} (hc : Continuous H) (hp : ∀ g, 0 < H g) :
    0 < total b H := by
  obtain ⟨x,hx,h⟩ := den_exists b
  apply cube_pos (sample_cont b hc) (sample_nonneg b hp) hx
  exact div_pos (mul_pos (hp _) (pow_pos (norm_pos_iff.mpr h) 2))
    (by exact_mod_cast Nat.factorial_pos n)

variable {b : Fin n} {K : ℝ → SU n → ℝ} {F : ℝ → Mat n → ℂ}

theorem Flow.conservation (h : Flow b K F) (ht : 0 < t) :
    total b (K t) = total b (K 1) := by
  let M := fun s => momentOf b (staircase n) (K s)
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt M 0 s := by
    have hd := Torus.moments h.equation hs (staircase n)
    rw [casimir_trivial (by have := b.isLt; omega)] at hd
    simpa using hd
  have hc : DifferentiableOn ℝ M (Set.Ioi 0) :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hz : Set.EqOn (deriv M) 0 (Set.Ioi 0) := fun s hs => (hd s hs).deriv
  have he : M t = M 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hc hz ht (show (0:ℝ) < 1 from zero_lt_one)
  apply Complex.ofReal_injective
  rw [← total_eq,← total_eq]
  exact he

end
end HeatKernel.FirstFoot.Geometric
