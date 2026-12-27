/-
The reference solution is the Weyl denominator times the scalar
heat factor. Each row of its logarithmic Hessian has nonnegative
off-diagonal entry and negative weighted row sum.
-/
import SmallRanks.Barrier

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {full : Bool} {E V U F R S : Scalar} {x y t a b : ℝ} {A : ℝ → ℝ → ℝ}

structure Gauge (full : Bool) (E : Scalar) : Prop where
  flat : Flat E
  pos : ∀ t x y, inside x y → 0 < E t x y
  zero : ∀ t x y, cell full x y → (3*y = x ∨ x = π) → E t x y = 0
  nonneg : ∀ x y, cell full x y → 0 ≤ E 0 x y
  symm : ∀ t x y, E t x y = E t x (fold full y)
  first : ∃ A : ℝ → ℝ → ℝ,
    (∀ t x y, inside x y → dx E t x y = A x y * E t x y) ∧
    ∀ x y, inside x y → 0 ≤ y → ∃ a b, Slope A x y a b ∧ 0 ≤ b ∧ a + b/3 < 0
  second : full = true → ∃ A : ℝ → ℝ → ℝ,
    (∀ t x y, inside x y → dy E t x y = A x y * E t x y) ∧
    ∀ x y, inside x y → 0 ≤ y → ∃ a b, Slope A x y a b ∧ 0 ≤ a ∧ a + b/3 < 0

def defect (U R S : Scalar) : Scalar := fun t x y => R t x y - U t x y * S t x y

theorem defect_comparison (ht : 0 < t) (hi : inside x y)
    (hm : Maximum (defect U R S) t x y) (ha : Slope A x y a b)
    (hv : Flat V) (he : Flat E) (hr : Flat R) (hs : Flat S)
    (hu : ∀ t x y, V t x y = U t x y * E t x y)
    (hg : ∀ t x y, inside x y → S t x y = A x y * E t x y) :
    0 ≤ a * defect U (dx V) (dx E) t x y + b/3 * defect U (dy V) (dy E) t x y := by
  let c := U t x y
  let w := fun t x y => V t x y - c * E t x y
  have h0 : w t x y = 0 := sub_eq_zero.mpr (hu t x y)
  have hx : dx w t x y = defect U (dx V) (dx E) t x y :=
    ((hv.hasx t x y).fun_sub ((he.hasx t x y).const_mul c)).deriv
  have hy : dy w t x y = defect U (dy V) (dy E) t x y :=
    ((hv.hasy t x y).fun_sub ((he.hasy t x y).const_mul c)).deriv
  rw [← hx,← hy]
  apply compare ht hm ha (hv.subMultiple he c) (hr.subMultiple hs c) h0
  filter_upwards [hi.open_section] with r h
  filter_upwards [h] with s h'
  intro u
  simp only [defect,hg u r s h',hu]
  ring

theorem Gauge.no_x (h : Gauge full E) (hv : Flat V)
    (hu : ∀ t x y, V t x y = U t x y * E t x y)
    (ht : 0 < t) (hi : inside x y) (hy : 0 ≤ y)
    (hp : 0 < defect U (dx V) (dx E) t x y)
    (hm : defect U (dy V) (dy E) t x y ≤ defect U (dx V) (dx E) t x y)
    (hx : Maximum (defect U (dx V) (dx E)) t x y) : False := by
  obtain ⟨_,ha,hb⟩ := h.first
  obtain ⟨a,b,hd,hb',hs⟩ := hb x y hi hy
  have h1 := defect_comparison ht hi hx hd hv h.flat hv.dx h.flat.dx hu ha
  have h2 := mul_neg_of_neg_of_pos hs hp
  linarith [mul_le_mul_of_nonneg_left hm hb']

theorem Gauge.no_y (h : Gauge full E) (hv : Flat V)
    (hu : ∀ t x y, V t x y = U t x y * E t x y)
    (hfull : full = true) (ht : 0 < t) (hi : inside x y) (hy : 0 ≤ y)
    (hq : 0 < defect U (dy V) (dy E) t x y)
    (hm : defect U (dx V) (dx E) t x y ≤ defect U (dy V) (dy E) t x y)
    (hx : Maximum (defect U (dy V) (dy E)) t x y) : False := by
  obtain ⟨_,ha,hb⟩ := h.second hfull
  obtain ⟨a,b,hd,ha',hs⟩ := hb x y hi hy
  have h1 := defect_comparison ht hi hx hd hv h.flat hv.dy h.flat.dy hu ha
  have h2 := mul_neg_of_neg_of_pos hs hq
  linarith [mul_le_mul_of_nonneg_left hm ha']

end
end HeatKernel.FirstFoot.SmallRanks
