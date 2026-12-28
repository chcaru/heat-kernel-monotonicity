/-
Multiplication, integer powers, polynomials, and exponential rows.
-/
import ClassicalGroups.IntervalDefinitions

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

theorem corner {A B C D : ℝ} (hx : A ≤ x ∧ x ≤ B) (hy : C ≤ y ∧ y ≤ D)
    (hac : z ≤ A*C) (had : z ≤ A*D) (hbc : z ≤ B*C) (hbd : z ≤ B*D) : z ≤ x*y := by
  have h (k : ℝ) (hc : z ≤ k*C) (hd : z ≤ k*D) : z ≤ k*y :=
    linear_floor (F:=fun t => k*t) ⟨0,k,by simp⟩ hy.1 hy.2 hc hd
  exact linear_floor (F:=fun t => t*y) ⟨0,y,by simp [mul_comm]⟩ hx.1 hx.2 (h _ hac had)
    (h _ hbc hbd)

theorem top_corner {A B C D : ℝ} (hx : A ≤ x ∧ x ≤ B) (hy : C ≤ y ∧ y ≤ D)
    (hac : A*C ≤ z) (had : A*D ≤ z) (hbc : B*C ≤ z) (hbd : B*D ≤ z) : x*y ≤ z := by
  have h := corner (x:=-x) (A:=-B) (B:=-A) ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩ hy
    (z:=-z) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

theorem Covers.mul (ha : Covers a x) (hb : Covers b y) : Covers (a*b) (x*y) := by
  change Covers (Box.product a b) _
  have hd : (0:ℤ) < radix := by unfold radix;positivity
  simp only [Box.product,Covers]
  constructor
  · refine (floor_le hd).trans ?_
    rw [div_le_iff₀ radix_pos]
    simp only [Int.cast_min,Int.cast_mul]
    rw [show x*y*radix*radix = (x*radix)*(y*radix) by ring]
    exact corner ha hb (by exact inf_le_of_left_le inf_le_left)
      (by exact inf_le_of_left_le inf_le_right) (by exact inf_le_of_right_le inf_le_left)
      (by exact inf_le_of_right_le inf_le_right)
  rw [Int.cast_neg,le_neg]
  refine (floor_le hd).trans ?_
  rw [div_le_iff₀ radix_pos,Int.cast_neg,neg_mul,neg_le_neg_iff]
  simp only [Int.cast_max,Int.cast_mul]
  rw [show x*y*radix*radix = (x*radix)*(y*radix) by ring]
  exact top_corner ha hb (by exact le_sup_of_le_left le_sup_left)
    (by exact le_sup_of_le_left le_sup_right) (by exact le_sup_of_le_right le_sup_left)
    (by exact le_sup_of_le_right le_sup_right)

theorem Covers.pow (ha : Covers a x) (k : ℕ) : Covers (power a k) (x^k) := by
  induction k with
  | zero => rw [power,pow_zero];exact one
  | succ k ih => rw [power,pow_succ];exact ih.mul ha

theorem Covers.poly (ha : Covers a x) (p : Coeffs) : Covers (Bounds.poly a p) (atReal x p) := by
  induction p with
  | nil => exact zero
  | cons v p ih => exact (pt_ok v).add (ha.mul ih)

theorem Covers.eval (ha : Covers a x) (hb : Covers b (exp (-2*x))) (ps : Rows) :
    Covers (Bounds.eval a b ps) (stack x ps) := by
  induction ps with
  | nil => exact zero
  | cons p ps ih => exact (ha.poly p).add (hb.mul ih)
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
