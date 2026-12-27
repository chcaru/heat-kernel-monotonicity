/-
A heat evolution divided by the reference solution keeps both
angular derivatives nonpositive. The comparison is applied to the
products with the denominator, which extend across the walls.
-/
import SmallRanks.Gauge

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {full : Bool} {U V E : Scalar} {t x y : ℝ}

structure Evolution (full : Bool) (E U : Scalar) : Prop where
  cont : Continuous (Value U)
  first : ∀ t x y, DifferentiableAt ℝ (fun r => U t r y) x
  second : ∀ t x y, DifferentiableAt ℝ (U t x) y
  symm : ∀ t x y, U t x y = U t x (fold full y)
  product : Flat (fun t x y => U t x y * E t x y)
  initial : ∀ x y, cell full x y → dx U 0 x y ≤ 0 ∧ dy U 0 x y ≤ 0

theorem zero_even {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0)
    (he : ∀ y, f (-y) = f y) : deriv f 0 = 0 := by
  have hh : HasDerivAt (fun r : ℝ => f (-r)) (deriv f 0 * -1) 0 :=
    HasDerivAt.comp 0 (show HasDerivAt f (deriv f 0) (-(0:ℝ)) by
      simpa using hd.hasDerivAt) (hasDerivAt_id' (0:ℝ)).neg
  simp only [he] at hh
  linarith [hh.unique hd.hasDerivAt]

theorem Evolution.base (hu : Evolution full E U) (t x : ℝ) : dy U t x 0 = 0 := by
  apply zero_even (hu.second t x 0)
  intro y
  rw [hu.symm t x (-y),hu.symm t x y]
  simp [fold]

theorem defect_cont (hv : Flat V) (he : Flat E) (hc : Continuous (Value U)) :
    Continuous (Value (defect U V E)) := hv.smooth.continuous.sub (hc.mul he.smooth.continuous)

theorem Evolution.angular (hu : Evolution full E U) (he : Gauge full E)
    (ht : 0 < t) (hc : cell full x y) (hi : inside x y) :
    dx U t x y ≤ 0 ∧ dy U t x y ≤ 0 := by
  let V : Scalar := fun t x y => U t x y * E t x y
  have hv : Flat V := hu.product
  have hp (s a b) : defect U (dx V) (dx E) s a b = dx U s a b * E s a b := by
    have h : dx V s a b = dx U s a b * E s a b + U s a b * dx E s a b :=
      ((hu.first s a b).hasDerivAt.fun_mul (he.flat.hasx s a b)).deriv
    rw [defect,h,add_sub_cancel_right]
  have hq (s a b) : defect U (dy V) (dy E) s a b = dy U s a b * E s a b := by
    have h : dy V s a b = dy U s a b * E s a b + U s a b * dy E s a b :=
      ((hu.second s a b).hasDerivAt.fun_mul (he.flat.hasy s a b)).deriv
    rw [defect,h,add_sub_cancel_right]
  have ep : Edges full (defect U (dx V) (dx E)) := by
    constructor
    · intro a b h
      rw [hp]
      exact mul_nonpos_of_nonpos_of_nonneg (hu.initial a b h).1 (he.nonneg a b h)
    intro s a b h hb
    rw [hp,he.zero s a b h hb,mul_zero]
  have eq : Edges full (defect U (dy V) (dy E)) := by
    constructor
    · intro a b h
      rw [hq]
      exact mul_nonpos_of_nonpos_of_nonneg (hu.initial a b h).2 (he.nonneg a b h)
    intro s a b h hb
    rw [hq,he.zero s a b h hb,mul_zero]
  have hsym (s a b) :
      defect U (dx V) (dx E) s a b = defect U (dx V) (dx E) s a (fold full b) := by
    have hf : (fun r => U s r b) = fun r => U s r (fold full b) :=
      funext fun r => hu.symm s r b
    rw [hp,hp,he.symm s a b,dx,dx,hf]
  have hz (s a) : defect U (dy V) (dy E) s a 0 = 0 := by
    rw [hq,hu.base,zero_mul]
  have hh := nonpositive ht (defect_cont hv.dx he.flat.dx hu.cont)
    (defect_cont hv.dy he.flat.dy hu.cont) ep eq hsym hz
    (fun _ _ _ => he.no_x hv (fun _ _ _ => rfl))
    (fun _ _ _ => he.no_y hv (fun _ _ _ => rfl)) hc
  rw [hp,hq] at hh
  exact ⟨nonpos_of_mul_nonpos_left hh.1 (he.pos t x y hi),
    nonpos_of_mul_nonpos_left hh.2 (he.pos t x y hi)⟩

end
end HeatKernel.FirstFoot.SmallRanks
