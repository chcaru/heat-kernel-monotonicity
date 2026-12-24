/-
Multiply two periodized kernels by grouping the product by the difference
of the two image indices. Away from the diagonal this is a real addition
formula. The auxiliary h terms disappear between opposite shifts.
-/
import FirstFoot.CircleSeries

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def cross (T p q x : ℝ) (m : ℤ) :=
  ∑' j : ℤ, k p (x+j*(2*T)) * k q (x+↑(j+m)*(2*T))

def discr (p q A : ℝ) := p^2 + q^2 - 2*A*p*q + A^2-1

variable {T p q : ℝ}

private theorem product_rows (hp : Valid p) (hq : Valid q) (ht : 0 < T) (x : ℝ) :
    HasSum (fun z : ℤ × ℤ => k p (x+z.1*(2*T))*k q (x+↑(z.1+z.2)*(2*T)))
      (K T p x * K T q x) := by
  let f := fun z : ℤ × ℤ => k p (x+z.1*(2*T))*k q (x+↑(z.1+z.2)*(2*T))
  have hrow (j : ℤ) : HasSum (fun m => f (j,m)) (k p (x+j*(2*T))*K T q x) :=
    ((Equiv.addLeft j).hasSum_iff.mpr (hq.sum ht x)).mul_left _
  have hs : Summable f := by
    refine (summable_prod_of_nonneg (fun z => mul_nonneg (hp.pos _).le (hq.pos _).le)).mpr
      ⟨fun j => (hrow j).summable, ?_⟩
    exact ((hp.series ht x).mul_right (K T q x)).congr fun j => (hrow j).tsum_eq.symm
  have he := hs.hasSum.prod_fiberwise hrow
  have hv := he.unique ((hp.sum ht x).mul_right (K T q x))
  exact hv ▸ hs.hasSum

theorem cross_row (hp : Valid p) (hq : Valid q) (ht : 0 < T) (x : ℝ) (m : ℤ) :
    HasSum (fun j : ℤ => k p (x+j*(2*T)) * k q (x+↑(j+m)*(2*T))) (cross T p q x m) :=
  ((product_rows hp hq ht x).summable.prod_symm.prod_factor m).hasSum

theorem cross_sum (hp : Valid p) (hq : Valid q) (ht : 0 < T) (x : ℝ) :
    HasSum (cross T p q x) (K T p x * K T q x) :=
  ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr (product_rows hp hq ht x)).prod_fiberwise
    (cross_row hp hq ht x)

theorem cross_same (T p x : ℝ) : cross T p p x 0 = W T p x := by
  simp [cross, W, sq]

private theorem add_identity (hp : Valid p) (hq : Valid q) (x d : ℝ) :
    discr p q (cosh d) * (k p x * k q (x+d)) =
    sinh d * (h q (x+d)-h p x) +
      (p-cosh d*q)*k q (x+d) + (q-cosh d*p)*k p x := by
  have h0 := hp.denom x
  have h1 := hq.denom (x+d)
  unfold discr h k
  field_simp
  rw [cosh_add, sinh_add]
  linear_combination (1+p*cosh x) * (cosh_sq d) - sinh d^2 * (cosh_sq x)

def hdifference (T c x y : ℝ) := ∑' j : ℤ, (h c (x+j*(2*T))-h c (y+j*(2*T)))

theorem cross_diff (hp : Valid p) (hq : Valid q) (ht : 0 < T) (x y : ℝ) (m : ℤ) :
    discr p q (cosh (m*(2*T))) * (cross T p q x m - cross T p q y m) =
      sinh (m*(2*T)) * (hdifference T q x y - hdifference T p x y) +
      (p-cosh (m*(2*T))*q)*(K T q x-K T q y) +
      (q-cosh (m*(2*T))*p)*(K T p x-K T p y) := by
  let e := Equiv.addRight m
  let d := (m:ℝ)*(2*T)
  have hl := ((cross_row hp hq ht x m).sub (cross_row hp hq ht y m)).mul_left
    (discr p q (cosh d))
  have ha := ((e.hasSum_iff.mpr (hq.h_diff ht x y).hasSum).sub
    (hp.h_diff ht x y).hasSum).mul_left (sinh d)
  have hb := (e.hasSum_iff.mpr ((hq.sum ht x).sub (hq.sum ht y))).mul_left (p-cosh d*q)
  have hc := ((hp.sum ht x).sub (hp.sum ht y)).mul_left (q-cosh d*p)
  refine hl.unique (((ha.add hb).add hc).congr_fun fun j => ?_)
  simp only [Function.comp_apply, e, Equiv.coe_addRight, Int.cast_add]
  have he (v : ℝ) : v + ((j:ℝ)+m)*(2*T) = v+j*(2*T)+d := by unfold d; ring
  rw [he x, he y]
  linarith only [add_identity hp hq (x+j*(2*T)) d, add_identity hp hq (y+j*(2*T)) d]

theorem cross_pair (hp : Valid p) (hq : Valid q) (ht : 0 < T) (x y : ℝ) (m : ℤ) :
    discr p q (cosh (m*(2*T))) *
      ((cross T p q x m - cross T p q y m) + (cross T p q x (-m) - cross T p q y (-m))) =
      2*((p-cosh (m*(2*T))*q)*(K T q x-K T q y) +
        (q-cosh (m*(2*T))*p)*(K T p x-K T p y)) := by
  have h := cross_diff hp hq ht x y (-m)
  rw [Int.cast_neg, neg_mul, cosh_neg, sinh_neg] at h
  linarith only [h, cross_diff hp hq ht x y m]

end
end HeatKernel.FirstFoot.Circle
