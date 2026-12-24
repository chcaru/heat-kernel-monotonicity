/-
For the powers of the logistic density the second derivative is a
combination of two consecutive powers. A reversed pair of signs then
persists at every higher power, at most losing a linear factor in size.
-/
import FirstFoot.CircleExtrema

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def nextOp (p : ℕ) (u v : ℝ) := (p:ℝ)^2*u-p*(p+1/2)*v

structure Chain (T : ℝ) (f g : ℕ → ℝ → ℝ) : Prop where
  even : ∀ p x, f p (-x) = f p x
  reflect : ∀ p x, f p (2*T-x) = f p x
  d : ∀ p, 1 ≤ p → ∀ x, HasDerivAt (f p) (g p x) x
  dd : ∀ p, 1 ≤ p → ∀ x,
    HasDerivAt (g p) (nextOp p (f p x) (f (p+1) x)) x

namespace Chain

variable {f g F G : ℕ → ℝ → ℝ} {T : ℝ}

theorem sub_mul (hf : Chain T f g) (hF : Chain T F G) (u : ℝ) :
    Chain T (fun p x => f p x-u*F p x) (fun p x => g p x-u*G p x) where
  even p x := by rw [hf.even,hF.even]
  reflect p x := by rw [hf.reflect,hF.reflect]
  d p hp x := (hf.d p hp x).fun_sub ((hF.d p hp x).const_mul u)
  dd p hp x := by
    rw [show nextOp p (f p x-u*F p x) (f (p+1) x-u*F (p+1) x) =
      nextOp p (f p x) (f (p+1) x)-u*nextOp p (F p x) (F (p+1) x) by unfold nextOp; ring]
    exact (hf.dd p hp x).fun_sub ((hF.dd p hp x).const_mul u)

private theorem weighted {p : ℕ} {u v : ℝ} (hp : 1 ≤ p) (h : 0 < u)
    (ha : nextOp p u v ≤ 0) : (p:ℝ)*u ≤ (↑(p+1:ℕ):ℝ)*v := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hv : (p:ℝ)*u ≤ (p+1/2:ℝ)*v := by
    apply le_of_mul_le_mul_left _ hp'
    unfold nextOp at ha
    linarith only [ha]
  have hv' : 0 < v :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hp' h) hv) (by positivity)
  push_cast
  linarith only [hv,hv']

/-- A uniform pair of opposite signs can be propagated through all
subsequent equations of the chain. -/
theorem propagate (hf : Chain T f g) {p : ℕ} (hp : 1 ≤ p) {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hd : 0 < δ)
    (hs : δ ≤ p*f p a) (ht : p*f p b ≤ -δ) :
    ∀ j : ℕ, p ≤ j → ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ T ∧ δ ≤ j*f j x ∧ j*f j y ≤ -δ := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨a,b,ha,hab,hb,hs,ht⟩
  | succ j hj ih =>
    obtain ⟨s,t,hs0,hst,ht0,h1,h2⟩ := ih
    have hj' := hp.trans hj
    have hj0 : (0:ℝ) < j := by exact_mod_cast hj'
    have hs' := pos_of_mul_pos_right (hd.trans_le h1) hj0.le
    have ht' : f j t < 0 := neg_of_mul_neg_right (h2.trans_lt (by linarith)) hj0.le
    obtain ⟨x,y,hx,hxy,hy,hm,hl,hx2,hy2⟩ := extrema (hf.d j hj') (hf.dd j hj')
      (hf.even j) (hf.reflect j) hs0 hst ht0 hs' ht'
    have hx' := weighted hj' (hs'.trans_le hm) hx2
    have hy' := weighted hj' (neg_pos.mpr (hl.trans_lt ht'))
      (v := -f (j+1) y) (by unfold nextOp at hy2 ⊢; linarith only [hy2])
    refine ⟨x,y,hx,hxy,hy,?_,?_⟩
    · exact h1.trans ((mul_le_mul_of_nonneg_left hm hj0.le).trans hx')
    · linarith only [hy',mul_le_mul_of_nonneg_left hl hj0.le,h2]

end Chain

end
end HeatKernel.FirstFoot.Circle
