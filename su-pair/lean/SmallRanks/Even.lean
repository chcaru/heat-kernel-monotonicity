/-
Symmetrizing the finite evolution enforces the reflecting condition
without requiring uniqueness before the initial time.
-/
import SmallRanks.Polynomial
import SmallRanks.Rectangle

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {n : ℕ} {X : Slice n} {E U : Scalar} {hn : 0 < n}
    {f : SU n → ℝ} {full : Bool} {h : Reduction X E}

def reflect (U : Scalar) : Scalar := fun t x y => U t x y + U t x (-y)

def Starter (full : Bool) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, F x (-y) = F x y) ∧
    ∀ x y, cell full x y →
      ∃ a b, HasDerivAt (fun r => F r y) a x ∧ HasDerivAt (F x) b y ∧
        a ≤ 0 ∧ b ≤ 0

theorem Extension.evolution (he : Extension hn h f U) (hg : Gauge full E)
    (h0 : full = false → ∀ x y z, X x y = X x z)
    (hf : Starter full (fun x y => f (h.group x y))) :
    Evolution full E (reflect U) := by
  refine ⟨he.cont.add (he.cont.comp (f := fun p : ℝ × ℝ × ℝ => (p.1,p.2.1,-p.2.2))
    (by fun_prop)),?_,?_,?_,?_,?_⟩
  · intro t x y
    exact (he.first t x y).add (he.first t x (-y))
  · intro t x y
    exact (he.second t x y).add ((he.second t x (-y)).comp y
      (differentiableAt_id.neg (x := y)))
  · intro t x y
    cases hfull : full
    · unfold reflect
      rw [he.consistent t x y 0 (h0 hfull _ _ _),he.consistent t x (-y) 0 (h0 hfull _ _ _)]
      simp [fold]
    rcases le_total 0 y with hy|hy
    · simp [fold,abs_of_nonneg hy]
    simp [reflect,fold,abs_of_nonpos hy,add_comm]
  · have hs (t x y) : E t x (-y) = E t x y := by
      rw [hg.symm t x (-y),hg.symm t x y]
      simp [fold]
    simpa only [hs,← add_mul,reflect] using he.product.add he.product.even
  intro x y hc
  obtain ⟨a,b,hx,hy,ha,hb⟩ := hf.2 x y hc
  have hh (x y) : reflect U 0 x y = f (h.group x y) + f (h.group x y) := by
    rw [reflect,he.start,he.start]
    exact congrArg (f (h.group x y) + ·) (hf.1 x y)
  have hv : reflect U 0 = fun x y => f (h.group x y) + f (h.group x y) :=
    funext fun x => funext (hh x)
  unfold dx dy
  rw [hv]
  exact ⟨(hx.fun_add hx).deriv.trans_le (add_nonpos ha ha),
    (hy.fun_add hy).deriv.trans_le (add_nonpos hb hb)⟩

end
end HeatKernel.FirstFoot.SmallRanks
