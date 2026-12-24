/-
Alternating signs of an exponential sum force a shorter alternation after a tilted derivative.
-/
import FirstFoot.LaurentSigns
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

def parity (i : ℤ) : ℝ := (-1:ℝ)^i.natAbs

theorem next (i : ℤ) : parity (i+1) = -parity i := by
  simp [parity,Laurent.sign_add]

theorem two (i : ℤ) : parity (i+2) = parity i := by
  rw [show i+2 = i+1+1 by omega, next,next,neg_neg]

theorem square (i : ℤ) : parity i * parity i = 1 := by
  have he := Laurent.sign_add i (-i)
  simpa [parity] using he.symm

inductive Chain (f : ℝ → ℝ) (m : ℤ) : ℤ → ℝ → Prop where
  | start {x} : 0 < parity m * f x → Chain f m m x
  | append {j x y} : Chain f m j x → x < y → 0 < parity (j+1)*f y → Chain f m (j+1) y

variable {f g : ℝ → ℝ} {x y p : ℝ} {m n j : ℤ}

theorem Chain.last (h : Chain f m j x) : 0 < parity j * f x := by
  cases h with
  | start h => exact h
  | append _ _ h => exact h

def Shift (p : ℝ) (f g : ℝ → ℝ) :=
  ∀ x, HasDerivAt (fun u => exp (-p*u)*f u) (exp (-p*x)*g x) x

theorem Shift.middle (h : Shift p f g) (hx : 0 < parity j*f x)
    (hy : 0 < parity (j+1)*f y) (hxy : x < y) :
    ∃ z, x < z ∧ z < y ∧ 0 < parity (j+1)*g z := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (fun u _ => (h u).continuousAt.continuousWithinAt) (fun u _ => h u)
  refine ⟨z,hz.1,hz.2,?_⟩
  have hp : 0 < parity (j+1) * (exp (-p*y)*f y - exp (-p*x)*f x) := by
    rw [next] at hy ⊢
    linarith only [mul_pos (exp_pos (-p*y)) hy,mul_pos (exp_pos (-p*x)) hx]
  rw [← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he] at hp
  rw [show parity (j+1) * (exp (-p*z)*g z*(y-x)) =
    exp (-p*z)*(y-x)*(parity (j+1)*g z) by ring] at hp
  exact pos_of_mul_pos_right hp (mul_pos (exp_pos _) (sub_pos.mpr hxy)).le

theorem Chain.shorten (h : Chain f m j x) (hs : Shift p f g) :
    j = m ∨ ∃ y, y < x ∧ Chain g (m+1) j y := by
  induction h with
  | start => exact Or.inl rfl
  | @append i w v h hw hv ih =>
    obtain ⟨z,hz,hz',hg⟩ := hs.middle h.last hv hw
    right
    refine ⟨z,hz',?_⟩
    rcases ih with he|⟨u,hu,hu'⟩
    · subst i
      exact .start hg
    exact .append hu' (hu.trans hz) hg


end RayCount

end
end HeatKernel.FirstFoot
