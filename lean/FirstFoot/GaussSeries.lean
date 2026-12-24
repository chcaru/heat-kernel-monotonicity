/-
The product rule for moving bilateral series with locally uniform exponential moments.
-/
import FirstFoot.GaussTame

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

structure Series where
  f : Curve
  d : Curve
  bound : Tame f
  bound_d : Tame d
  deriv : ∀ j y, HasDerivAt (fun z => f z j) (d y j) y

namespace Series

variable (A B : Series)

def const (a : Coeff) (h : Rapid a) : Series where
  f _ := a
  d _ _ := 0
  bound := Tame.const h
  bound_d := Tame.const (by
    intro x
    exact (summable_zero (α := ℝ) (β := ℤ)).congr fun k => by simp [stretch])
  deriv _ _ := hasDerivAt_const _ _

def add : Series where
  f y := A.f y + B.f y
  d y := A.d y + B.d y
  bound := A.bound.add B.bound
  bound_d := A.bound_d.add B.bound_d
  deriv j y := (A.deriv j y).fun_add (B.deriv j y)

def scale (a : ℝ) : Series where
  f y := a • A.f y
  d y := a • A.d y
  bound := A.bound.scale a
  bound_d := A.bound_d.scale a
  deriv j y := (A.deriv j y).const_mul a

theorem conv_deriv (j : ℤ) (y : ℝ) :
    HasDerivAt (fun z => conv (A.f z) (B.f z) j)
      (conv (A.d y) (B.f y) j + conv (A.f y) (B.d y) j) y := by
  let R := |y|+1
  have hy : y ∈ Set.Ioo (-R) R := abs_lt.mp (lt_add_one _)
  obtain ⟨u,hu,he⟩ := A.bound.uniform R
  obtain ⟨v,hv,hk⟩ := B.bound.uniform R
  obtain ⟨w,hw,ha⟩ := A.bound_d.uniform R
  obtain ⟨r,hr,hb⟩ := B.bound_d.uniform R
  have hs := (conv_sum hw hv j).summable.add (conv_sum hu hr j).summable
  have hd := (conv_sum (A.bound_d.summable y) (B.bound.summable y) j).add
    (conv_sum (A.bound.summable y) (B.bound_d.summable y) j)
  refine HasDerivAt.congr_deriv (hasDerivAt_tsum_of_isPreconnected
    (g := fun i z => A.f z i*B.f z (j-i))
    (g' := fun i z => A.d z i*B.f z (j-i)+A.f z i*B.d z (j-i))
    hs isOpen_Ioo isPreconnected_Ioo (fun _ z _ => (A.deriv _ z).fun_mul (B.deriv _ z))
    ?_ hy (conv_sum (A.bound.summable y) (B.bound.summable y) j).summable hy) hd.tsum_eq
  intro i z hz
  have hl := (abs_lt.mpr hz).le
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (ha _ z hl) (hk _ z hl) (norm_nonneg _) ((norm_nonneg _).trans (ha i z hl))
  · rw [norm_mul]
    exact mul_le_mul (he _ z hl) (hb _ z hl) (norm_nonneg _) ((norm_nonneg _).trans (he i z hl))

def mul : Series where
  f y := conv (A.f y) (B.f y)
  d y := conv (A.d y) (B.f y) + conv (A.f y) (B.d y)
  bound := A.bound.product B.bound
  bound_d := (A.bound_d.product B.bound).add (A.bound.product B.bound_d)
  deriv := A.conv_deriv B

end Series

end Gaussian

end
end HeatKernel.FirstFoot
