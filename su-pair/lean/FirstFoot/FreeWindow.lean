/-
Three ordered rows at a single time. Neither the turn nor a differential equation is part of the hypotheses.
-/
import FirstFoot.FreeMoment
import FirstFoot.SampleMotion
import FirstFoot.WindingDerivative

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pinning

open IntegerLaw Laurent RayCount Contour Sampling

structure Window (m n r : ℕ) (T : ℝ) where
  X : ℤ → ℝ
  Y : ℤ → ℝ
  Z : ℤ → ℝ
  c : ℝ
  hx : OrderedLift n T X
  hy : OrderedLift m T Y
  hz : OrderedLift r T Z
  ht : 0 < T
  hi : Inside X c
  size : m+r = 2*n

namespace Window

variable {m n r : ℕ} {T a b : ℝ} (w : Window m n r T)

def triple : TripleLaw where
  H := w.hy.bits w.ht w.c
  V := w.hz.bits w.ht w.c
  R := w.hx.poles w.ht w.hi
  h0 := w.hy.bits_zero w.ht _
  v0 := w.hz.bits_zero w.ht _
  r0 := w.hx.poles_zero w.ht _

def P := base (w.hx.bits w.ht w.c)
def Q (a : ℝ) := a • w.triple.total.mass
def scale := Laurent.scale (w.hx.bits w.ht w.c)
def eta (a : ℝ) := a*w.triple.prob
def vacant := w.hy.emptyAt w.ht w.c (w.triple.V.plus w.triple.R)

def minor (B : ℤ → ℝ) (b : ℝ) : Prop :=
  wronskian w.P B = b • (w.triple.H.plus w.triple.V).mass

def pin (B : ℤ → ℝ) (j : ℤ) :=
  extract (exp (w.c-w.Y j)) (numerator w.P B (w.hx.bits w.ht (w.Y j)).mean)

theorem pos_scale : 0 < w.scale := scale_pos w.hx w.ht w.hi

theorem pin_zero : w.P 0 = 1 := base_zero (w.hx.bits_zero w.ht _)

theorem vacancy_sum : HasSum (fun j => stepOne j - w.vacant j) (w.triple.conditionalH.mean-1) := by
  rw [TripleLaw.conditionalH,mean_shift,Int.cast_one,add_sub_cancel_right]
  exact w.hy.vacancy_sum w.ht w.c _ _

end Window

end Pinning

end
end HeatKernel.FirstFoot
