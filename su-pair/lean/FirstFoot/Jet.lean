/-
Real spatial jets through order four and their two logarithmic invariants.
The product rule adds the invariants even when one factor vanishes.
-/
import FirstFoot.SampleMotion

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Jet where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Jet

def mul (p q : Jet) : Jet :=
  ⟨p.a*q.a, p.b*q.a+p.a*q.b,
   p.c*q.a+2*p.b*q.b+p.a*q.c,
   p.d*q.a+3*p.c*q.b+3*p.b*q.c+p.a*q.d,
   p.e*q.a+4*p.d*q.b+6*p.c*q.c+4*p.b*q.d+p.a*q.e⟩

def exponential (b s : ℝ) : Jet := ⟨b,s*b,s^2*b,s^3*b,s^4*b⟩

/-- At a nonzero value these parameters are the first logarithmic
derivative and minus four times the third logarithmic derivative. -/
def Regular (p : Jet) (u w : ℝ) : Prop :=
  p.b = u*p.a ∧ p.d = 3*u*p.c - (2*u^3+w/4)*p.a

/-- At a simple zero these are the same invariants after division
by the local coordinate vanishing at the zero. -/
def Root (p : Jet) (u w : ℝ) : Prop :=
  p.a = 0 ∧ p.c = 2*u*p.b ∧ p.e = 4*u*p.d-(8*u^3+w)*p.b

variable {p q : Jet} {u v w z : ℝ}

theorem exponential_regular (b s : ℝ) : (exponential b s).Regular s 0 := by
  simp only [Regular, exponential]
  exact ⟨trivial, by ring⟩

theorem Regular.mul (hp : p.Regular u w) (hq : q.Regular v z) :
    (p.mul q).Regular (u+v) (w+z) := by
  unfold Regular
  dsimp only [Jet.mul]
  rw [hp.2, hq.2, hp.1, hq.1]
  constructor <;> ring

theorem Root.mul (hp : p.Root u w) (hq : q.Regular v z) :
    (p.mul q).Root (u+v) (w+z) := by
  unfold Root
  dsimp only [Jet.mul]
  rw [hp.2.2, hp.2.1, hp.1, hq.2, hq.1]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem mul_comm (p q : Jet) : p.mul q = q.mul p := by
  unfold mul
  congr 1 <;> ring

theorem Regular.mul_root (hp : p.Regular u w) (hq : q.Root v z) :
    (p.mul q).Root (u+v) (w+z) := by
  rw [mul_comm, add_comm u, add_comm w]
  exact hq.mul hp

end Jet

end Jets

end
end HeatKernel.FirstFoot
