/-
Endpoint and spatial sign tests using only outward-rounded operations.
-/
import ClassicalGroups.RationalIntervals

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

namespace Bounds

structure Input where
  m : ℕ
  w0 : ℕ
  w3 : ℕ
  w4 : ℕ
  p0 : Rows
  p3 : Rows
  p4 : Rows

def approx (m w : ℕ) (x v : Box) (cs : Rows) :=
  (pt ((-1:ℤ)^m) * eval x v cs).divide w

def enclose (m w : ℕ) (x v : Box) (cs : Rows) :=
  approx m w x v cs + symmetric 100000000000

def gradient (a : Input) (x : Box) :=
  let n := a.m+1
  let v := exponential x
  let h := enclose a.m a.w0 x v a.p0
  let d := approx a.m a.w0 x v (liftRows (-2) 0 a.p0) + pt 64*symmetric 100000000000
  let z := pt (n:ℤ)
  let s := z*z-pt 1
  let u := (s*x).divide 2 - (z*s*circle).divide 12 - (pt 1-(pt 1).divide n)*(x*x)
  u*h + (x*x)*d

def spatial (a : Input) (x : Box) :=
  let n := a.m+1
  let v := exponential x
  let h := enclose a.m a.w0 x v a.p0
  let g := enclose a.m a.w3 x v a.p3
  let k := enclose a.m a.w4 x v a.p4
  let u := (pt 2*x).divide n
  let d := pt 2*x*(pt 1-(pt 1).divide n) - (pt a.m*circle).divide 3
  let f := pt 3*d*d - (pt 2*pt a.m*circle*circle).divide 15
  let j := pt 6*g + (power u 3 + pt 3*u*d)*h
  (j,pt 24*k - (power u 4 + pt 6*power u 2*d+f)*h + pt 4*u*j)

def test (a : Input) (l r : ℕ) :=
  let h := spatial a (segment l r)
  decide (0 < (gradient a (segment l l)).lo) &&
  decide ((gradient a (segment r r)).hi < 0) &&
  decide (h.1.hi < 0) && decide (0 < h.2.lo)

end Bounds
end
end HeatKernel.FirstFoot.CentralCheck
