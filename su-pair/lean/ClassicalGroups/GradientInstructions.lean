/-
Integer operators for the derivative and the radial sign certificate. The parameter L encloses a scaled value of pi squared.
-/
import ClassicalGroups.SignInstructions

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

def digits : ℤ := 10^17
def lowerPi : ℤ := 986960440108935861
def pref (n : ℤ) := 12*n*digits

def growth (n L a : ℤ) (p : Coeffs) : Coeffs :=
  let s := n^2-1
  plus (times (-n^2*s*L) p) (0 :: plus (times (6*n*s*digits) p)
    (0 :: plus (times (-12*(n-1)*digits) p) (times (pref n) (applyD a p))))

def pressure (n a : ℤ) (p : Coeffs) : Coeffs :=
  let q := applyD a p
  plus (times n p) (plus (times n q) (0 :: times (-1) q))

def operate (f : ℤ → Coeffs → Coeffs) : ℤ → Rows → Rows
  | _, [] => []
  | j, p::ps => f j p :: operate f (j-2) ps

def deduct (z : ℤ) : Rows → Rows
  | [] => [[-z]]
  | p::ps => plus [-z] p :: ps

def signRows (m : ℕ) (w L : ℤ) (cs : Rows) :=
  let n : ℤ := m+1
  let gs := operate (growth n L) 0 cs
  let vs := operate (pressure n) 0 gs
  deduct (w*(6*n*digits)) (operate (fun _ => times ((-1:ℤ)^m)) 0 vs)

def signTest (m : ℕ) (w q : ℤ) (cs : Rows) :=
  certify (m+1) q (signRows m w lowerPi cs) &&
  certify (m+1) q (signRows m w (lowerPi+1) cs)
end
end HeatKernel.FirstFoot.CentralCheck
