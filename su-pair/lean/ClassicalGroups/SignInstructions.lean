/-
Integer operators used to certify positivity of an exponential polynomial on the whole half-line.
-/
import ClassicalGroups.WordTest

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

def times (a : ℤ) : Coeffs → Coeffs
  | [] => []
  | b::p => a*b :: times a p

def plus : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b) :: plus p q

def dFrom : ℤ → Coeffs → Coeffs
  | _, [] => []
  | a, b::p => a*b :: dFrom (a+1) p

def slope (p : Coeffs) := dFrom 1 p.tail
def applyD (a : ℤ) (p : Coeffs) := plus (slope p) (times a p)
def move (n : ℤ) : Coeffs → Coeffs
  | [] => []
  | a::p => let r := move n p; plus (a::r) (times n r)

def liftRows (d : ℤ) : ℤ → Rows → Rows
  | _, [] => []
  | a, p::ps => applyD a p :: liftRows d (a+d) ps

def originSum : Rows → ℤ
  | [] => 0
  | p::ps => p.headD 0 + originSum ps

def positiveOn : ℕ → Rows → Bool
  | _, [] => true
  | 0, _ => false
  | r+1, []::ps => positiveOn r ps
  | r+1, p::ps => decide (0 ≤ originSum (p::ps)) &&
      positiveOn r (slope p :: liftRows 2 2 ps)

def clipNegative : Coeffs → Coeffs
  | [] => []
  | a::p => min a 0 :: clipNegative p

def charges : Rows → Coeffs
  | [] => []
  | p::ps => plus (clipNegative p) (charges ps)

def foldRows : ℕ → Rows → Rows
  | _, [] => []
  | 0, p::ps => [plus p (charges ps)]
  | i+1, p::ps => p :: foldRows i ps

def discount (a b c : ℤ) : Coeffs → Coeffs
  | [] => []
  | x::p => min (x*a) (x*b) / c :: discount a b c p

def precision : ℤ := 10^35

def shifted (n q : ℤ) : ℕ → Rows → Rows
  | _, [] => []
  | i, p::ps => discount (q^i) ((q+1)^i) (precision^i) (move n p) ::
      shifted n q (i+1) ps

def certify (n q : ℤ) (ps : Rows) :=
  positiveOn 480 (foldRows 4 (shifted n q 0 ps)).reverse
end
end HeatKernel.FirstFoot.CentralCheck
