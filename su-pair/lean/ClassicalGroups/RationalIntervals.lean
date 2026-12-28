/-
Fixed-point intervals for the two endpoints and the two higher derivatives. All divisions round outwards.
-/
import ClassicalGroups.GradientInstructions

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

namespace Bounds

def radix : ℤ := 10^110

structure Box where
  lo : ℤ
  hi : ℤ

def pt (z : ℤ) : Box := ⟨z*radix,z*radix⟩

def Box.plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Box.opposite (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def Box.divide (a : Box) (d : ℕ) : Box := ⟨a.lo/d,-(-a.hi/d)⟩

def Box.product (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lr := a.lo*b.hi
  let rl := a.hi*b.lo
  let rr := a.hi*b.hi
  ⟨min (min ll lr) (min rl rr) / radix,
    -(-(max (max ll lr) (max rl rr)) / radix)⟩

instance : Add Box := ⟨Box.plus⟩
instance : Neg Box := ⟨Box.opposite⟩
instance : Sub Box := ⟨fun a b => a + -b⟩
instance : Mul Box := ⟨Box.product⟩

def power (a : Box) : ℕ → Box
  | 0 => pt 1
  | k+1 => power a k * a

def poly (x : Box) : Coeffs → Box
  | [] => pt 0
  | a::p => pt a + x*poly x p

def eval (x v : Box) : Rows → Box
  | [] => pt 0
  | p::ps => poly x p + v*eval x v ps

def expansion (x : Box) : ℕ → Box
  | 0 => pt 0
  | k+1 => expansion x k + (power x k).divide k.factorial

def symmetric (d : ℕ) : Box := (⟨-radix,radix⟩ : Box).divide d

def squares : ℕ → Box → Box
  | 0, x => x
  | k+1, x => let a := squares k x; a*a

def exponential (x : Box) :=
  squares 8 (expansion ((-x).divide 128) 30 + symmetric 1000000000000000000000000000000)

def circle : Box := (⟨lowerPi*radix,(lowerPi+1)*radix⟩ : Box).divide (10^17)

def segment (a b : ℕ) : Box := (⟨a*radix,b*radix⟩ : Box).divide (10^8)

end Bounds
end
end HeatKernel.FirstFoot.CentralCheck
