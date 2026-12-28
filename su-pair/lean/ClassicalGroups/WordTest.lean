/-
Compare the balanced-digit blocks for every odd squared norm retained. The arithmetic runs in the kernel.
-/
import ClassicalGroups.WordMatrix

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

abbrev Coeffs := List ℤ
abbrev Rows := List Coeffs

def code (b : ℤ) : Coeffs → ℤ
  | [] => 0
  | c::cs => c + b * code b cs

def bounded (b : ℤ) : Coeffs → Bool
  | [] => true
  | c::cs => decide (2*|c| < b) && bounded b cs

namespace Plan
variable (p : Plan)

def stride (r : ℕ) := (p.M*r+1)*(p.D+1)
def weight (r : ℕ) : ℤ := 2^(p.B*p.stride r)
def radix : ℤ := 2^(p.B*(p.D+1))

def test (v : ℕ) (r : ℕ) (c : Coeffs) :=
  decide (c.length ≤ p.degree+1) && bounded (p.base^p.samples) c &&
  decide (2*|code p.base c| < p.radix) &&
  decide ((((v:ℤ) + p.weight r / 2) / p.weight r) % p.radix = code p.base c % p.radix)

def inspect (v : ℕ) : ℕ → Rows → Bool
  | r, [] => decide (p.R < r)
  | r, c::cs => decide (r ≤ p.R) && p.test v r c && inspect v (r+2) cs

def audit (a b c : Rows) := p.correct &&
  p.inspect (p.value 0) 1 a && p.inspect (p.value 3) 1 b && p.inspect (p.value 4) 1 c

def Tested (a b c : Rows) := ∀ i < p.samples, (p.trial i).audit a b c = true

theorem audit_spec {p : Plan} {a b c : Rows} (h : p.audit a b c = true) :
    p.correct = true ∧ p.inspect (p.value 0) 1 a = true ∧
    p.inspect (p.value 3) 1 b = true ∧ p.inspect (p.value 4) 1 c = true := by
  simpa only [audit,Bool.and_eq_true,and_assoc] using h

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
