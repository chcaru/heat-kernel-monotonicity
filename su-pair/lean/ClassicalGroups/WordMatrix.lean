/-
Pack the two exponents and the polynomial degree into one integer, truncating only above the requested window.
-/
import ClassicalGroups.IntegralEntry

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

structure Plan where
  m : ℕ
  M : ℕ
  R : ℕ
  B : ℕ
  samples : ℕ

namespace Plan
variable (p : Plan)

def dimension := p.m+1
def degree := p.m*(p.m+1)/2 + 4
def D := p.degree + (p.samples-1)
def trial (i : ℕ) : Plan := {p with B := p.B+i}
def span := (p.M*p.R+2)*(p.D+1)
def width := p.B*p.span
def base : ℤ := 2^p.B
def offset (k : ℤ) := ((p.M:ℤ)*k^2 + k).toNat * (p.D+1)
def shift (i : ℕ) := (i:ℤ)-5

def localRow (r q : ℕ) (k : ℤ) :=
  acc (fun i => entry q r k i * (2:ℤ)^(p.B*(q-i))) (q+1)

def cell (r q : ℕ) (k : ℤ) : ℤ :=
  if p.offset k < p.span then
    p.localRow r q k * (2:ℤ)^(p.B*p.offset k)
  else 0

def raw (r q : ℕ) := acc (fun i => p.cell r q (shift i)) 11
def packed : Table := fun r q => (p.raw r q % (2:ℤ)^p.width).toNat

def value (h : ℕ) := evaluate p.width h p.m p.packed
def correct := solved p.width p.m p.packed

def polynomial (r q : ℕ) (k : ℤ) : ℤ :=
  ∑ i ∈ range (q+1), entry q r k i * p.base^(q-i)

theorem local_eq (k : ℤ) : p.localRow r q k = p.polynomial r q k := by
  simp only [localRow,acc_eq,polynomial,base,pow_mul]

theorem big (i : ℕ) (h : p.span ≤ i) : (p.base:ZMod (2^p.width))^i = 0 := by
  have hd : 2^p.width ∣ (2:ℕ)^(p.B*i) :=
    pow_dvd_pow _ (Nat.mul_le_mul_left _ h)
  have he := ZMod.natCast_eq_zero_iff _ _ |>.mpr hd
  simpa only [base,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using he

theorem cell_eq (k : ℤ) : (p.cell r q k : ZMod (2^p.width)) =
    (p.polynomial r q k:ZMod (2^p.width))*(p.base:ZMod (2^p.width))^p.offset k := by
  rw [cell]
  split
  · rw [Int.cast_mul,p.local_eq,base,pow_mul,Int.cast_pow]
  next h => rw [p.big _ (le_of_not_gt h),mul_zero,Int.cast_zero]

theorem packed_eq (r q : ℕ) :
    (p.packed r q:ZMod (2^p.width)) =
      ∑ i : Fin 11, (p.polynomial r q (shift i.val):ZMod (2^p.width))*
        (p.base:ZMod (2^p.width))^p.offset (shift i.val) := by
  have hp : (0:ℤ) < ↑(2^p.width:ℕ) := by positivity
  rw [packed,← Int.cast_natCast,show (2:ℤ)^p.width = ↑(2^p.width:ℕ) by push_cast;rfl,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),ZMod.intCast_mod,raw,acc_eq,Int.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => p.cell_eq _

end Plan
end
end HeatKernel.FirstFoot.CentralCheck
