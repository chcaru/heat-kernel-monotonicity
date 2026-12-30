/-
The first multiple in an intermediate lattice and its order modulo the coroots.
-/
import PolarHeat.CyclicModulus

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

def stride (L : Submodule ℤ V) (v : V) := addOrderOf (L.mkQ v)

omit [InnerProductSpace ℝ V] in
lemma stride_dvd : (stride L x : ℤ) ∣ l ↔ l • x ∈ L := by
  rw [stride,addOrderOf_dvd_iff_zsmul_eq_zero,← map_zsmul,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

omit [InnerProductSpace ℝ V] in
lemma step_mem (L : Submodule ℤ V) (x : V) : (stride L x : ℤ) • x ∈ L :=
  stride_dvd.mp dvd_rfl

namespace Frame
variable (h : Frame r e)
include h

lemma divides (hL : coroots e ≤ L) (i) : stride L (e i) ∣ n := by
  exact Int.natCast_dvd_natCast.mp (stride_dvd.mpr (hL ((h.modulus _ i).mpr dvd_rfl)))

lemma order (hL : coroots e ≤ L) (i) :
    addOrderOf ((coroots e).mkQ ((stride L (e i):ℤ) • e i)) = n / stride L (e i) := by
  let p := stride L (e i)
  have hp := h.divides hL i
  have hpos : 0 < p := Nat.pos_of_dvd_of_pos hp (by have := h.rank; omega)
  have hn : n = n / p * p := (Nat.div_mul_cancel hp).symm
  have ht (d : ℕ) : stride (coroots e) ((p:ℤ) • e i) ∣ d ↔ n / p ∣ d := by
    rw [← Int.natCast_dvd_natCast,stride_dvd,← mul_smul,h.modulus,← Nat.cast_mul,
      Int.natCast_dvd_natCast]
    conv_lhs => lhs; rw [hn]
    exact Nat.mul_dvd_mul_iff_right hpos
  exact Nat.dvd_antisymm ((ht _).mpr dvd_rfl) ((ht _).mp dvd_rfl)

end Frame
end
end PolarHeat.TypeA
