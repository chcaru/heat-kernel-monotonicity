/-
Exact cardinality of the period quotient and spacing of its classes.
-/
import PolarHeat.CyclicLattice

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
namespace Frame
variable (h : Frame r e)
include h

theorem degree (lo : coroots e ≤ L) (hi : L ≤ weights e) (i : Fin n) :
    index e L = n / stride L (e i) := by
  have ha : Nat.card (L ⧸ pieces e L) =
      Nat.card ↥(AddSubgroup.zmultiples ((pieces e L).mkQ (step L (e i)))) := by
    rw [generates lo hi i]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv.symm
  rw [index,ha,Nat.card_zmultiples,← h.order lo i]
  have ht (d : ℕ) : stride (pieces e L) (step L (e i)) ∣ d ↔
      stride (coroots e) ((stride L (e i):ℤ) • e i) ∣ d := by
    rw [← Int.natCast_dvd_natCast,stride_dvd,← Int.natCast_dvd_natCast,stride_dvd]
    rfl
  exact Nat.dvd_antisymm ((ht _).mpr dvd_rfl) ((ht _).mp dvd_rfl)

theorem steps (lo : coroots e ≤ L) (hi : L ≤ weights e) (i : Fin n) :
    stride L (e i) * index e L = n := by rw [h.degree lo hi i,Nat.mul_div_cancel' (h.divides lo i)]

theorem periods (lo : coroots e ≤ L) (hi : L ≤ weights e) (i : Fin n) :
    stride L (e i) = n / index e L :=
  Nat.eq_div_of_mul_eq_left (by
    have hn := h.steps lo hi i
    have := h.rank
    intro hz
    rw [hz,mul_zero] at hn
    omega) (h.steps lo hi i)

end Frame
end
end PolarHeat.TypeA
