/-
A rational point in coweight coordinates and its pairings with the roots and fundamental coweights.
-/
import PolarHeat.ExceptionalCell

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

structure Ray (n : ℕ) where
  N : ℤ
  b : Row n

namespace Ray
variable (e : Ray n)

def pairing (l : Row n) := (List.ofFn fun i => e.b i * l i).sum
def point (w : Fin n → V) := (e.N:ℝ)⁻¹ • combine w e.b

structure Valid (e : Ray n) (T : Table n) : Prop where
  pos : 0 < e.N
  nonneg : ∀ i, 0 ≤ e.b i
  highest : e.pairing T.θ = e.N
  bounds : ∀ i, 2 * e.pairing (T.M i) ≤ e.N * T.M i i

theorem eval (l : Row n) : (e.pairing l:ℝ) = ∑ i, (e.b i:ℝ)*l i := by
  simp only [pairing,List.sum_ofFn,Int.cast_sum,Int.cast_mul]

theorem root (f : Frame r a w) (l : Row n) :
    ⟪axisVec r a l,e.point w⟫ = (e.pairing l:ℝ)/e.N := by
  rw [axisVec,rescale,point,real_inner_smul_right,real_inner_smul_left,show combine w e.b = ∑ k,(e.b k:ℝ) • w k from rfl,
    inner_sum,e.eval]
  simp only [real_inner_smul_right,f.combination]
  simp_rw [← mul_assoc (e.b _:ℝ) _ r]
  rw [← sum_mul, mul_comm _ r,inv_mul_cancel_left₀ f.pos.ne',inv_mul_eq_div]
end Ray

end
end PolarHeat.Exceptional
