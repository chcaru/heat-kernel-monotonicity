/-
The common span of the even tangent brackets, in either order.
-/
import PolarHeat.CartanMatrixSystem

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

def even : Submodule ℝ (Op H × Op G) :=
  Submodule.span ℝ {W | ∃ x y, W = (⁅L.P x,L.P y⁆,⁅R.P x,R.P y⁆)}

lemma bracket (x y : T) : (⁅L.P x,L.P y⁆,⁅R.P x,R.P y⁆) ∈ L.even R :=
  Submodule.subset_span ⟨_,_,rfl⟩

lemma even_swap {Z : Op H × Op G} (h : Z ∈ L.even R) : Z.swap ∈ R.even L := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    exact R.bracket L x y
  | zero => exact (R.even L).zero_mem
  | add x y _ _ hx hy => exact (R.even L).add_mem hx hy
  | smul t x _ hx => exact (R.even L).smul_mem t hx

lemma even_skew {Z : Op H × Op G} (h : Z ∈ L.even R) : Skew Z.1 := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    exact (L.skew x).bracket (L.skew y)
  | zero => change Skew (0 : Op H);intro x y;simp
  | add x y _ _ hx hy => exact hx.add hy
  | smul t x _ hx => exact hx.smul t

end System

end CartanMatrix
end
end PolarHeat
