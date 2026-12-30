/-
Symmetry and trace tests on the common even span.
-/
import PolarHeat.CartanBracketSpan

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

lemma even_commute {Z : Op H × Op G} (h : Z ∈ L.even R) : Commute Z.1 L.S := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    change Commute ⁅L.P x,L.P y⁆ L.S
    rw [commute_iff_eq,Ring.lie_def,mul_sub,sub_mul,← mul_assoc,← mul_assoc L.S,L.odd,L.odd,
      neg_mul,neg_mul,mul_assoc _ L.S,mul_assoc _ L.S,L.odd,L.odd,mul_neg,mul_neg,neg_neg,
      neg_neg,mul_assoc,mul_assoc (L.P y)]
  | zero => exact Commute.zero_left _
  | add x y _ _ hx hy => exact hx.add_left hy
  | smul t x _ hx => exact hx.smul_left t

lemma even_orthogonal {Z : Op H × Op G} (h : Z ∈ L.even R)
    (ha : ∀ v, ⁅A,L.P v⁆ = 0) : traceForm A Z.1 = 0 := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    change traceForm A ⁅L.P x,L.P y⁆ = _
    rw [← trace_invariant,ha,trace_symm,map_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [Prod.fst_add,map_add,hx,hy,zero_add]
  | smul t x _ hx => rw [Prod.smul_fst,map_smul,hx,smul_zero]

end System

end CartanMatrix
end
end PolarHeat
