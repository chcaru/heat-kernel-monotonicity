/-
First variation and equality of chord distances force the lifted directions to commute.
-/
import PolarHeat.EuclideanSegments


open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

namespace Plane
variable (p : Plane d f r)
include p

variable [FiniteDimensional ℝ T]

theorem inner_product (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) :
    ⟪lift d f u,lift d f v⟫ = ⟪u,v⟫ := by
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (q.exp (lift d f u)) (q.exp (t • lift d f v)) ^ 2 = ‖u - t • v‖ ^ 2 := by
    rw [p.segment hv ht,(p.lifted hu).1,p.equal u hu _ (scaled_mem hv ht)]
  have hl : ‖lift d f u‖ < d.r := by
    rw [(p.lifted hu).2]
    exact lt_of_lt_of_le (by simpa [mem_ball] using hu) p.small
  have hx := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) 0 (left_mem_Icc.mpr zero_le_one)
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub u).norm_sq
  have h₁ := (d.square_variation hl (lift d f v)).hasDerivWithinAt.derivWithin hx
  have h₂ := (hd.hasDerivWithinAt.congr he (he 0 (left_mem_Icc.mpr zero_le_one))).derivWithin hx
  have hh := h₁.symm.trans h₂
  simp only [one_smul,zero_smul,sub_zero,inner_neg_right] at hh
  linarith

theorem commuting [CompactSpace X] (hu : u ∈ ball 0 r) (hv : v ∈ ball 0 r) :
    Commute (M.P (lift d f u)) (M.P (lift d f v)) := by
  apply d.commute_short
  rw [(p.lifted hu).1,(p.lifted hv).1,p.equal u hu v hv,norm_sub_rev,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real,
    p.inner_product hv hu,(p.lifted hu).2,(p.lifted hv).2]
end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
