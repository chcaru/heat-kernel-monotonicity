/-
Rescale the matched factors back to Jacobi frequencies.
-/
import PolarHeat.RootFrame
import PolarHeat.FrequencyRadius
import PolarHeat.CrystallographicRoots
import PolarHeat.MatchedRoots

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open PDE Real
variable [FiniteDimensional ℝ T] (h : M.Flat F)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι : Type} [Fintype ι] {Q : ι → Factor W} {A : W ≃ₗᵢ[ℝ] F}
    (d : Dynkin.System Q) (g : JacobiFrame.RootMatch Q (M.roots h) A)

omit [Fintype ι] in
include g in
theorem index_rank (i : ι) :
    (finrank ℝ (M.rootSpace (π • A (Q i).a)) : ℝ) = (Q i).m := by
  rw [g.mult i]
  rcases g.sign i with hi | hi
  · rw [hi,M.normalization,M.weight_space];rfl
  rw [hi,smul_neg,M.root_neg,M.normalization,M.weight_space];rfl

include d g in
theorem active_rank {x : W} (hx : 0 < Dynkin.mult Q x) :
    (finrank ℝ (M.rootSpace (π • A x)) : ℝ) = Dynkin.mult Q x := by
  obtain ⟨i,rfl|rfl⟩ := d.active.mp hx
  · rw [M.index_rank h g,d.count]
  rw [map_neg,smul_neg,M.root_neg,M.index_rank h g,Dynkin.mult_neg,d.count]

omit [FiniteDimensional ℝ T] in
theorem scaled_norm (A : W ≃ₗᵢ[ℝ] F) (x : W) : ‖π • A x‖^2 = π^2*‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pi_pos,A.norm_map,mul_pow]

omit [Fintype ι] in
include g in
theorem matched_radius (i : ι) : ‖M.weight h (g.index i)‖^2 = π^2*‖(Q i).a‖^2 := by
  rw [← M.normalization,← scaled_norm A]
  rcases g.sign i with hi | hi
  · rw [hi]
  rw [hi,smul_neg,norm_neg]
end SymmetricPair
end
end PolarHeat
