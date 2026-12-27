/-
The trace polynomial and every nonnegative integer power have the
required two initial derivative signs.
-/
import SmallRanks.Trace
import SmallRanks.Even

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {full : Bool} {F : ℝ → ℝ → ℝ}

theorem Starter.pow (hf : Starter full F) (hp : ∀ x y, 0 ≤ F x y) (k : ℕ) :
    Starter full (fun x y => F x y ^ k) := by
  refine ⟨fun x y => congrArg (· ^ k) (hf.1 x y),?_⟩
  intro x y h
  obtain ⟨a,b,ha,hb,h1,h2⟩ := hf.2 x y h
  have hx : 0 ≤ k * F x y ^ (k-1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp x y) _)
  exact ⟨_,_,ha.pow k,hb.pow k,mul_nonpos_of_nonneg_of_nonpos hx h1,
    mul_nonpos_of_nonneg_of_nonpos hx h2⟩

theorem cell.sx {x y : ℝ} (h : cell full x y) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1,h.2.1]) h.2.2.1

theorem pair_starter : Starter false (fun x y => bump (pair_reduction.group x y)) := by
  simp only [pair_trace]
  refine ⟨fun _ _ => rfl,fun x y h => ⟨_,_,((hasDerivAt_cos x).const_mul 2).const_add 2,
    hasDerivAt_const y _,?_,le_rfl⟩⟩
  linarith [h.sx]

theorem triple_starter : Starter true (fun x y => bump (triple_reduction.group x y)) := by
  simp only [triple_trace]
  refine ⟨fun x y => by simp,?_⟩
  intro x y h
  have hx := ((((hasDerivAt_cos x).const_mul 2).mul_const (cos y)).const_add 3).add_const
    (cos (2*y))
  have hc := triangle_cos h
  have hy : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2.1,h.2.2.1,h.1])
  refine ⟨_,_,hx,vertical x y,?_,?_⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h.sx]) (by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [neg_one_le_cos x])

end
end HeatKernel.FirstFoot.SmallRanks
