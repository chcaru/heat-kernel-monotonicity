/-
Resolve the compact time-one operator into eigenspaces. Its null space never contributes at positive times.
-/
import PolarHeat.DyadicEvolution
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter Module Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Diffusion
variable {T : ℝ → H →L[ℝ] H} (d : Diffusion T) {s t a b : ℝ} {x y : H}
include d

theorem decompose (x : H) : ∃ v : ℝ → H, HasSum v x ∧ ∀ a, T 1 (v a) = a • v a := by
  let V := fun a => End.eigenspace (T 1).toLinearMap a
  letI : ∀ a, CompleteSpace (V a) := fun a => by
    haveI := (T 1).isClosed_eigenspace a
    exact IsClosed.completeSpace_coe
  have h : (T 1).toLinearMap.IsSymmetric := d.symm 1 one_pos
  have hp : ⊤ ≤ (⨆ a, V a).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    have he : (⨆ a, V a)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot d.compact h
    simp [he]
  have e := IsHilbertSum.mkInternal V h.orthogonalFamily_eigenspaces hp
  let w := e.linearIsometryEquiv x
  refine ⟨fun a => w a,?_,fun a => End.mem_eigenspace_iff.mp (w a).property⟩
  have he := e.hasSum_linearIsometryEquiv_symm (e.linearIsometryEquiv x)
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  exact he

omit [CompleteSpace H] in
theorem null (he : T 1 x = 0) (ht : 0 < t) : T t x = 0 := by
  have aux (n : ℕ) : T ((1/2:ℝ)^n) x = 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      have hp : 0 < (1/2:ℝ)^(n+1) := by positivity
      rw [d.symm _ hp,← d.add _ hp _ hp,
        show (1/2:ℝ)^(n+1)+(1/2:ℝ)^(n+1) = (1/2:ℝ)^n by ring,ih,inner_zero_right]
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).eventually (gt_mem_nhds ht)).exists
  rw [← sub_add_cancel t ((1/2:ℝ)^n),d.add _ (sub_pos.mpr hn) _ (by positivity),aux,map_zero]
end Diffusion
end
end PolarHeat
