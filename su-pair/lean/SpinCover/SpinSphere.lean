/-
Compactness of the unit sphere makes the positive Hessian test uniform in direction.
-/
import SpinCover.SpinLocal

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem continuous_square {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] W) : Continuous (fun X => B X X) := by
  let C : E →ₗ[ℝ] (E →L[ℝ] W) := LinearMap.toContinuousLinearMap.toLinearMap.comp B
  exact C.continuous_of_finiteDimensional.clm_apply continuous_id

theorem Jets.direction (J : Jets f) :
    Continuous (fun X : Tangent n => field X (field X f)) := by
  simp only [← J.two]
  exact continuous_square (E:=Tangent n) (W:=Space n) J.second

theorem Jets.sphere (J : Jets f) (hp : ∀ X : Tangent n, X ≠ 0 → 0 < field X (field X f) g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0:ℝ) δ, ∀ X : Tangent n, ‖X‖ = 1 →
      0 < field X (field X f) (g * move X t) := by
  let F (p : ℝ × Tangent n) := field p.2 (field p.2 f) (g * move p.2 p.1)
  have h : Continuous F :=
    (J.direction.comp continuous_snd).eval (continuous_const.mul joint_move)
  let S := Metric.sphere (0 : Tangent n) 1
  have hs : ∀ᶠ p in (𝓝 (0:ℝ)) ×ˢ 𝓝ˢ S, 0 < F p := by
    refine (isCompact_sphere (0 : Tangent n) 1).mem_prod_nhdsSet_of_forall ?_
    intro X hx
    rw [← nhds_prod_eq]
    apply (h.tendsto (0,X)).eventually
    apply lt_mem_nhds
    simp only [F,move_zero,mul_one]
    exact hp X (by intro e;simp [e] at hx)
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ X, ‖X‖ = 1 → 0 < F (r,X) :=
    (hs.curry.filter_mono nhdsWithin_le_nhds).mono fun _ hr X hx =>
      hr.self_of_nhdsSet _ (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp hh
end
end HeatKernel.Spin
