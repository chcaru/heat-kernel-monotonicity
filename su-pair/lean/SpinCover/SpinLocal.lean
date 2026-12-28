/-
Lift exponential coordinates from the orthogonal group to a neighborhood of either sheet.
-/
import SpinCover.SpinHessian
import ClassicalGroups.PolarEmbedding

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem joint_move : Continuous (fun p : ℝ × Tangent n => move p.2 p.1) := by
  letI : NormedAlgebra ℚ (Op (AlgebraSpace n)) := NormedAlgebra.restrictScalars ℚ ℝ _
  apply blade_topology.isInducing.continuous_iff.mpr
  apply rep_embedding.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,blade_move,rep_ray]
  exact NormedSpace.exp_continuous.comp
    (continuous_fst.smul ((velocity (n:=n)).continuous_of_finiteDimensional.comp continuous_snd))

theorem move_rescale (X : Tangent n) (s : ℝ) : move (s • X) 1 = move X s := by
  apply blade_inj
  apply rep_injective
  rw [blade_move,blade_move,rep_ray,rep_ray,map_smul,one_smul]

theorem stationary_move (s : ℝ) : move (0:Tangent n) s = 1 := by
  apply blade_inj
  apply rep_injective
  rw [blade_move,rep_ray,map_zero,smul_zero,NormedSpace.exp_zero,map_one,rep_one]

theorem patch (hn : 0 < n) (he : Even n) (g : GroupEl n) :
    ∃ U : GroupEl n → Tangent n, U g = 0 ∧ ContinuousAt U g ∧
      ∀ᶠ x in 𝓝 g, g * move (U x) 1 = x := by
  obtain ⟨u,hu,h⟩ := (embedded (realForm n)).exp_patch _ (Set.mem_range_self (cover g))
  let U (x : GroupEl n) := u (rep (cover x))
  have hc : ContinuousAt U g := (h.self_of_nhds.1.continuousAt).comp (x:=g)
    (f:=fun y => rep (cover y))     (rep_continuous.comp cover_cont).continuousAt
  have hv : ContinuousAt (fun x => g * move (U x) 1) g :=
    continuousAt_const.mul ((joint_move (n:=n)).continuousAt.comp (x:=g) (f:=fun y => ((1:ℝ),U y))
      (continuousAt_const.prodMk_nhds hc))
  have ht := (hv.mul continuousAt_id.inv).tendsto
  have hg : U g = 0 := hu
  change Tendsto (fun x => g * move (U x) 1 * x⁻¹) _ (𝓝 (g * move (U g) 1 * g⁻¹)) at ht
  rw [hg,stationary_move,mul_one,mul_inv_cancel] at ht
  obtain ⟨z,hz⟩ := has_deck hn
  refine ⟨U,hg,hc,?_⟩
  filter_upwards [ht.eventually_ne hz.ne.symm,((rep_continuous.comp cover_cont).tendsto g).eventually h]
    with x hne hx
  have heq : cover (g * move (U x) 1) = cover x := by
    apply rep_injective
    rw [map_mul,cover_move,rep_mul,rep_ray,one_smul]
    exact hx.2 (Set.mem_range_self (cover x))
  exact ((sheets he hz _ _).mp heq).resolve_right (fun e => hne (mul_inv_eq_iff_eq_mul.mpr e))
end
end HeatKernel.Spin
