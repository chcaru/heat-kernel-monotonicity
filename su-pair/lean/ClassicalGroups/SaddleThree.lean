/-
Both signs occur arbitrarily near every point of the middle conjugacy class.
-/
import ClassicalGroups.CornerHessians

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open Geometric
open Transitions (space_ray)

variable {P : SU 3}

theorem saddle_lines (ht : 0 < t) (hor : orbit P P0) (a b : ℝ) :
    ∃ f : ℝ → SU 3, Tendsto f (𝓝 0) (𝓝 P) ∧
      ∀ r, density t (f r) = heat t (π+r*a) (0+r*b) := by
  obtain ⟨U,hU⟩ := hor
  let X := generator (triple a b)
  have hx : Tangent X := ⟨skew _,traceless.mpr (triple_zero _ _)⟩
  let Y := U.val * X * star U.val
  have hy : Tangent Y := tangent_conj U hx
  let f := fun r => P * ray Y hy.path r
  have h0 : f 0 = P := by
    apply Subtype.ext
    change P.val * NormedSpace.exp ((0:ℝ) • Y) = _
    rw [zero_smul,NormedSpace.exp_zero,mul_one]
  have hc : Continuous f := by
    apply continuous_induced_rng.mpr
    change Continuous (fun r : ℝ => P.val * NormedSpace.exp (r • Y))
    exact continuous_const.mul (MetricHeat.exp_smooth.continuous.comp (continuous_id.smul
      continuous_const))
  refine ⟨f,h0 ▸ hc.tendsto 0,fun r => ?_⟩
  rw [show f r = _ from rfl,← space_ray (by decide) ht P hy,space_transfer U hU,on_line ht]

theorem saddle (ht : 0 < t) (hor : orbit P P0) :
    stationary t P ∧ ¬IsLocalMin (density t) P ∧ ¬IsLocalMax (density t) P := by
  have hp : density t P = heat t π 0 := hor.value ht
  refine ⟨(critical ht P).mpr (.inr (.inr hor)),?_,?_⟩
  · intro h
    obtain ⟨f,hf,he⟩ := saddle_lines ht hor 0 1
    have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), density t P ≤ density t (f r) :=
      (hf.mono_left nhdsWithin_le_nhds).eventually h
    obtain ⟨r,hr,h2,h3⟩ := (h1.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : (0:ℝ) < π/3))))).exists
    change 0 < r at h2
    change r < π/3 at h3
    rw [he,hp,mul_zero,add_zero,mul_one,zero_add] at hr
    exact (along_y ht (le_refl π) ⟨le_rfl,by positivity⟩ ⟨h2.le,h3.le⟩ h2).not_ge hr
  · intro h
    obtain ⟨f,hf,he⟩ := saddle_lines ht hor (-1) 0
    have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), density t (f r) ≤ density t P :=
      (hf.mono_left nhdsWithin_le_nhds).eventually h
    obtain ⟨r,hr,h2,h3⟩ := (h1.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)))).exists
    change 0 < r at h2
    change r < π at h3
    rw [he,hp,mul_zero,add_zero,mul_neg_one] at hr
    exact (along_x ht (y:=0) le_rfl (a := π + -r) ⟨by linarith,by linarith⟩
      ⟨by linarith,le_rfl⟩ (by linarith)).not_ge hr
end
end HeatKernel.FirstFoot.Triangle
