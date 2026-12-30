/-
Every scalar matrix coefficient has an absolutely summable expansion with common rates.
-/
import PolarHeat.FiniteDiffusionBands

open Filter Module Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace Diffusion
variable {T : ℝ → H →L[ℝ] H} (d : Diffusion T) {s t a b : ℝ} {x y : H}
include d

omit [CompleteSpace H] in
theorem vanishes (hn : a ∉ bands T) (he : T 1 x = a • x) (ht : 0 < t) :
    T t x = 0 := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  have hi : a ≤ 0 := le_of_not_gt (fun ha => hn ⟨ha,x,hx,he⟩)
  have hp := d.positive one_pos x
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq] at hp
  have hz := hi.antisymm (nonneg_of_mul_nonneg_left hp (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hx)))
  rw [hz,zero_smul] at he
  exact d.null he ht

omit [CompleteSpace H] in
theorem rates (i : bands T) : 0 ≤ -log i.val := by
  obtain ⟨x,hx,he⟩ := i.property.2
  exact neg_nonneg.mpr (log_nonpos i.property.1.le (d.upper _ x hx he))

theorem scalar_series (u v : H) : ∃ c : bands T → ℝ, ∀ t : ℝ, 0 < t →
    HasSum (fun i => c i * exp (log i.val*t)) ⟪u,T t v⟫ := by
  obtain ⟨x,hx,he⟩ := d.decompose v
  refine ⟨fun i => ⟪u,x i.val⟫,?_⟩
  intro t ht
  have hs := (innerSL ℝ u).hasSum ((T t).hasSum hx)
  have hsub : Function.support (fun a => innerSL ℝ u (T t (x a))) ⊆ bands T := by
    intro a ha
    by_contra hn
    apply ha
    dsimp
    rw [d.vanishes hn (he a) ht,inner_zero_right]
  refine ((hasSum_subtype_iff_of_support_subset hsub).mpr hs).congr_fun ?_
  intro i
  symm
  change ⟪u,T t (x i.val)⟫ = ⟪u,x i.val⟫ * exp (log i.val * t)
  have hw : T 1 (x i.val) = exp (log i.val) • x i.val := by
    rw [exp_log i.property.1,he]
  rw [d.evolve hw ht,real_inner_smul_right,mul_comm]
end Diffusion
end
end PolarHeat
