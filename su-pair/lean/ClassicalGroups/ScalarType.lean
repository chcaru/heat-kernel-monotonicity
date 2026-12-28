/-
A time-derivative sign at any central element gives a strict spatial extremum in the full group topology.
-/
import ClassicalGroups.SecondTest

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

open Geometric MetricHeat

theorem patch_test (hn : 0 < n) (ht : 0 < t) (g : SU n) (c : ℝ)
    (hd : ∀ v : Mat n, Tangent v → fderiv ℝ (space hn t g) 0 v = 0)
    (hp : ∀ v : Mat n, Tangent v → v ≠ 0 → 0 < c * second (space hn t g) 0 v v) :
    ∀ᶠ y in 𝓝[≠] g, c * density t g < c * density t y := by
  obtain ⟨d,B,h⟩ := axes_exist n
  have ha := second_test (directions n) (space_smooth hn ht g) c hd hp
  let X := fun y : SU n => mix B (localCoord B g y.val)
  have hx : Tendsto X (𝓝[≠] g) (𝓝 (0:Mat n)) := by
    have hc : ContinuousAt X g := (mix B).continuous.continuousAt.comp
      ((localCoord_smooth B g).continuousAt.comp continuous_subtype_val.continuousAt)
    have he : X g = 0 := by simp [X,localCoord_center]
    simpa only [he] using hc.continuousWithinAt (s := {g}ᶜ) |>.tendsto
  filter_upwards [hx.eventually ha,mem_nhdsWithin_of_mem_nhds (h.write_coord g),
    self_mem_nhdsWithin] with y hy he hn'
  have hv : g.val * NormedSpace.exp (X y) = y.val :=
    (h.patch_val g _).symm.trans (congrArg Subtype.val he)
  have hne : X y ≠ 0 := fun hz => by
    rw [hz,NormedSpace.exp_zero,mul_one] at hv
    exact hn' (Subtype.ext hv.symm)
  have hh := hy (h.mix_tangent _) hne
  rw [space_zero hn ht,space,hv,MatrixHeat.field_value hn ht,Complex.ofReal_re] at hh
  exact hh

theorem signed_type (hn : 2 ≤ n) (b : Fin n) (j : ℤ) (ht : 0 < t)
    {c : ℝ} (hd : 0 < c * deriv (fun r => density r (scalar b j)) t) :
    ∀ᶠ y in 𝓝[≠] (scalar b j), c * density t (scalar b j) < c * density t y := by
  refine patch_test (Fin.pos b) ht _ c (fun _ => scalar_first b j ht) ?_
  intro X hx hne
  rw [scalar_hessian hn b j ht hx,← mul_assoc,← mul_div_assoc,pairing_self hx]
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (div_pos hd (by nlinarith))
    ((speedSq_nonneg _).lt_of_ne fun h => hne (speed_zero h.symm))

theorem strict_min (hn : 2 ≤ n) (b : Fin n) (j : ℤ) (ht : 0 < t)
    (hd : 0 < deriv (fun r => density r (scalar b j)) t) :
    ∀ᶠ y in 𝓝[≠] (scalar b j), density t (scalar b j) < density t y := by
  simpa only [one_mul] using signed_type hn b j ht (c := 1) (by simpa)

theorem strict_max (hn : 2 ≤ n) (b : Fin n) (j : ℤ) (ht : 0 < t)
    (hd : deriv (fun r => density r (scalar b j)) t < 0) :
    ∀ᶠ y in 𝓝[≠] (scalar b j), density t y < density t (scalar b j) := by
  simpa only [neg_one_mul,neg_lt_neg_iff] using signed_type hn b j ht (c := -1) (by simpa)
end
end HeatKernel.FirstFoot.Transitions
