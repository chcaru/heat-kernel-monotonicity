/-
In exponential coordinates the local critical set is precisely a linear subspace.
-/
import ClassicalGroups.CriticalLoci

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

open MetricHeat

local instance ratE : NormedAlgebra ℚ (Mat 3) := NormedAlgebra.restrictScalars ℚ ℂ _

def patch (P : SU 3) (X : Mat 3) := P.val * NormedSpace.exp X

theorem patch_zero (P : SU 3) : patch P 0 = P.val := by simp [patch]

theorem for_patch {F : SU 3 → Prop} (h : ∀ᶠ Q in 𝓝 P, F Q) :
    ∀ᶠ X in 𝓝 (0:Mat 3), ∀ Q : SU 3, Q.val = patch P X → F Q := by
  have he : ∀ᶠ M in 𝓝 P.val, ∀ Q : SU 3, Q.val = M → F Q := by
    rw [← eventually_comap]
    rwa [← nhds_induced]
  have hc : Continuous (patch P) := continuous_const.mul exp_smooth.continuous
  apply (show Tendsto (patch P) (𝓝 0) (𝓝 P.val) by
    simpa only [patch_zero] using hc.tendsto 0).eventually he

theorem exp_reverse (X : Mat 3) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

theorem square_patch (hp : P*P=1) :
    ∀ᶠ X in 𝓝 (0:Mat 3), patch P X * patch P X = 1 ↔ off P X := by
  have h : P.val * P.val = 1 := congrArg Subtype.val hp
  let f := fun X : Mat 3 => P.val * X * P.val
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have hh : Continuous f := by unfold f; fun_prop
    simpa [f] using hh.tendsto 0
  filter_upwards [hf.eventually log_near_zero,
    (show Tendsto (fun X : Mat 3 => -X) (𝓝 0) (𝓝 0) by
      simpa using continuous_neg.tendsto (0:Mat 3)).eventually log_near_zero] with X h1 h2
  have he : SemiconjBy P.val X (f X) := by
    change _ = (P.val * X * P.val) * P.val
    rw [mul_assoc,h,mul_one]
  have hf' : patch P X * patch P X = NormedSpace.exp (f X) * NormedSpace.exp X := by
    unfold patch
    rw [← mul_assoc,he.exp_right.eq,mul_assoc _ P.val P.val,h,mul_one]
  rw [hf']
  constructor
  · intro hv
    have ht : NormedSpace.exp (f X) = NormedSpace.exp (-X) := by
      calc
        _ = NormedSpace.exp (f X) * (NormedSpace.exp X * NormedSpace.exp (-X)) := by
          rw [exp_reverse,mul_one]
        _ = _ := by rw [← mul_assoc,hv,one_mul]
    rw [ht,h2] at h1
    rw [off,h1]
    unfold f
    rw [← mul_assoc,← mul_assoc,h,one_mul]
  intro ho
  have ha : f X = -X := by
    unfold f
    rw [mul_assoc,ho,← mul_assoc,h,one_mul]
  rw [ha,← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left,
    neg_add_cancel,NormedSpace.exp_zero]

theorem patch_critical (ht : 0 < t) (hp : stationary t P) :
    ∀ᶠ X in 𝓝 (0:Mat 3), Tangent X → ∀ Q : SU 3, Q.val = patch P X →
      (stationary t Q ↔ radical t P X) := by
  rcases (loci ht P).mp hp with h|h
  · filter_upwards [square_patch h,for_patch (close_square ht h)] with X hx hs
    intro hX Q he
    rw [hs Q he,square_radical ht h hX,← hx,← he]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  filter_upwards [for_patch (close_center ht h),log_near_zero] with X hs hx
  intro _ Q he
  rw [hs Q he,minimum_radical ht h]
  constructor
  · intro hh
    subst Q
    have h0 := congrArg (star P.val * ·) he
    simpa only [patch,← mul_assoc,left_unit,one_mul,MetricHeat.log_one,hx] using
      (congrArg logarithm h0.symm)
  intro hh
  subst X
  exact Subtype.ext (he.trans (patch_zero _))
end
end HeatKernel.FirstFoot.Triangle
