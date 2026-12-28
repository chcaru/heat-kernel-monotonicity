/-
Compact matrix group data and an ambient logarithm chart for translated tangent coordinates.
-/
import ClassicalGroups.IsotopyLemma
import MetricHeat.Logarithm

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set


variable {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : Submodule ℝ A}

open FirstFoot.MetricHeat

structure MatrixData (G : Type) [Group G] [TopologicalSpace G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (L : Submodule ℝ A) where
  rep : G → A
  inj : Function.Injective rep
  cont : Continuous rep
  one : rep 1 = 1
  mul : ∀ g h, rep (g*h) = rep g * rep h
  exp : ∀ X ∈ L, NormedSpace.exp X ∈ Set.range rep
  near : ∀ᶠ X in 𝓝 (0:A), NormedSpace.exp X ∈ Set.range rep → X ∈ L

namespace MatrixData

variable (D : MatrixData G L)

omit [FiniteDimensional ℝ A] in
@[simp] theorem left (g : G) : D.rep g⁻¹ * D.rep g = 1 := by rw [← D.mul,inv_mul_cancel,D.one]

omit [FiniteDimensional ℝ A] in
@[simp] theorem right (g : G) : D.rep g * D.rep g⁻¹ = 1 := by rw [← D.mul,mul_inv_cancel,D.one]

def retract (L : Submodule ℝ A) : A →L[ℝ] L :=
  (L.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.subtype_injective)).choose.toContinuousLinearMap

theorem retract_mem (X : A) (h : X ∈ L) : (retract L X : A) = X :=
  congrArg Subtype.val (DFunLike.congr_fun
    (L.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr L.subtype_injective)).choose_spec
    (⟨X,h⟩ : L))

theorem near_one :
    ∀ᶠ x in 𝓝 (1:A), ContDiffAt ℝ ∞ logarithm x ∧ NormedSpace.exp (logarithm x) = x ∧
      (x ∈ Set.range D.rep → logarithm x ∈ L) := by
  letI := FiniteDimensional.complete ℝ A
  have hf : ContDiffAt ℝ ω NormedSpace.exp (0:A) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt
  have h : ContDiffAt ℝ ω (logarithm : A → A) 1 := by
    have hd := hf.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ A)
      hasFDerivAt_exp_zero (by simp)
    rw [NormedSpace.exp_zero] at hd
    exact hd
  have ht := h.continuousAt.tendsto
  rw [FirstFoot.MetricHeat.log_one] at ht
  filter_upwards [h.eventually (by simp),exp_near_one,ht.eventually D.near] with x hs hx hm
  exact ⟨hs.of_le le_top,hx,fun he => hm (by rwa [hx])⟩

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
