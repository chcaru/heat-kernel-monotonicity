/-
Local model for the homogeneous incident density. Tangential translations preserve it, inward translations increase it.
-/
import PolarHeat.UniformMotion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {S : ι → Factor V} {f g : V → ℝ} {v y d : V} {u c : ℝ}

open MeasureTheory

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {P : Patch V X} {W : V → ℝ} {ρ : ℝ}


def Supported (ρ : ℝ) (f : V → ℝ) := ∀ y, ρ ≤ ‖y‖ → f y = 0

structure ConeMeasure (P : Patch V X) (μ : Measure V) (W : V → ℝ) (ρ : ℝ) : Prop where
  radius : 0 < ρ
  continuous : Continuous W
  scale : ∀ a : ℝ, 0 < a → ∀ y : V,
    W (a • y) = a ^ (P.dim - (Module.finrank ℝ V:ℝ)) * W y
  invariant : ∀ a : ℝ, ∀ y : V, W (y - a • P.d) = W y
  monotone : ∀ a : ℝ, 0 ≤ a → ∀ y : V, W y ≤ W (y - a • P.q)
  integral : ∀ (f : V → ℝ) (hf : Continuous f), Supported (2*ρ) f →
    P.E.val (P.restrictTo f hf) = ∫ y,W y * f y ∂μ

def Extension (P : Patch V X) (ρ : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∃ f : V → ℝ, ContDiff ℝ ∞ f ∧ Supported ρ f ∧ (∀ y, 0 ≤ f y) ∧
    (∀ x, P.Y r x = f (P.y x)) ∧ ∀ x v, D v f (P.y x) = ⟪v,P.grad r x⟫

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma Supported.translate (h : Supported ρ f) {u : V} (hu : ‖u‖ ≤ ρ) :
    Supported (2*ρ) (fun x => f (x+u)) := by
  intro x hx
  exact h _ (by linarith [norm_sub_le (x+u) u,show ‖x+u-u‖ = ‖x‖ by rw [add_sub_cancel_right]])

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
lemma Supported.scale (h : Supported ρ f) {a : ℝ} (ha : 1/2 ≤ a) :
    Supported (2*ρ) (fun x => f (a • x)) := by
  intro x hx
  refine h _ ?_
  rw [norm_smul,Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg x]

lemma Supported.integrable (h : Supported ρ f) (hf : Continuous f) (hW : Continuous W) :
    Integrable (fun x => W x * f x) μ := by
  refine (hW.mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) ρ) ?_)
  intro x hx
  simp only [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun e => hx (by simp [h x e.le])
end
end PolarHeat.Face
