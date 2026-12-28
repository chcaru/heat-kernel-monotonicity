/-
Equivariant averaging while retaining pointwise affine equations.
-/
import ClassicalGroups.TensorAction
import Mathlib.MeasureTheory.Measure.Haar.Basic

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]

open MeasureTheory

theorem average_selection (a : Rep G E) (b : Rep G V)
    {L : E → V} (hs : ContDiff ℝ ∞ L)
    {K : Set E} (A : E → V →L[ℝ] W) (f : E → W)
    (h : ∀ g x, x ∈ K → A x (b.act g (L (a.act g⁻¹ x))) = f x) :
    ∃ M : E → V, ContDiff ℝ ∞ M ∧ (∀ x ∈ K, A x (M x) = f x) ∧
      ∀ g x, M (a.act g x) = b.act g (M x) := by
  letI := FiniteDimensional.complete ℝ V
  letI := FiniteDimensional.complete ℝ W
  letI := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let U : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure U
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := U)⟩
  let F := fun (x : E) g => b.act g (L (a.act g⁻¹ x))
  have ha : Continuous (fun g => a.act g⁻¹) := a.cont.comp continuous_inv
  have hi (x) : Integrable (F x) μ := av_integrable μ ha b.cont hs.continuous x
  refine ⟨fun x => ∫ g, F x g ∂μ,average_smooth μ ha b.cont hs,?_,?_⟩
  · intro x hx
    rw [← (A x).integral_comp_comm (hi x)]
    simp only [F,h _ _ hx,integral_const,probReal_univ,one_smul]
  · intro g x
    dsimp only
    rw [← (b.act g).integral_comp_comm (hi x),
      ← integral_mul_left_eq_self (μ := μ) (F (a.act g x)) g]
    apply integral_congr_ae
    exact ae_of_all _ fun j => by simp only [F,mul_inv_rev,a.mul,b.mul,a.inv]
end
end HeatKernel.ClassicalGroups.Matching
