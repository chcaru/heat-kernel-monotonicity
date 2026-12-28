/-
A compact domain for the power sums and density of polynomial
tests. The range may have singular boundary.
-/
import ClassicalGroups.PolynomialMeans

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open MeasureTheory

variable {r : ℕ}

def box (r : ℕ) := (sums r) '' (Set.Icc (0 : Coord r) 1)

instance box_compact (r : ℕ) : CompactSpace (↥(box r)) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.image sums_cont)

def var (i : Fin r) : C(↥(box r),ℝ) :=
  ⟨fun x => x.val i,(continuous_apply _).comp continuous_subtype_val⟩

def algebra (r : ℕ) : MvPolynomial (Fin r) ℝ →ₐ[ℝ] C(↥(box r),ℝ) :=
  MvPolynomial.aeval var

theorem algebra_dense (r : ℕ) :
    closure ((algebra r).range : Set C(↥(box r),ℝ)) = Set.univ := by
  rw [← Subalgebra.topologicalClosure_coe]
  suffices (algebra r).range.SeparatesPoints by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ this]
    rfl
  intro u v h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show u.val ≠ v.val from mt Subtype.ext h)
  have he : algebra r (MvPolynomial.X i) = var i := MvPolynomial.aeval_X ..
  exact ⟨_,⟨_,⟨_,he⟩,rfl⟩,hi⟩

theorem algebra_eval (p : MvPolynomial (Fin r) ℝ) (x : box r) :
    algebra r p x = MvPolynomial.eval x.val p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [algebra]
  | add p q ih jh => simp [ih,jh]
  | mul_X p i ih =>
    rw [map_mul,map_mul,ContinuousMap.mul_apply,ih,MvPolynomial.eval_X,
      show algebra r (MvPolynomial.X i) = var i from MvPolynomial.aeval_X ..]
    rfl

variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    [CompactSpace D] {μ : Measure D} [IsFiniteMeasure μ]

theorem test_continuous {a : D → box r} {w : D → ℝ} (ha : Continuous a) (hw : Continuous w) :
    Continuous (fun p : C(↥(box r),ℝ) => ∫ u, w u * p (a u) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine continuousAt_of_dominated (F := fun q : C(↥(box r),ℝ) => fun u => w u * q (a u))
    (bound := fun u => ‖w u‖ * (‖p‖+1)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun q => (hw.mul (q.continuous.comp ha)).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt (gt_mem_nhds
      (show ‖p‖ < ‖p‖ + 1 by linarith))] with q hq
    exact ae_of_all _ fun u => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((q.norm_coe_le_norm (a u)).trans (le_of_lt hq)) (norm_nonneg _)
  · exact (hw.norm.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact ae_of_all _ fun u => (continuous_const.mul (continuous_eval_const (a u))).continuousAt
end Polar
end
end HeatKernel.ClassicalGroups
