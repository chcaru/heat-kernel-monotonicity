/-
Matrix data for SU(3), and the two smooth ambient functions.
-/
import ClassicalGroups.MatrixHessian
import MatrixHeat.Haar

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


scoped instance compact3 : CompactSpace (SU 3) := MatrixHeat.su_compact (by decide)

def embedded : MatrixData (SU 3) (MetricHeat.directions 3) where
  rep := Subtype.val
  inj := Subtype.val_injective
  cont := continuous_subtype_val
  one := rfl
  mul _ _ := rfl
  exp X hx := by
    have h := (show Tangent X from hx).path 1
    rw [one_smul] at h
    exact ⟨⟨_,h⟩,rfl⟩
  near := by
    filter_upwards [chart_step 1] with X h
    rintro ⟨P,hp⟩
    apply h.2.mp
    exact ⟨P,by rw [patch,show (1:SU 3).val = 1 from rfl,one_mul,hp]⟩

abbrev alg := ↥(MetricHeat.directions 3)

def realTrace : Mat 3 →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap

def K (t : ℝ) (M : Mat 3) := (MatrixHeat.field (by decide) t M).re

theorem K_smooth (ht : 0 < t) : ContDiff ℝ ∞ (K t) :=
  Complex.reCLM.contDiff.comp ((MatrixHeat.field_smooth (by decide) ht).restrict_scalars ℝ)

theorem K_value (ht : 0 < t) (P : SU 3) : K t P.val = density t P := by
  simp [K,MatrixHeat.field_value (show 0 < 3 by decide) ht]

theorem commutator (X Y : alg) :
    X.val * Y.val - Y.val * X.val ∈ MetricHeat.directions 3 := by
  have hx : Tangent X.val := X.property
  have hy : Tangent Y.val := Y.property
  exact ⟨by rw [star_sub,star_mul,star_mul,hx.1,hy.1,neg_mul_neg,neg_mul_neg,neg_sub],
    by rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]⟩
end
end HeatKernel.FirstFoot.Triangle
