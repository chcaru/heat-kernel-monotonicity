/-
Conjugation preserves the infinitesimal subspace by the local exponential test.
-/
import ClassicalGroups.EmbeddedData

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set


variable {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : Submodule ℝ A}

open FirstFoot.MetricHeat

namespace MatrixData

variable (D : MatrixData G L)

def conjugate (g : G) := ContinuousLinearMap.mulLeftRight ℝ A (D.rep g) (D.rep g⁻¹)

omit [FiniteDimensional ℝ A] in
theorem conj_explicit (g : G) (X : A) :
    D.conjugate g X = D.rep g * X * D.rep g⁻¹ := rfl

omit [FiniteDimensional ℝ A] in
theorem conj_mem (g : G) {X : A} (h : X ∈ range D.rep) :
    D.conjugate g X ∈ range D.rep := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨g*x*g⁻¹,by rw [D.mul,D.mul]; rfl⟩

theorem conj_exp (g : G) (X : A) :
    NormedSpace.exp (D.conjugate g X) = D.conjugate g (NormedSpace.exp X) := by
  letI := FiniteDimensional.complete ℝ A
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact NormedSpace.exp_units_conj (⟨_,_,D.right g,D.left g⟩ : Aˣ) X

theorem conj_tangent (g : G) {X : A} (h : X ∈ L) : D.conjugate g X ∈ L := by
  have ht : Tendsto (fun t : ℝ => D.conjugate g (t • X)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousWithinAt
      (fun t : ℝ => D.conjugate g (t • X)) (Ioi 0) 0 by fun_prop).tendsto
  obtain ⟨t,he,ht⟩ := ((ht.eventually D.near).and self_mem_nhdsWithin).exists
  have hv : D.conjugate g (t • X) ∈ L := he (by
    rw [D.conj_exp]
    exact D.conj_mem g (D.exp _ (L.smul_mem t h)))
  have hx := L.smul_mem t⁻¹ hv
  rwa [map_smul,inv_smul_smul₀ (ne_of_gt (show 0 < t from ht))] at hx

variable [IsTopologicalGroup G]

def action : Rep G A where
  act := D.conjugate
  cont := ((ContinuousLinearMap.mulLeftRight ℝ A).continuous.comp D.cont).clm_apply
    (D.cont.comp continuous_inv)
  one X := by simp [conj_explicit,D.one]
  mul g h X := by simp only [conj_explicit,mul_inv_rev,D.mul,mul_assoc]

def induced (g : G) := (retract L).comp ((D.conjugate g).comp L.subtypeL)

omit [IsTopologicalGroup G] in
theorem induced_val (g : G) (X : L) : (D.induced g X : A) = D.conjugate g X :=
  retract_mem _ (D.conj_tangent g X.property)

def adjoint : Rep G L where
  act := D.induced
  cont := continuous_const.clm_comp (D.action.cont.clm_comp continuous_const)
  one X := Subtype.ext ((D.induced_val 1 X).trans (D.action.one _))
  mul g h X := by
    apply Subtype.ext
    simp only [induced_val]
    exact D.action.mul _ _ _

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
