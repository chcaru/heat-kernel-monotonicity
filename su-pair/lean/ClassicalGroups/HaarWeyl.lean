/-
Weyl integration for all continuous functions of the power sums,
obtained here from the matrix Casimir and angular Green identity.
-/
import ClassicalGroups.Ranges

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

open MeasureTheory

def image (Q : M.El) : box M.r :=
  ⟨sums M.r (coords (M.angles 1 Q)),_,coords_mem _,rfl⟩

theorem image_eq (Q : M.El) : (M.image Q).val = M.data Q := by
  simpa [image] using (M.data_eq 1 Q).symm

theorem image_cont : Continuous M.image := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def,M.image_eq]
  exact M.data_cont

def samplePoint {r} (u : Chamber r) : box r :=
  ⟨sums r (folded u),_,folded_mem _,rfl⟩

def onGroup (p : C(↥(box M.r),ℝ)) := ∫ Q, p (M.image Q) ∂probability M.T

def onCube (p : C(↥(box M.r),ℝ)) :=
  (∫ u, M.G.density u * delta (folded u)^2 * p (samplePoint u) ∂cubeMeasure M.r) / M.G.mass M.r

theorem onGroup_cont : Continuous M.onGroup := by
  simpa only [one_mul,onGroup] using! test_continuous (μ := probability M.T)
    M.image_cont (continuous_const (y := (1:ℝ)))

omit [FiniteDimensional ℂ E] in
theorem onCube_cont : Continuous M.onCube := by
  have hs : Continuous (samplePoint (r := M.r)) :=
    (sums_cont.comp folded_cont).subtype_mk _
  exact (test_continuous (μ := cubeMeasure M.r) hs
    (M.G.density_cont.mul ((delta_cont.comp folded_cont).pow 2))).div_const _

theorem integral_match (p : C(↥(box M.r),ℝ)) : M.onGroup p = M.onCube p := by
  have hs : IsClosed {p | M.onGroup p = M.onCube p} := isClosed_eq M.onGroup_cont M.onCube_cont
  have he : closure ((algebra M.r).range : Set C(↥(box M.r),ℝ)) ⊆ {p | M.onGroup p = M.onCube p} := by
    apply hs.closure_subset_iff.mpr
    rintro _ ⟨q,rfl⟩
    change M.onGroup (algebra M.r q) = M.onCube (algebra M.r q)
    simp only [onGroup,onCube,algebra_eval,samplePoint,image,mul_assoc]
    exact (M.match_polynomial q).mean
  rw [algebra_dense] at he
  exact he (Set.mem_univ p)

theorem haar_weyl {F : Coord M.r → ℝ} (hf : Continuous F) :
    (∫ Q, F (M.data Q) ∂probability M.T) = M.G.weyl (fun x : Coord M.r => F (sums M.r x)) := by
  have he := M.integral_match ⟨fun u => F u.val,hf.comp continuous_subtype_val⟩
  simpa only [onGroup,onCube,ContinuousMap.coe_mk,M.image_eq,weyl,sample,samplePoint,mul_assoc] using he
end Model

end Polar
end
end HeatKernel.ClassicalGroups
