/-
The square root of the metric determinant picks up the absolute Jacobian between Euclidean models.
-/
import PolarHeat.GeodesicSpray
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Module Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def entries (B : Form E) (a : ι → E) : Matrix ι ι ℝ := fun i j => B (a i) (a j)

omit [DecidableEq ι] in
lemma expand_entries (B : Form E) (a : Basis ι ℝ E) (u v : E) :
    B u v = ∑ i, (a.repr u) i * ∑ j, B (a i) (a j) * (a.repr v) j := by
  have h (i) : ∑ j, B (a i) (a j) * (a.repr v) j = B (a i) v := by
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg (B (a i)) (a.sum_repr v)
  simp only [h]
  simpa only [map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.flip_apply] using
    (congrArg (B.flip v) (a.sum_repr u)).symm

lemma matrix_pullback (B : Form E) (a : Basis ι ℝ E) (A : E →L[ℝ] E) :
    entries B (A ∘ a) = (LinearMap.toMatrix a a A.toLinearMap)ᵀ *
      (entries B a * LinearMap.toMatrix a a A.toLinearMap) := by
  ext i j
  simp only [entries,Function.comp_apply,Matrix.mul_apply,transpose_apply,
    LinearMap.toMatrix_apply]
  exact expand_entries B a _ _

lemma sqrt_det (B : Form E) (a : Basis ι ℝ E) (A : E →L[ℝ] E) :
    Real.sqrt (entries B (A ∘ a)).det = |A.det| * Real.sqrt (entries B a).det := by
  rw [matrix_pullback,det_mul,det_transpose,det_mul,LinearMap.det_toMatrix]
  change Real.sqrt (A.det * ((entries B a).det * A.det)) = _
  rw [show A.det * ((entries B a).det * A.det) = A.det ^ 2 * (entries B a).det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

end
end PolarHeat.Geometry

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open Module

def identify (d : finrank ℝ E = finrank ℝ F) : E ≃ₗᵢ[ℝ] F :=
  (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr d)

def relative (d : finrank ℝ E = finrank ℝ F) (A : E →L[ℝ] F) : E →L[ℝ] E :=
  (identify d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp A

theorem density_transform {G : Form E} {H : Form F}
    (d : finrank ℝ E = finrank ℝ F) (A : E →L[ℝ] F)
    (he : ∀ u v, H (A u) (A v) = G u v) :
    Real.sqrt (entries G (stdOrthonormalBasis ℝ E)).det =
    |(relative d A).det| * Real.sqrt (entries H (stdOrthonormalBasis ℝ F)).det := by
  let T := identify d
  let B := H.bilinearComp T.toContinuousLinearEquiv.toContinuousLinearMap
    T.toContinuousLinearEquiv.toContinuousLinearMap
  let a := (stdOrthonormalBasis ℝ E).toBasis
  have hm : entries G (stdOrthonormalBasis ℝ E) = entries B (relative d A ∘ a) := by
    ext i j
    change G (a i) (a j) = H (T (T.symm (A (a i)))) (T (T.symm (A (a j))))
    rw [T.apply_symm_apply,T.apply_symm_apply,he]
  have hn : entries B a = Matrix.reindex (finCongr d).symm (finCongr d).symm
      (entries H (stdOrthonormalBasis ℝ F)) := by
    ext i j
    change H (T (stdOrthonormalBasis ℝ E i)) (T (stdOrthonormalBasis ℝ E j)) = _
    simp only [T,identify,OrthonormalBasis.equiv_apply_basis]
    rfl
  rw [hm,sqrt_det,hn,Matrix.det_reindex_self]

end
end PolarHeat.Geometry
