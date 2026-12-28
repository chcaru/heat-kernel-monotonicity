/-
Determinant integration on the compact folded torus. Expanding just
one determinant first keeps all product integrals separated.
-/
import ClassicalGroups.Angles

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

open MeasureTheory

abbrev Chamber (r : ℕ) := Fin r → Angle

def cubeMeasure (r : ℕ) := Measure.pi fun _ : Fin r => arcMeasure

instance (r : ℕ) : IsFiniteMeasure (cubeMeasure r) := by unfold cubeMeasure; infer_instance

instance (r : ℕ) : Measure.IsOpenPosMeasure (cubeMeasure r) := by unfold cubeMeasure; infer_instance

variable {r : ℕ}

theorem integrable_cube {f : Chamber r → ℝ} (h : Continuous f) : Integrable f (cubeMeasure r) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def wedge (f : Fin r → Angle → ℝ) (u : Chamber r) :=
  (Matrix.of fun i j => f i (u j)).det

theorem continuous_wedge {f : Fin r → Angle → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (wedge f) :=
  Continuous.matrix_det (continuous_matrix fun i j => (hf i).comp (continuous_apply j))

theorem wedge_prod {f g : Fin r → Angle → ℝ} (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) :
    (∫ u, wedge f u * (∏ j, g j (u j)) ∂cubeMeasure r) =
    (Matrix.of fun i j => ∫ v, f i v * g j v ∂arcMeasure).det := by
  simp only [wedge, Matrix.det_apply, Matrix.of_apply,Units.smul_def,zsmul_eq_mul,
    Finset.sum_mul,mul_assoc,← prod_mul_distrib]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]
    exact congrArg (_ * ·) (integral_fintype_prod_eq_prod (μ := fun _ : Fin r => arcMeasure)
      (fun i a => f (σ i) a * g i a))
  · intro σ _
    apply integrable_cube
    fun_prop

theorem andreief {f g : Fin r → Angle → ℝ} (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) :
    (∫ u, wedge f u * wedge g u ∂cubeMeasure r) =
    (r.factorial:ℝ) * (Matrix.of fun i j => ∫ v, f i v * g j v ∂arcMeasure).det := by
  let M := Matrix.of fun i j => ∫ v, f i v * g j v ∂arcMeasure
  have he (u : Chamber r) : wedge f u * wedge g u =
      ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (wedge f u * ∏ j, g (σ j) (u j)) := by
    rw [show wedge g u = _ from Matrix.det_apply (Matrix.of fun i j => g i (u j)),mul_sum]
    simp only [Matrix.of_apply,Units.smul_def,zsmul_eq_mul]
    exact sum_congr rfl fun σ _ => mul_left_comm ..
  simp_rw [he]
  rw [integral_finsetSum]
  · have hh (σ : Equiv.Perm (Fin r)) :
        (∫ u, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (wedge f u * ∏ j, g (σ j) (u j))
          ∂cubeMeasure r) = M.det := by
      rw [integral_const_mul,wedge_prod hf (fun j => hg (σ j))]
      change _ * (M.submatrix id σ).det = M.det
      rw [Matrix.det_permute']
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    simp_rw [hh]
    rw [sum_const, card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  · intro σ _
    have hw := continuous_wedge hf
    apply integrable_cube
    fun_prop
end
end HeatKernel.ClassicalGroups
