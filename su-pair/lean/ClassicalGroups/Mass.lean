/-
Haar mass and the expected squared chordal distance to the pole.
The factor four converts the Jacobi deficit to the matrix chord.
-/
import ClassicalGroups.HaarWeyl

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

variable {t : ℝ}

def penalty (y : Coord M.r) := 4 * ((M.r:ℝ) - y 0)

theorem chord_sq (P Q : M.El) :
    M.chord P Q ^ 2 = 4 * loss (coords (M.angles P Q)) := by
  rw [chord,sq_sqrt (by positivity),loss,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [span_sq]
  simp only [coords,Function.comp_apply,point]
  ring

omit [FiniteDimensional ℂ E] in
theorem penalty_eq (x : Coord M.r) : M.penalty (sums M.r x) = 4 * loss x := by
  simp [penalty,sums,pS,loss,sum_sub_distrib]

theorem penalty_data (P Q : M.El) : M.penalty (M.data (P⁻¹ * Q)) = M.chord P Q^2 := by
  rw [M.data_eq,M.penalty_eq,M.chord_sq]

theorem continuous_penalty (P : M.El) : Continuous (fun Q => M.chord P Q^2) := by
  simp_rw [← M.penalty_data]
  exact (show Continuous M.penalty by unfold penalty;fun_prop).comp
    (M.data_cont.comp (continuous_const.mul continuous_id))

theorem distribution (ht : 0 < t) (P : M.El) {F : Coord M.r → ℝ} (hf : Continuous F) :
    (∫ Q, M.heat t P Q * F (M.data (P⁻¹ * Q)) ∂probability M.T) =
      M.G.expected t (fun x : Coord M.r => F (sums M.r x)) := by
  have hg : Continuous (lifted (r := M.r) M.G t) :=
    continuous_const.mul ((collect_smooth (r := M.r)).continuous.comp (array_smooth M.G ht).continuous)
  simp_rw [M.heat_lift ht]
  rw [integral_mul_left_eq_self (μ := probability M.T)
    (fun U => lifted M.G t (M.data U) * F (M.data U)) P⁻¹,
    M.haar_weyl (hg.fun_mul hf)]
  simp only [lifted_eq _ ht,expected]

theorem mass (ht : 0 < t) (P : M.El) : (∫ Q, M.heat t P Q ∂probability M.T) = 1 := by
  simpa only [mul_one,M.G.expected_one M.r ht] using
    M.distribution ht P (continuous_const (y := (1:ℝ)))

theorem concentrates (P : M.El) :
    Tendsto (fun t => ∫ Q, M.heat t P Q * M.chord P Q^2 ∂probability M.T) (𝓝[>] 0) (𝓝 0) := by
  have hh := (M.G.loss_limit M.r).const_mul 4
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp_rw [← M.penalty_data]
  rw [M.distribution ht P (show Continuous M.penalty by unfold penalty;fun_prop)]
  simp only [M.penalty_eq,expected_mul]
end Model

end Polar
end
end HeatKernel.ClassicalGroups
