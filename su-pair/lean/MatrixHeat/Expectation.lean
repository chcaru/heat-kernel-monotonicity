/-
The heat expectation of a C² test may be differentiated with
the group generator acting on the test. Exponential tests satisfy
a scalar differential inequality.
-/
import MatrixHeat.TiltBound

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

def average (hn : 0 < n) (f : SU n → ℝ) (t : ℝ) := ∫ g, density t g * f g ∂haar hn

variable {f : SU n → ℝ}

theorem regular_rate (b : Fin n) (hf : Regular f) :
    Continuous (rate (canonical_frame b) f) := by
  obtain ⟨F,hf,he⟩ := hf
  change Continuous (fun g => rate (canonical_frame b) f g)
  simp only [rate,operator_lift (canonical_frame b) b hf he]
  exact Complex.continuous_re.comp ((laplace_cont b hf).comp continuous_subtype_val)

theorem average_deriv (hn : 0 < n) (b : Fin n) (hf : Regular f) (ht : 0 < t) :
    HasDerivAt (average hn f) (average hn (rate (canonical_frame b) f) t) t := by
  have hh := equation hn (canonical_frame b)
  unfold average
  rw [← regular_green hn (canonical_frame b) (hh.regular t ht) hf]
  have hy : Set.Icc (t/2) (t+1) ×ˢ (Set.univ : Set (SU n)) ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    fun p hp => ⟨(half_pos ht).trans_le hp.1.1,trivial⟩
  refine haar_deriv hn (f := fun s g => density s g * f g)
    (g := fun s g => rate (canonical_frame b) (density s) g * f g)
    (half_lt_self ht) (lt_add_one t) ?_ ?_ ?_
  · exact fun s hs => (density_cont hn ((half_pos ht).trans_le hs.1)).mul hf.cont
  · exact (hh.operator.mono hy).mul (hf.cont.comp continuous_snd).continuousOn
  · exact fun s hs g => (hh.heat _ ((half_pos ht).trans_le hs.1) g).mul_const _

theorem average_le (hn : 0 < n) (b : Fin n) (A : Mat n) (ht : 0 < t) :
    average hn (rate (canonical_frame b) (tiltTest A)) t ≤ growth A * average hn (tiltTest A) t := by
  have hf := tilt_regular A
  have hi := (density_cont hn ht).mul (regular_rate b hf)
  have hj := (density_cont hn ht).mul hf.cont
  unfold average
  rw [← integral_const_mul]
  refine integral_mono (haar_integrable hn hi) ((haar_integrable hn hj).const_mul _) ?_
  intro g
  simp only [mul_left_comm (growth A)]
  exact mul_le_mul_of_nonneg_left (tilt_bound b A g) (density_nonneg hn ht g)

end
end HeatKernel.FirstFoot.MatrixHeat
