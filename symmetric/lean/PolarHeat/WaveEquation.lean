/-
The trace of the spatial Hessian equals the time derivative when each rate is the squared frequency.
-/
import PolarHeat.SpectralSmooth

open MeasureTheory Filter Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Spectrum
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} (D : Spectrum E ι)


lemma time_step {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => D.profile s x) ((D.step (1,0)).profile t x) t := by
  have h := (D.joint.differentiableOn (by simp) (t,x) ht).differentiableAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)
  have hp := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t)
  rw [← D.joint_step (z := (t,x)) ht (1,0)]
  exact (h.hasFDerivAt.comp t hp).hasDerivAt

variable {κ : Type} [Fintype κ] (v : κ → E)
    (hv : ∀ w : E, ∑ j, ⟪w,v j⟫ ^ 2 = ‖w‖ ^ 2)
    (he : ∀ i, D.rate i = ‖D.freq i‖ ^ 2)
include hv he

lemma phase_identity (i : ι) :
    D.phase i (1,0) = ∑ j, D.phase i (0,v j) ^ 2 := by
  simp only [phase_apply,inner_zero_right,Complex.ofReal_zero,mul_zero,add_zero,zero_add,
    mul_one,mul_pow,Complex.I_sq,neg_one_mul,Finset.sum_neg_distrib,← Complex.ofReal_pow,
    ← Complex.ofReal_sum,he,hv,Complex.ofReal_neg]

lemma space_time {t : ℝ} (ht : 0 < t) (x : E) :
    (D.step (1,0)).traceAt (t,x) =
      ∑ j, ((D.step (0,v j)).step (0,v j)).traceAt (t,x) := by
  let A := fun j => (D.step (0,v j)).step (0,v j)
  have hs (j : κ) (_ : j ∈ Finset.univ) :
      Summable (fun i => (A j).term i (t,x)) := (A j).term_sum ht
  refine Eq.trans ?_ (Summable.tsum_finsetSum hs)
  apply tsum_congr
  intro i
  change D.coeff i * D.phase i (1,0) * Complex.exp (D.phase i (t,x)) =
    ∑ j, D.coeff i * D.phase i (0,v j) * D.phase i (0,v j) * Complex.exp (D.phase i (t,x))
  rw [D.phase_identity v hv he,Finset.mul_sum,Finset.sum_mul]
  simp only [sq,mul_assoc]

theorem heat_equation {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => D.profile s x) (∑ j, second (D.profile t) x (v j) (v j)) t := by
  have h := D.time_step ht x
  rw [profile,D.space_time v hv he ht,Complex.re_sum] at h
  simp_rw [D.mixed ht]
  exact h

end
end PolarHeat.Spectrum
