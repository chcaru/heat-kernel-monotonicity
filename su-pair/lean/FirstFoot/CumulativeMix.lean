/-
A mixture of cumulative probabilities, as in the winding law.
-/
import FirstFoot.TailsOne

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

structure CumulativeMix (Y X : ℤ → ℝ) (p : IntegerLaw) (e : ℤ → ℝ) (η : ℝ)
    (d : ℤ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  cdf : ∀ j, HasSum (fun i => d i * vacancy Y (X i) j) (p.cdf j - η*e j)

namespace CumulativeMix

variable {Y X e d : ℤ → ℝ} {p : IntegerLaw} {η H T : ℝ} {m : ℕ}
  (h : CumulativeMix Y X p e η d)
  (hr : OrderedLift m T Y) (ht : 0 < T) (he : HasSum (fun j => stepOne j-e j) H)

include h hr ht he

theorem total : HasSum d (1-η) := by
  have hm := p.cdf_limit.sub ((tends_one he.summable).const_mul η)
  rw [mul_one] at hm
  have hu (i : ℤ) : Tendsto (fun j => d i*vacancy Y (X i) j) atTop (𝓝 (d i)) := by
    simpa only [mul_one] using (vacancy_limit hr ht (X i)).const_mul (d i)
  have hs : Summable d := by
    refine summable_of_sum_le (c := 1-η) h.nonneg fun s => ?_
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum s fun i _ => hu i) hm fun j => ?_
    rw [← (h.cdf j).tsum_eq]
    exact (h.cdf j).summable.sum_le_tsum s
      (fun i _ => mul_nonneg (h.nonneg i) (vacancy_bounds _ _ _).1.le)
  have hb (j i : ℤ) : ‖d i * vacancy Y (X i) j‖ ≤ d i := by
    have hv := vacancy_bounds Y (X i) j
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.nonneg _) hv.1.le)]
    exact mul_le_of_le_one_right (h.nonneg _) hv.2
  have ha := tendsto_tsum_of_dominated_convergence hs hu (Eventually.of_forall hb)
  have hv := tendsto_nhds_unique (ha.congr fun j => (h.cdf j).tsum_eq) hm
  rw [← hv]
  exact hs.hasSum

theorem columns (j : ℤ) :
    HasSum (fun i => d i * tiltTerm Y (X i) j)
      ((stepOne j-p.cdf j) - η*(stepOne j-e j)) := by
  have ha := ((h.total hr ht he).mul_right (stepOne j)).sub (h.cdf j)
  rw [show (stepOne j-p.cdf j) - η*(stepOne j-e j) =
    (1-η)*stepOne j - (p.cdf j-η*e j) by ring]
  refine ha.congr_fun fun i => ?_
  rw [← vacancy_eq,mul_sub]

theorem weighted :
    HasSum (fun i => d i * ((hr.tilt ht (X i)).mean-1)) (p.mean-1-η*H) := by
  let f := fun z : ℤ × ℤ => d z.2 * tiltTerm Y (X z.2) z.1
  let m := fun j => (stepOne j-p.cdf j) - η*(stepOne j-e j)
  have hm : HasSum m (p.mean-1-η*H) := p.tails_one.sub (he.mul_left η)
  have hj (j : ℤ) : HasSum (fun i => f (j,i)) (m j) := h.columns hr ht he j
  have ha (j : ℤ) : HasSum (fun i => |f (j,i)|) |m j| := by
    rcases lt_or_ge 0 j with hj'|hj'
    · have hn (i : ℤ) : 0 ≤ f (j,i) := by
        unfold f
        rw [tilt_pos hj']
        exact mul_nonneg (h.nonneg i) (by positivity)
      rw [abs_of_nonneg ((hj j).nonneg hn)]
      exact (hj j).congr_fun fun i => (abs_of_nonneg (hn i))
    have hn (i : ℤ) : f (j,i) ≤ 0 := by
      unfold f
      rw [tilt_neg hj']
      exact mul_nonpos_of_nonneg_of_nonpos (h.nonneg i) (by exact neg_nonpos.mpr (by positivity))
    rw [abs_of_nonpos ((hj j).nonpos hn)]
    exact (hj j).neg.congr_fun fun i => (abs_of_nonpos (hn i))
  have hs : Summable f := by
    refine summable_abs_iff.mp ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun j => (ha j).summable, ?_⟩)
    exact hm.summable.abs.congr fun j => (ha j).tsum_eq.symm
  have htot : HasSum f (p.mean-1-η*H) := by
    rw [← hm.tsum_eq, ← show ∑' z, f z = ∑' j, m j by
      rw [hs.tsum_prod]
      exact tsum_congr fun j => (hj j).tsum_eq]
    exact hs.hasSum
  refine ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr htot).prod_fiberwise fun i => ?_
  exact (hr.tilt_mean ht (X i)).mul_left (d i)

end CumulativeMix

end
end HeatKernel.FirstFoot
