/-
Variation in the cosine parameter. The first derivative of the
periodization is the negative of the periodized square. A comparison
of the square differences will also control second derivatives of ratios.
-/
import FirstFoot.CircleComparison
import Mathlib.Analysis.Calculus.SmoothSeries

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {T c x y : ℝ}

theorem Valid.parameter (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    HasDerivAt (fun q => K T q x) (-W T c x) c := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc.1
  have hb' : Valid b := ⟨hb,hbc.le.trans hc.2⟩
  have he (v q : ℝ) (hq : b < q) : 0 < cosh v+q := by
    linarith only [hb'.denom v,hq]
  have hd (v q : ℝ) (hq : b < q) :
      HasDerivAt (fun z => k z v) (-(k q v ^ 2)) q := by
    have h := ((hasDerivAt_id' q).const_add (cosh v)).inv (he v q hq).ne'
    simpa only [k,one_div,inv_pow,neg_div] using! h
  have hu (v q : ℝ) (hq : b < q) : ‖-(k q v ^ 2)‖ ≤ k b v ^ 2 := by
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (one_div_pos.mpr (he v q hq)).le
      (one_div_le_one_div_of_le (hb'.denom v) (by linarith)) 2
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun (j : ℤ) q => k q (x+j*(2*T)))
    (g' := fun j q => -(k q (x+j*(2*T)) ^ 2))
    (hb'.square_series ht x).summable (isOpen_Ioi (a := b)) isPreconnected_Ioi
    (fun _ _ hq => hd _ _ hq) (fun _ _ hq => hu _ _ hq)
    (mem_Ioi.mpr hbc) (hc.series ht x) (mem_Ioi.mpr hbc)
  rw [tsum_neg] at h
  exact h

end
end HeatKernel.FirstFoot.Circle
