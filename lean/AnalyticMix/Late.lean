/-
Complex bounds at exactly the first spectral rate. Use the scaled
difference to the identity and then restore its centered value.
-/
import AnalyticMix.Limit
import CommonRay.Measure

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open Metric MetricHeat MeasureTheory CommonRay

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {r t : ℝ} {ν : Measure ℝ}

def atTime (t : ℝ) := index (le_max_left (1:ℝ) t)

theorem atTime_joint : Continuous atTime :=
  (Real.continuous_exp.comp (continuous_const.sub
    (continuous_const.max continuous_id))).subtype_mk _

def ratio (n : ℕ) (t : ℝ) := fast n t / CommonRay.factor n 1 0

theorem ratio_pos (n : ℕ) (t : ℝ) : 0 < ratio n t :=
  div_pos (exp_pos _) (CommonRay.factor_pos _ _ _)

theorem ratio_identity (n : ℕ) (t : ℝ) : ratio n t * CommonRay.factor n 1 t = 1 := by
  rw [ratio,div_mul_eq_mul_div,div_eq_iff (CommonRay.factor_pos _ _ _).ne',one_mul,
    fast,CommonRay.factor,CommonRay.factor,← mul_assoc,← exp_add]
  ring_nf

def late (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) (t : ℝ) (z : Plane d) :=
  (ratio n t:ℂ) * anchored hn X g (atTime t) z + ((density t (1:SU n) - 1:ℝ):ℂ)

theorem late_real (hn : 2 ≤ n) (h : Axes X) (g : SU n) (ht : 1 ≤ t) (x : Params d) :
    (late (by omega : 0 < n) X g t (embed d x)).re = density t (h.patch g x) - 1 := by
  have hq : atTime t = index ht := by
    apply Subtype.ext
    simp only [atTime,index,max_eq_right ht]
  have he := group_difference hn zero_lt_one ht (h.patch g x)
  dsimp only [groupValue] at he
  rw [show (1:SU n).val = (1:Mat n) by rfl] at he
  rw [late,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,anchored,patch_real h,hq,Complex.sub_re,
    anchor,anchor,he,← mul_assoc,ratio_identity,one_mul]
  ring

theorem late_smooth (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) (t : ℝ) :
    ContDiff ℂ ∞ (late hn X g t) :=
  (contDiff_const.mul (((anchor_smooth hn (atTime t)).comp (patch_smooth X g)).sub
    contDiff_const)).add contDiff_const

theorem scaled_joint (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) :
    Continuous (fun p : ℝ × Plane d =>
      (ratio n p.1:ℂ) * anchored hn X g (atTime p.1) p.2) := by
  have hr : Continuous (ratio n) :=
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).div_const _
  have hc := (anchored_joint hn X g).comp
    (f := fun p : ℝ × Plane d => (atTime p.1,p.2))
    ((atTime_joint.comp continuous_fst).prodMk continuous_snd)
  exact (Complex.continuous_ofReal.comp (hr.comp continuous_fst)).mul hc

theorem scalar_joint (hn : 2 ≤ n) (d : ℕ) :
    ContinuousOn (fun p : ℝ × Plane d => ((density p.1 (1:SU n) - 1:ℝ):ℂ))
      (Set.Ici 1 ×ˢ Set.univ) := by
  have he : ContinuousOn (fun p : ℝ × Plane d => density p.1 (1:SU n))
      (Set.Ici 1 ×ˢ Set.univ) :=
    (kernel_bounds hn).joint.comp
      (f := fun p : ℝ × Plane d => (p.1,(1:SU n)))
      (continuous_fst.prodMk continuous_const).continuousOn
      (fun p hz => ⟨show 0 < p.1 from (zero_lt_one : (0:ℝ) < 1).trans_le hz.1,Set.mem_univ _⟩)
  exact Complex.continuous_ofReal.comp_continuousOn (he.sub continuousOn_const)

theorem late_joint (hn : 2 ≤ n) (X : Fin d → Mat n) (g : SU n) :
    ContinuousOn (Function.uncurry (late (by omega : 0 < n) X g)) (Set.Ici 1 ×ˢ Set.univ) :=
  (scaled_joint (by omega : 0 < n) X g).continuousOn.add (scalar_joint hn d)

theorem late_control (hn : 2 ≤ n) (X : Fin d → Mat n) (g : SU n) :
    ∃ C, ∀ t ∈ Set.Ici (1:ℝ), ∀ z ∈ closedBall (0:Plane d) 1,
      ‖late (by omega : 0 < n) X g t z‖ ≤ C * CommonRay.envelope n 1 t := by
  have hp : 0 < n := by omega
  obtain ⟨A,ha⟩ := anchored_bound hp X g
  obtain ⟨B,_,hb⟩ := density_decay hn
  refine ⟨A / CommonRay.factor n 1 0 + B,fun t ht z hz => ?_⟩
  rw [CommonRay.envelope,if_pos (Set.mem_Ici.mp ht),late,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ratio_pos n t)]
    refine (mul_le_mul_of_nonneg_left (ha _ z hz) (ratio_pos n t).le).trans (le_of_eq ?_)
    unfold ratio
    ring
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hb t ht 1

end
end HeatKernel.FirstFoot.AnalyticMix
