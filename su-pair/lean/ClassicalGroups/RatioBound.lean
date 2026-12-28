/-
An exact monotone comparison between a central heat value and the pole.
-/
import ClassicalGroups.WindSlope

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Middle
noncomputable section

open ThetaRows Winding RayCount

variable {n : ℕ} {T t : ℝ} {z : ℂ}


open ShortTime

abbrev pole (n : ℕ) (t : ℝ) := Weyl.density t (1:Turns.SU n)

theorem ratio_mono (hn : 3 ≤ n) (b : Fin n)
    (ht : 0 < T) (he : exp (-2*T)*n ≤ 1/8) (hs : T ≤ t) :
    exp (3*T)*Winding.coefficient b (π^2/T) 1 ≤
    exp (3*t)*Winding.coefficient b (π^2/t) 1 := by
  obtain ⟨a⟩ := exists_travel hn
  refine le_of_tendsto_of_tendsto (a.ratio_limit ht b) (a.ratio_limit (ht.trans_le hs) b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hd (x : ℝ) (hx : x ∈ Set.Ici T) := a.ratio_nonneg (ht.trans_le hx)
    (le_trans (b := exp (-2*T)*n) (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (by have : T ≤ x := hx; linarith)) (by positivity)) he) hm
  refine monotoneOn_of_deriv_nonneg (f := a.oddsRatio m) (convex_Ici T)
    (fun _ hx => (hd _ hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun _ hx => (hd _ (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) Set.self_mem_Ici hs hs
  obtain ⟨v,hv,hp⟩ := hd x (interior_subset hx)
  rw [hv.deriv];exact hp

def signal (b : Fin n) (t : ℝ) :=
  (3-1/(n:ℝ))*(π^2/t) + log (F b t) - log (pole n t)

theorem signal_eq (b : Fin n) (ht : 0 < t) :
    signal b t = log (exp (3*(π^2/t))*Winding.coefficient b (π^2/(π^2/t)) 1) := by
  have hp : 0 < pole n t := MatrixHeat.density_pos (Fin.pos b) ht _
  have hc := value_pos b ht
  rw [ShortTime.flip_flip,Winding.coefficient,Int.cast_one,one_pow,mul_one]
  rw [log_mul (exp_pos _).ne' (div_pos (mul_pos (exp_pos _) hc) hp).ne',
    log_div (mul_pos (exp_pos _) hc).ne' hp.ne',log_mul (exp_pos _).ne' hc.ne',
    log_exp,log_exp]
  unfold signal
  ring

theorem signal_mono (hn : 3 ≤ n) (b : Fin n)
    (ht : 0 < t) (he : exp (-2*(π^2/t))*n ≤ 1/8)
    {r : ℝ} (hr : 0 < r) (hs : r ≤ t) : signal b t ≤ signal b r := by
  rw [signal_eq b ht,signal_eq b hr]
  apply log_le_log _ (ratio_mono hn b (flip_pos ht) he (show π^2/t ≤ π^2/r by gcongr))
  simp only [ShortTime.flip_flip]
  exact mul_pos (exp_pos _) (div_pos (mul_pos (exp_pos _) (value_pos b ht))
    (MatrixHeat.density_pos (Fin.pos b) ht _))


def energy (n : ℕ) (t : ℝ) := -deriv (pole n) t / pole n t

theorem negative (hn : 3 ≤ n) (b : Fin n) (ht : 0 < t)
    (he : exp (-2*(π^2/t))*n ≤ 1/8) (hu : 3*π^2 < t^2 * energy n t) :
    deriv (F b) t < 0 := by
  have h2 : 2 ≤ n := by omega
  have hp : 0 < pole n t := MatrixHeat.density_pos (Fin.pos b) ht _
  have hf : 0 < F b t := value_pos b ht
  have hl : HasDerivAt (pole n) (deriv (pole n) t) t := by
    apply DifferentiableAt.hasDerivAt
    apply differentiableAt_of_deriv_ne_zero
    simpa only [pole,Winding.scalar_zero] using (Triangle.pole_deriv h2 b ht).ne
  have hc : HasDerivAt (F b) (deriv (F b) t) t :=
    (Transitions.time_analytic h2 b t ht).differentiableAt.hasDerivAt
  have hd := (((invert ht).const_mul (3-1/(n:ℝ))).add (hc.log hf.ne')).sub (hl.log hp.ne')
  have hm : (3-1/(n:ℝ))*(-(π^2/t)/t) + deriv (F b) t/F b t -
      deriv (pole n) t / pole n t ≤ 0 := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with r hr hr'
    change slope (signal b) t r ≤ 0
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (signal_mono hn b ht he hr'
      (show r < t from hr).le)) (sub_nonpos.mpr (show r < t from hr).le)
  have hu' : 3*(π^2/t/t) < -deriv (pole n) t / pole n t := by
    rw [← mul_div_assoc,← mul_div_assoc,div_div,← sq]
    exact (div_lt_iff₀ (by positivity)).mpr (by unfold energy at hu;linarith)
  have hh := mul_nonneg (show 0 ≤ 1/(n:ℝ) by positivity) (show 0 ≤ π^2/t/t by positivity)
  apply neg_of_div_neg_left _ hf.le
  rw [neg_div] at hm hu'
  linarith
end
end HeatKernel.FirstFoot.Middle
