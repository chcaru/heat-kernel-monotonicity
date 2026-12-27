/-
Time analyticity and a nonvanishing test at large time for the
limiting coefficient determinants. No sign is assumed at a wall.
-/
import ClassicalGroups.Decay

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {t : ℝ} {r : ℕ}

theorem amplitude_analytic (i k : ℕ) (ht : 0 < t) :
    AnalyticAt ℝ (G.amplitude i k) t := by
  let U : Set ℂ := {z : ℂ | t/2 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℕ → ℂ → ℂ := fun j z =>
    (((-G.rate j)^i * G.coeff j k:ℝ):ℂ) * Complex.exp ((-(G.rate j:ℂ)) * z)
  have ha : DifferentiableOn ℂ (fun z => ∑' j, F j z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (G.bound_sum i (half_pos ht))
      (fun j => (show Differentiable ℂ (F j) by unfold F; fun_prop).differentiableOn) ho ?_
    intro j z hz
    refine le_trans ?_ (G.term_bound i k j (t/2))
    simp only [F, term, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,
      sub_zero,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hz)
      (neg_nonpos.mpr (G.rate_nn _)))) (by positivity)
  have hp : (t:ℂ) ∈ U := half_lt_self ht
  have h := (ha.analyticOnNhd ho _ hp).re_ofReal
  have he : G.amplitude i k = fun x : ℝ => (∑' j, F j x).re := by
    funext x
    have hh : (G.amplitude i k x:ℂ) = ∑' j, F j x := by
      simp [amplitude, Complex.ofReal_tsum, F, term, Complex.ofReal_exp]
    exact congrArg Complex.re hh
  exact he.symm ▸ h

def block (r : ℕ) (t : ℝ) (k : ℕ) (i : Fin r) := G.amplitude i.rev k t

def minor (K : Fin r → ℕ) (t : ℝ) := (Matrix.of (G.block r t ∘ K)).det

theorem det_limit {α : Type*} {l : Filter α}
    {p : α → Fin r → Fin r → ℝ} {M : Fin r → Fin r → ℝ}
    (h : ∀ i j, Tendsto (fun a => p a i j) l (𝓝 (M i j))) :
    Tendsto (fun a => (Matrix.of (p a)).det) l (𝓝 (Matrix.of M).det) := by
  have hp : Tendsto p l (𝓝 M) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  exact ((detForm r).cont.tendsto M).comp hp

theorem minor_limit (K : Fin r → ℕ) (ht : 0 < t) :
    Tendsto (fun m => G.cutMinor m K t) atTop (𝓝 (G.minor K t)) := by
  apply det_limit
  exact fun i j => G.limit_jet j.rev (K i) ht

theorem minor_analytic (K : Fin r → ℕ) : AnalyticOnNhd ℝ (G.minor K) (Set.Ioi 0) := by
  intro s hs
  unfold minor
  simp only [Matrix.det_apply, Matrix.of_apply, Function.comp_apply,Units.smul_def,zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have h : AnalyticAt ℝ (fun t => ∏ i : Fin r, G.block r t (K (σ i)) i) s :=
    Finset.analyticAt_fun_prod _ (fun i _ => G.amplitude_analytic i.rev _ hs)
  exact analyticAt_const.mul h

theorem rescale (i k j : ℕ) (t : ℝ) :
    exp (G.rate k * t) * G.term i k j t =
    (-G.rate j)^i * G.coeff j k * exp (-((G.rate j - G.rate k) * t)) := by
  rw [term,mul_left_comm,← exp_add]
  congr 2
  ring

theorem rescaled_limit (i k : ℕ) :
    Tendsto (fun t => exp (G.rate k * t) * G.amplitude i k t)
      atTop (𝓝 ((-G.rate k)^i * G.coeff k k)) := by
  let f := fun t j => exp (G.rate k * t) * G.term i k j t
  let g := fun j => if j = k then (-G.rate k)^i * G.coeff k k else 0
  have h (j : ℕ) : Tendsto (fun t => f t j) atTop (𝓝 (g j)) := by
    simp only [f, g, rescale]
    rcases lt_trichotomy j k with hj|rfl|hj
    · simp [G.coeff_vanish hj, hj.ne]
    · simp
    simp only [if_neg hj.ne']
    have hp : 0 < G.rate j - G.rate k := sub_pos.mpr (G.rate_mono hj)
    have hh := tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hp (tendsto_id (α := ℝ)))
    simpa using hh.const_mul ((-G.rate j)^i * G.coeff j k)
  have b : ∀ᶠ t in atTop, ∀ j, ‖f t j‖ ≤ exp (G.rate k * 1) * G.bound i 1 j := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.term_bound i k j 1) (exp_pos (G.rate k * 1)).le)
    rw [← Real.norm_of_nonneg (exp_pos (G.rate k * 1)).le,← norm_mul]
    simp only [f, rescale, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    rcases le_or_gt k j with hj|hj
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr
        (G.rate_mono.monotone hj))))
    simp [G.coeff_vanish hj]
  have H := tendsto_tsum_of_dominated_convergence
    ((G.bound_sum i zero_lt_one).mul_left (exp (G.rate k * 1))) h b
  simpa [amplitude,g,f,tsum_mul_left] using H
end Family
end
end HeatKernel.ClassicalGroups
