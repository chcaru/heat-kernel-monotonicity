/-
Regular logarithm of the actual absolute sine product and its first differential.
-/
import PolarHeat.PolarDensity
import PolarHeat.FacetHessian

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

lemma regular_nearby (hx : Free R x) : ∀ᶠ y in 𝓝 x, Free R y := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun y => sin ((R i).phase y)) := by unfold Factor.phase; fun_prop
  exact hc.continuousAt.eventually_ne (hx i)

lemma log_product (hn : Natural R n) (hx : Free R x) :
    log ∘ jac R n =ᶠ[𝓝 x] fun y => ∑ i, (R i).m * log (sin ((R i).phase y)) := by
  filter_upwards [regular_nearby hx] with y hy
  rw [Function.comp_apply,jac,log_prod (fun i _ => pow_ne_zero _ (abs_ne_zero.mpr (hy i)))]
  exact sum_congr rfl fun i _ => by rw [log_pow,hn i,log_abs]

theorem log_smooth (hn : Natural R n) (hx : Free R x) :
    ContDiffAt ℝ ∞ (log ∘ jac R n) x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (log_product hn hx)
  apply ContDiffAt.sum
  intro i _
  apply contDiffAt_const.mul
  exact ContDiffAt.log (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).sin.contDiffAt (hx i)

theorem log_direction (hn : Natural R n) (hx : Free R x) (v : V) :
    fderiv ℝ (log ∘ jac R n) x v = drift R x v := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  apply (fixed_line ((log_smooth hn hx).differentiableAt (by simp)) v).unique
  refine HasDerivAt.congr_of_eventuallyEq ?_ ((log_product hn hx).comp_tendsto ht)
  simp only [Function.comp_def,drift]
  apply HasDerivAt.fun_sum
  intro i _
  have hd : HasDerivAt (fun t : ℝ => (R i).phase (x+t • v)) (π * ⟪(R i).a,v⟫) 0 := by
    simp only [Factor.phase_add]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (π*⟪(R i).a,v⟫)).const_add ((R i).phase x)
  apply ((hd.sin.log (by simpa [Factor.Singular] using hx i)).const_mul (R i).m).congr_deriv
  simp only [Real.cot_eq_cos_div_sin,zero_smul,add_zero]
  ring

end
end PolarHeat.Harmonic
