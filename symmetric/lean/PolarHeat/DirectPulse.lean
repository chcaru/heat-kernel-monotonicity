/-
Spatial derivatives, time derivative and trace of the ordinary Gaussian with arbitrary exponent.
-/
import PolarHeat.PulseTrace

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

lemma pulse_smooth (b t : ℝ) : ContDiff ℝ ∞ (pulse b t : V → ℝ) :=
  contDiff_const.mul (contDiff_const.mul heatPhase_smooth).exp

lemma pulse_pos (b : ℝ) (ht : 0 < t) (x : V) : 0 < pulse b t x :=
  mul_pos (rpow_pos_of_pos ht _) (exp_pos _)

lemma pulse_first (b t : ℝ) (x v : V) :
    fderiv ℝ (pulse b t) x v = -pulse b t x / t * (⟪x,v⟫/2) := by
  have ha := heatPhase_smooth.differentiable (by simp) x
  unfold pulse
  rw [fderiv_const_mul (ha.const_mul (-1/t)).exp, first_exp (ha.const_mul (-1/t)),
    fderiv_const_mul ha,heatPhase_first]
  simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

lemma pulse_mixed (b t : ℝ) (x u v : V) :
    second (pulse b t) x u v = -pulse b t x / t * (⟪u,v⟫/2) +
      pulse b t x / t^2 * (⟪x,u⟫/2) * (⟪x,v⟫/2) := by
  have hh := (pulse_smooth (V := V) b t).of_le (by decide : (2:WithTop ℕ∞) ≤ ∞)
  have hf := fixed_second hh x u v
  have hg := ((fixed_line (hh.differentiable (by norm_num) x) u).neg.div_const t).mul
    ((Gaussian.inner_line x u v 0).div_const 2)
  simp only [pulse_first] at hf hg
  rw [hf.unique hg]
  simp only [Pi.neg_apply,zero_smul,add_zero]
  ring

lemma pulse_time (b : ℝ) (ht : 0 < t) (x : V) :
    HasDerivAt (fun u => pulse b u x)
      (pulse b t x * (-b / t + heatPhase x / t^2)) t := by
  have hh := (Real.hasDerivAt_rpow_const (p := -b) (Or.inl ht.ne')).fun_mul
    ((((hasDerivAt_id' t).inv ht.ne').neg).mul_const (heatPhase x)).exp
  unfold pulse
  simp only [neg_div,one_div]
  convert! hh using 1
  rw [Real.rpow_sub ht,Real.rpow_one]
  simp only [Pi.inv_apply,Pi.neg_apply]
  ring

variable [FiniteDimensional ℝ V]

lemma pulse_trace (b t : ℝ) (x : V) :
    euclidean (pulse b t) x =
      pulse b t x * (- (finrank ℝ V : ℝ) / (2*t) + heatPhase x / t^2) := by
  let e := stdOrthonormalBasis ℝ V
  have hh : ∑ i, ⟪x,e i⟫ * ⟪e i,x⟫ = ‖x‖^2 := by
    rw [e.sum_inner_mul_inner,real_inner_self_eq_norm_sq]
  have he (i) : second (pulse b t) x (e i) (e i) =
      -pulse b t x / (2*t) + pulse b t x / (4*t^2) * (⟪x,e i⟫ * ⟪e i,x⟫) := by
    rw [pulse_mixed,real_inner_self_eq_norm_sq,e.norm_eq_one,real_inner_comm (e i) x]
    ring
  change (∑ i, second (pulse b t) x (e i) (e i)) = _
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    heatPhase_eq]
  ring
end
end PolarHeat.Stratum
