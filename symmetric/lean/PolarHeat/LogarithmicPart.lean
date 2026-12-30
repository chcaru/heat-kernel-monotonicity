/-
Off the walls the gauge logarithm splits into a trigonometric and a rational term.
-/
import PolarHeat.IncidentGauge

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

lemma sin_inc (h : inc q a) (x : V) :
    |sin (π * ⟪a,q+x⟫)| = |sin (π * ⟪a,x⟫)| := by
  obtain ⟨k,hk⟩ := inc_int h
  rw [inner_add_right,hk,add_comm,mul_add,mul_comm Real.pi (k:ℝ),sin_add_int_mul_pi,
    abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]

lemma off_near (R : ι → Factor V) (q : V) :
    ∀ᶠ x in 𝓝 (0:V), Free R q x → ∀ i, ¬ inc (q+x) (R i).a := by
  have he (i : ι) : ∀ᶠ x in 𝓝 (0:V),
      (inc q (R i).a → ⟪(R i).a,x⟫ ≠ 0) → ¬inc (q+x) (R i).a := by
    by_cases hi : inc q (R i).a
    · have hc : Continuous (fun z : V => |⟪(R i).a,z⟫|) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
        (show |⟪(R i).a,(0:V)⟫| < 1 by simp))] with x hx h
      rw [inc,← abs_eq_zero,sin_inc hi,abs_eq_zero]
      exact ClassicalType.Triple.active.sin ⟨abs_pos.mpr (h hi),hx⟩
    have hc : Continuous (fun z => sin (π * ⟪(R i).a,q+z⟫)) := by fun_prop
    have hn : ¬inc (q+(0:V)) (R i).a := by simpa
    filter_upwards [hc.continuousAt.eventually_ne hn] with z hz _
    exact hz
  filter_upwards [eventually_all.mpr he] with x hx h i
  exact hx i (fun hi => h i (mem_inc.mpr hi))

lemma logPart_off (hx : ¬inc (q+x) a) :
    logPart q x a = log (sin (π * ⟪a,q+x⟫)) - log Real.pi -
      if inc q a then log ⟪a,x⟫ else 0 := by
  unfold logPart
  split
  next h =>
    have hn : sin (π * ⟪a,x⟫) ≠ 0 := by
      rw [Ne,← abs_eq_zero,← sin_inc h x,abs_eq_zero]
      exact hx
    have hz : π * ⟪a,x⟫ ≠ 0 := fun he => hn (he ▸ sin_zero)
    rw [sinc_of_ne_zero hz,log_div hn hz,log_mul pi_ne_zero (right_ne_zero_of_mul hz),
      ← log_abs (sin (π * ⟪a,q+x⟫)),sin_inc h,log_abs]
    ring
  rw [sub_zero,log_div hx pi_ne_zero]
end
end PolarHeat.Stratum
