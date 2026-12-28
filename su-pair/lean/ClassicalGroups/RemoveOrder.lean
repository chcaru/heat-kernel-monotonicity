/-
Recover ordinary derivatives after removing a confluent zero from a punctured power series.
-/
import ClassicalGroups.JetSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


variable {f : ℝ → ℝ} {a : ℕ → ℝ}

def Represents (a : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ᶠ x in 𝓝[≠] (0:ℝ), HasSum (fun k => a k * x^k) (f x)

theorem Represents.analytic (h : Represents a f) (hc : ContinuousAt f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hr : 0 < p.radius := by
    obtain ⟨x,hx,hne⟩ := (h.and self_mem_nhdsWithin).exists
    have hn : 0 < ‖x‖₊ := nnnorm_pos.mpr hne
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hn) (p.le_radius_of_summable ?_)
    simpa only [p,FormalMultilinearSeries.ofScalars_norm,coe_nnnorm,norm_mul,norm_pow]
      using hx.summable.norm
  have hf := p.hasFPowerSeriesOnBall hr
  have he : p.sum =ᶠ[𝓝[≠] (0:ℝ)] f := by
    filter_upwards [h,Eventually.filter_mono nhdsWithin_le_nhds
      hf.hasFPowerSeriesAt.eventually_hasSum] with x hx hy
    simp only [zero_add,p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] at hy
    exact hy.unique hx
  have hz := tendsto_nhds_unique_of_eventuallyEq
    (hf.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.tendsto.mono_left nhdsWithin_le_nhds) he
  exact hf.hasFPowerSeriesAt.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE he hz)


theorem Represents.derivative (h : Represents a f) (hc : ContinuousAt f 0) (q : ℕ) :
    iteratedDeriv q f 0 = q.factorial * a q := by
  obtain ⟨r,hr⟩ := h.analytic hc
  rw [iteratedDeriv_eq_iteratedFDeriv,← hr.factorial_smul]
  simp [nsmul_eq_mul]

theorem Represents.at_zero (h : Represents a f) (hc : ContinuousAt f 0) : f 0 = a 0 := by
  simpa using h.derivative hc 0

theorem Represents.shift (h : Represents a (fun x => f x*x^m)) (hc : ContinuousAt f 0) :
    Represents (fun q => a (q+m)) f := by
  induction m generalizing a with
  | zero => simpa using h
  | succ m ih =>
    have he : a 0 = 0 := by
      rw [← h.at_zero (hc.mul ((show ContinuousAt (fun x : ℝ => x) 0 from continuousAt_id).pow _))]
      simp
    have hh : Represents (fun q => a (q+1)) (fun x => f x*x^m) := by
      filter_upwards [h,self_mem_nhdsWithin] with x hx hn
      have hn' : x ≠ 0 := hn
      have hs := (hasSum_nat_add_iff' 1).mpr hx
      simpa [pow_succ,he,← mul_assoc,hn'] using hs.div_const x
    exact ih (a := fun q => a (q+1)) hh
end
end HeatKernel.FirstFoot.EdgeJets
