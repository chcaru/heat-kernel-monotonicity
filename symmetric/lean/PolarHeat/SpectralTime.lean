/-
Derivative in positive time as the series of negative rates times the modes.
-/
import PolarHeat.ModeEvolution

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

theorem time_derivative (f : C(X,ℝ)) (ht : 0 < t) (x : X) :
    HasDerivAt (fun τ => action μ D.heat f τ x)
      (∑' i : Rate E X, -i.1 * (D.part i f x * Real.exp (-i.1*t))) t := by
  let A (i : Rate E X) (s : ℝ) := D.part i f x * Real.exp (-i.1*s)
  let A' (i : Rate E X) (s : ℝ) := -i.1 * A i s
  have hd (i) (s : ℝ) : HasDerivAt (A i) (A' i s) s := by
    refine (((((hasDerivAt_id' s).const_mul (-i.1)).exp).const_mul
      (D.part i f x))).congr_deriv ?_
    unfold A' A
    ring
  have hs := (D.trace (half_pos ht) 1).mul_right ‖f‖
  have hb (i : Rate E X) (s : ℝ) (h : t/2 < s) :
      ‖A' i s‖ ≤ D.size i * (i.1+1)^1 * Real.exp (-i.1*(t/2)) * ‖f‖ := by
    have h₀ := nonneg i
    simp only [A',A,norm_mul,norm_neg,Real.norm_of_nonneg h₀,
      Real.norm_of_nonneg (Real.exp_pos _).le,pow_one]
    have hp := ((D.part i f).norm_coe_le_norm x).trans (D.part_bound i f)
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr h₀))
    refine (mul_le_mul (show i.1 ≤ i.1+1 by linarith)
      (mul_le_mul hp he (Real.exp_pos _).le ((norm_nonneg _).trans hp))
      (by positivity) (by positivity)).trans_eq ?_
    ring
  have ha : HasDerivAt (fun s => ∑' i, A i s) (∑' i, A' i t) t :=
    hasDerivAt_tsum_of_isPreconnected (g := A) (g' := A') hs
      isOpen_Ioi isPreconnected_Ioi (fun i s _ => hd i s) hb
      (half_lt_self ht) (D.action_sum f ht x).summable (half_lt_self ht)
  apply ha.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s h using (D.action_sum f h x).tsum_eq.symm

end Decomposition

end
end PolarHeat.Riemann.Modes
