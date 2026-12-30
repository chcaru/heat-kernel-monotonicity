/-
The comparison estimate in supremum norm and the flow of any smooth eigenfunction.
-/
import PolarHeat.HeatComparison
import PolarHeat.SmoothLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {U W : ℝ → X → ℝ} {t r : ℝ} {f g : X → ℝ}

theorem Solution.plus (h : Solution E U) (k : Solution E W) :
    Solution E (fun t x => U t x + W t x) := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub ((constant 0).sub k)

theorem Solution.contract [CompactSpace X] (h : Solution E U) (k : Solution E W)
    (hb : ∀ x, |U 0 x - W 0 x| ≤ r) (ht : 0 ≤ t) (x : X) : |U t x - W t x| ≤ r := by
  apply abs_le.mpr
  exact ⟨(constant (-r)).compare (h.sub k) (fun y => (abs_le.mp (hb y)).1) ht x,
    (h.sub k).compare (constant r) (fun y => (abs_le.mp (hb y)).2) ht x⟩

lemma eigen_solution [IsManifold 𝓘(ℝ,E) ∞ X]
    (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (he : ∀ x, -laplacian E f x = r * f x) :
    Solution E (fun t x => f x * Real.exp (-r*t)) where
  continuous := ((h.continuous.comp continuous_snd).mul
    (continuous_const.mul continuous_fst).rexp).continuousOn
  twice _ _ x := (twice_smooth h x).mul contDiffAt_const
  equation t _ x := by
    have hd := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (f x)
    refine hd.congr_deriv ?_
    rw [show (fun y => f y * Real.exp (-r*t)) =
      (fun y => Real.exp (-r*t) * f y) from funext fun _ => mul_comm _ _,
      laplacian_smul (twice_smooth h),neg_eq_iff_eq_neg.mp (he x)]
    ring

end
end PolarHeat.Riemann
