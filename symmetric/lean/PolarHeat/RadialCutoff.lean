/-
Smooth decreasing profiles supported in prescribed small metric balls.
-/
import PolarHeat.EvolvingBumps
import PolarHeat.TestDistances
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable (s : Symmetric E X) {x y z : X} {ε r t : ℝ}

def taper (r u : ℝ) := Real.smoothTransition (1 - u/(r^2 / 2))

def profile (r d : ℝ) := taper r (d^2 / 2)

lemma taper_smooth (r : ℝ) : ContDiff ℝ ∞ (taper r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

lemma profile_cont (r : ℝ) : Continuous (profile r) :=
  (taper_smooth r).continuous.comp ((continuous_id.pow 2).div_const _)

lemma profile_mono (r : ℝ) : AntitoneOn (profile r) (Set.Ici 0) := by
  intro a ha b hb h
  exact Real.smoothTransition.monotone (sub_le_sub_left
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ha h 2) (by norm_num)) (by positivity)) _)

lemma profile_zero (hr : 0 < r) {d : ℝ} (hd : r ≤ d) : profile r d = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((one_le_div (by positivity : 0 < r^2 / 2)).mpr
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hd 2) (by norm_num))))

@[simp] lemma profile_at_zero (r : ℝ) : profile r 0 = 1 := by
  simp [profile,taper]
end
end PolarHeat.Riemann
