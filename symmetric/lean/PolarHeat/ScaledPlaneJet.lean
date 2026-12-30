/-
Removing the leading pulse preserves the decay of two spatial derivatives.
-/
import PolarHeat.PulseDecay

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

namespace JetError
variable (h : JetError (pulse d) V b) (hb : 2 < b)
include h

theorem scaled_twice (ht : 0 < t) : ContDiff ℝ 2 (scaled d V t) :=
  (h.twice t ht).mul ((reversePulse_smooth d t).of_le (by decide))

include hb

theorem scaled_value : Tendsto (Function.uncurry (scaled d V)) (startFilter D) (𝓝 0) :=
  pulse_simple (P := Function.uncurry V) h.value (by omega)

theorem scaled_first (v : D) :
    Tendsto (fun p => fderiv ℝ (scaled d V p.1) p.2 v) (startFilter D) (𝓝 0) := by
  have ha := pulse_simple (P := fun p => fderiv ℝ (V p.1) p.2 v) (h.first v) (by omega)
  have hc := pulse_vanish (P := Function.uncurry V) h.value (show 1 < b by omega)
  have hh := ha.add (hc.mul (start_linear v))
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [start_pos] with p hp
  unfold scaled
  simp only [Function.uncurry,pow_one,
    fixed_mul ((h.twice _ hp).differentiable (by norm_num) p.2)
      ((reversePulse_smooth d p.1).differentiable (by simp) p.2),reversePulse_first]
  ring

theorem scaled_mixed (u v : D) :
    Tendsto (fun p => second (scaled d V p.1) p.2 u v) (startFilter D) (𝓝 0) := by
  have ha := pulse_simple (P := fun p => second (V p.1) p.2 u v) (h.mixed u v) (by omega)
  have hc := pulse_vanish (P := Function.uncurry V) h.value (show 1 < b by omega)
  have hd := pulse_vanish (P := Function.uncurry V) h.value hb
  have he (w : D) := pulse_vanish (P := fun p => fderiv ℝ (V p.1) p.2 w) (h.first w)
    (show 1 < b by omega)
  have hh := ((((ha.add (hc.mul_const (⟪u,v⟫/2))).add ((hd.mul (start_linear u)).mul
    (start_linear v))).add ((he u).mul (start_linear v))).add ((he v).mul (start_linear u)))
  simp only [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [start_pos] with p hp
  have hs : ContDiffAt ℝ 2 (reversePulse d p.1) p.2 :=
    (reversePulse_smooth d p.1).contDiffAt.of_le (by decide)
  unfold scaled
  simp only [Function.uncurry,pow_one,
    second_product (h.twice _ hp).contDiffAt hs,reversePulse_mixed,reversePulse_first]
  ring

end JetError
end
end PolarHeat.Riemann
