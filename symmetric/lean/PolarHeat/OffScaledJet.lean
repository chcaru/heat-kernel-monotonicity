/-
After removing the Gaussian the spatial errors decay even after prescribed time rescalings.
-/
import PolarHeat.OffPulseDecay
import PolarHeat.ScaledPlaneJet

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

namespace AtJets
variable (h : AtJets x (pulse d) V b) {l : ℕ} (hb : l+2 < b)
include h

theorem scaled_twice (ht : 0 < t) : ContDiff ℝ 2 (scaled d V t) :=
  (h.twice t ht).mul ((reversePulse_smooth d t).of_le (by decide))

include hb

theorem scaled_value : Tendsto (fun p => scaled d V p.1 p.2 / p.1^l) (atStart x) (𝓝 0) :=
  pulse_decay (P := Function.uncurry V) h.value (show l < b by omega)

theorem scaled_first (v : D) :
    Tendsto (fun p => fderiv ℝ (scaled d V p.1) p.2 v / p.1^l) (atStart x) (𝓝 0) := by
  have ha := pulse_decay (P := fun p => fderiv ℝ (V p.1) p.2 v) (h.first v) (show l < b by omega)
  have hc := pulse_decay (P := Function.uncurry V) h.value (show l+1 < b by omega)
  have hh := ha.add (hc.mul (atStart_linear x v))
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [atStart_pos] with p hp
  unfold scaled
  simp only [Function.uncurry,
    fixed_mul ((h.twice _ hp).differentiable (by norm_num) p.2)
      ((reversePulse_smooth d p.1).differentiable (by simp) p.2),reversePulse_first]
  simp only [pow_add]
  ring

theorem scaled_mixed (u v : D) :
    Tendsto (fun p => second (scaled d V p.1) p.2 u v / p.1^l) (atStart x) (𝓝 0) := by
  have ha := pulse_decay (P := fun p => second (V p.1) p.2 u v) (h.mixed u v) (show l < b by omega)
  have hc := pulse_decay (P := Function.uncurry V) h.value (show l+1 < b by omega)
  have hd := pulse_decay (P := Function.uncurry V) h.value hb
  have he (w : D) := pulse_decay (P := fun p => fderiv ℝ (V p.1) p.2 w) (h.first w)
    (show l+1 < b by omega)
  have hh := ((((ha.add (hc.mul_const (⟪u,v⟫/2))).add ((hd.mul (atStart_linear x u)).mul
    (atStart_linear x v))).add ((he u).mul (atStart_linear x v))).add ((he v).mul (atStart_linear x u)))
  simp only [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [atStart_pos] with p hp
  have hs : ContDiffAt ℝ 2 (reversePulse d p.1) p.2 :=
    (reversePulse_smooth d p.1).contDiffAt.of_le (by decide)
  unfold scaled
  simp only [Function.uncurry,
    second_product (h.twice _ hp).contDiffAt hs,reversePulse_mixed,reversePulse_first]
  simp only [pow_add]
  ring

end AtJets
end
end PolarHeat.Riemann
