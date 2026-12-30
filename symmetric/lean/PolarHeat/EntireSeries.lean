/-
Holomorphic extension and compact convergence of the orbit sum.
-/
import PolarHeat.WaveMajorant
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} (B : ι → Band V) {t : ℝ} (v : V)
    (hr : ∀ i, 0 ≤ (B i).rate) (ht : 0 < t)
    (hd : Summable fun i => (B i).mass * exp (-(B i).rate * (t/2)))

include hr ht hd

theorem entire_series :
    AnalyticOnNhd ℂ (fun z => ∑' i, (B i).wave t v z) Set.univ ∧
    ∀ R : ℝ, TendstoUniformlyOn (fun s : Finset ι => fun z => ∑ i ∈ s, (B i).wave t v z)
      (fun z => ∑' i, (B i).wave t v z) atTop (Metric.closedBall 0 R) := by
  constructor
  · intro z _
    let R := ‖z‖ + 1
    obtain ⟨a,ha,hm⟩ := wave_majorant B v hr ht hd (R := R)
    have hb (i : ι) (w : ℂ) (hw : w ∈ Metric.ball 0 R) : ‖(B i).wave t v w‖ ≤ a i :=
      hm i w (by simpa using (Metric.mem_ball.mp hw).le)
    exact (Complex.differentiableOn_tsum_of_summable_norm ha
      (fun i => ((B i).wave_smooth t v).differentiableOn) Metric.isOpen_ball hb).analyticOnNhd
        Metric.isOpen_ball z (by simp [R])
  · intro R
    obtain ⟨a,ha,hm⟩ := wave_majorant B v hr ht hd (R := R)
    exact tendstoUniformlyOn_tsum ha fun i z hz => hm i z (by simpa using hz)

end
end PolarHeat
