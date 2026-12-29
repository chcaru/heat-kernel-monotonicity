/-
Triangle equality forces a scaled identity for the differentials of squared distances.
-/
import PolarHeat.DistanceFirst
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Riemann.Join
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {X : Type} [MetricSpace X] {a b p : X} {c : E → X} {z : E}

def sq (c : E → X) (b : X) (u : E) := dist (c u) b ^ 2 / 2

lemma radial (ha : c z = a)
    (hb : DifferentiableAt ℝ (sq c b) z) (hp : DifferentiableAt ℝ (sq c p) z)
    (he : dist a p + dist p b = dist a b) :
    dist a b • fderiv ℝ (sq c p) z = dist a p • fderiv ℝ (sq c b) z := by
  have hm : IsLocalMin (fun u => dist a b * sq c p u - dist a p * sq c b u) z := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ univ_mem
    intro u _
    simp only [Set.mem_setOf_eq,sq,ha]
    have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle (c u) p b) 2
    rw [← he]
    linarith [mul_le_mul_of_nonneg_left ht (dist_nonneg (x := a) (y := p)),
      mul_nonneg (dist_nonneg (x := p) (y := b)) (sq_nonneg (dist a p - dist (c u) p))]
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero
    ((hp.hasFDerivAt.const_mul _).sub (hb.hasFDerivAt.const_mul _)))

lemma opposite (ha : c z = a)
    (hb : DifferentiableAt ℝ (sq c b) z) (hp : DifferentiableAt ℝ (sq c p) z)
    (h : dist a p = dist a b) (he : dist b p = 2 * dist a b) :
    fderiv ℝ (sq c p) z = - fderiv ℝ (sq c b) z := by
  have hm : IsLocalMin (fun u => sq c p u + sq c b u) z := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ univ_mem
    intro u _
    simp only [Set.mem_setOf_eq,sq,ha,h]
    have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle b (c u) p) 2
    rw [he,dist_comm b] at ht
    linarith [sq_nonneg (dist (c u) p - dist (c u) b)]
  exact eq_neg_of_add_eq_zero_left
    (hm.hasFDerivAt_eq_zero (hp.hasFDerivAt.add hb.hasFDerivAt))

end
end PolarHeat.Riemann.Join
