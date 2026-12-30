/-
A short initial reparametrization is minimizing.
-/
import PolarHeat.GeodesicSteps

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X] {γ δ : ℝ → X} {d u : ℝ}

lemma Geodesic.beginning (hg : Geodesic d γ) :
    ∃ r > (0:ℝ), Segment (fun t => γ (t*r)) := by
  obtain ⟨r,hr,h⟩ := hg 0
  have hi (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : t * (r/2) ∈ ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ht.1 (half_pos hr).le)]
    exact (mul_le_of_le_one_left (half_pos hr).le ht.2).trans_lt (half_lt_self hr)
  refine ⟨r/2,half_pos hr,?_⟩
  intro a ha b hb
  rw [h _ (hi a ha) _ (hi b hb),h _ (hi _ (by simp)) _ (hi _ (by simp)),← sub_mul,
    abs_mul,abs_of_pos (half_pos hr),zero_mul,one_mul,zero_sub,abs_neg,
    abs_of_pos (half_pos hr),mul_assoc]
end
end PolarHeat.Riemann
