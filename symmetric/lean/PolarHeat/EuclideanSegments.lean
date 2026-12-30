/-
The normal logarithm represents each short Euclidean ray on its whole initial segment.
-/
import PolarHeat.EuclideanLifts


open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

namespace Plane
variable (p : Plane d f r)
include p

omit p in
lemma scaled_mem (hu : u ∈ ball 0 r) (ht : t ∈ Icc (0:ℝ) 1) : t • u ∈ ball 0 r := by
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa [mem_ball] using hu)

lemma segment (hu : u ∈ ball 0 r) (ht : t ∈ Icc (0:ℝ) 1) :
    q.exp (t • lift d f u) = f (t • u) := by
  have hr : ‖u‖ < r := by simpa [mem_ball] using hu
  have hs := scaled_mem hu ht
  have h (s : ℝ) (h₁ : s ∈ Icc (0:ℝ) 1) : dist q.o (q.exp (s • lift d f u)) = s*‖u‖ := by
    have he : ‖s • lift d f u‖ = s*‖u‖ := by
      rw [norm_smul,Real.norm_of_nonneg h₁.1,(p.lifted hu).2]
    have hb : ‖s • lift d f u‖ < d.r := by
      rw [he]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁.2).trans_lt (hr.trans_le p.small)
    exact (d.near _ hb).1.trans he
  have hl := h t ht
  have hm := h (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have he : dist (q.exp (t • lift d f u)) (f u) = (1-t)*‖u‖ := by
    simpa [(p.lifted hu).1] using (q.along (lift d f u) t 1).trans hm
  have ht' : dist (f (t • u)) (f u) = (1-t)*‖u‖ := by
    rw [dist_comm,p.equal u hu _ hs,show u-t • u = (1-t) • u by module,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  apply q.sym.unique.between q.o (f u)
  · rw [p.radial hu];exact hr.trans_le (p.small.trans d.le)
  · rw [hl,he,p.radial hu];ring
  · rw [ht',p.radial hu,p.radial hs,norm_smul,Real.norm_of_nonneg ht.1];ring
  rw [hl,p.radial hs,norm_smul,Real.norm_of_nonneg ht.1]
end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
