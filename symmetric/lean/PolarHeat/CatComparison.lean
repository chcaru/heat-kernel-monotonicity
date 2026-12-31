/-
The squared comparison inequality for geodesic metric spaces and the quadrilateral inequality.
-/
import PolarHeat.PointReflections

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

/-- The geodesic CAT(0) comparison inequality. We do not need completeness. -/
structure Comparison (A : Type) [MetricSpace A] : Prop where
  joined : PolarHeat.Joined A
  convex : ∀ x y z q : A, ∀ t ∈ Icc (0:ℝ) 1, dist y q = t * dist y z →
    dist q z = (1-t) * dist y z →
    dist x q ^ 2 ≤ (1-t)*dist x y ^ 2 + t*dist x z ^ 2 - t*(1-t)*dist y z ^ 2

lemma Comparison.between (h : Comparison A) (y z : A) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q, dist y q = t * dist y z ∧ dist q z = (1-t) * dist y z := by
  obtain ⟨γ,hγ,rfl,rfl⟩ := h.joined y z
  refine ⟨γ t,?_,?_⟩
  · rw [hγ 0 (by simp) _ ht,zero_sub,abs_neg,abs_of_nonneg ht.1]
  rw [hγ _ ht 1 (by simp),abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]

lemma Comparison.mid (h : Comparison A) (x : A)
    (a : dist y q = dist y z / 2) (b : dist q z = dist y z / 2) :
    4 * dist x q ^ 2 ≤ 2*dist x y ^ 2 + 2*dist x z ^ 2 - dist y z ^ 2 := by
  linarith only [h.convex x y z q (1/2) (by constructor <;> norm_num)
    (by linarith only [a]) (by linarith only [b])]

theorem Comparison.quadrilateral (h : Comparison A) (x y z w : A) :
    dist x z ^ 2 + dist y w ^ 2 ≤
      dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 + dist w x ^ 2 := by
  obtain ⟨q,a,b⟩ := h.between x z (show 1/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
  have a' : dist x q = dist x z / 2 := by linarith only [a]
  have b' : dist q z = dist x z / 2 := by linarith only [b]
  have he := pow_le_pow_left₀ dist_nonneg (dist_triangle_right y w q) 2
  rw [dist_comm x y,dist_comm z w]
  nlinarith only [h.mid y a' b',h.mid w a' b',he,sq_nonneg (dist y q - dist w q)]

end Hadamard

end
end PolarHeat.Riemann
