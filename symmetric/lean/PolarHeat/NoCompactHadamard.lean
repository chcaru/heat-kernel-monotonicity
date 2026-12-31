/-
A homogeneous compact CAT(0) space is a point if nonempty.
-/
import PolarHeat.NoNoncompactFactor

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

theorem subsingleton [CompactSpace A] (h : PointReflections S) (c : Comparison A) :
    Subsingleton A := by
  by_contra! hn
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  obtain ⟨⟨x,y⟩,_,mx⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (A × A)).Nonempty from ⟨(a,b),mem_univ _⟩)
    continuous_dist.continuousOn
  have hd (z w : A) : dist z w ≤ dist x y := mx (mem_univ (z,w))
  have hp := (dist_pos.mpr hab).trans_le (hd a b)
  obtain ⟨m,u,v⟩ := c.between x y (show 1/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
  obtain ⟨e,_,he⟩ := h.transitive c.joined x m
  have he' : dist (e y) m = dist x y := by rw [← he,e.dist_eq,dist_comm]
  have h₁ := c.mid (e y) (show dist x m = dist x y / 2 by linarith only [u])
    (show dist m y = dist x y / 2 by linarith only [v])
  rw [he'] at h₁
  nlinarith only [h₁,pow_le_pow_left₀ dist_nonneg (hd (e y) x) 2,
    pow_le_pow_left₀ dist_nonneg (hd (e y) y) 2,hp]

end Hadamard

end
end PolarHeat.Riemann
