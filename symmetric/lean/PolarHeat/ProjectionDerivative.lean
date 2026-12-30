/-
Differentiate product squares along one-sided slices to obtain orthogonality and the projection identity.
-/
import PolarHeat.HorizontalRays
import PolarHeat.OrbitFirstVariation

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

open SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {q : M.Orbit X} (d : q.Normal)
    {v w : T} {t : ℝ}

variable [FiniteDimensional ℝ T]

lemma derivative_rule (hv : ‖v‖ < d.r) (a b : ℝ)
    (he : ∀ t ∈ Icc (0:ℝ) 1, dist (q.exp v) (q.exp (t • w))^2 =
      b + ((a-t)*‖w‖)^2) : ⟪v,w⟫ = a * ‖w‖^2 := by
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) 0 (left_mem_Icc.mpr zero_le_one)
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_sub a).mul_const ‖w‖).fun_pow 2).const_add b
  have ha := (d.square_variation hv w).hasDerivWithinAt.derivWithin hu
  have hb := (hd.hasDerivWithinAt.congr he (he 0 (left_mem_Icc.mpr zero_le_one))).derivWithin hu
  have hh := ha.symm.trans hb
  norm_num at hh
  linarith

lemma cross_zero (hv : v ∈ p.swap.horizontalLogs d) (hw : w ∈ p.horizontalLogs d) :
    ⟪v,w⟫ = 0 := by
  have he : (p.e (q.exp v)).1 = (p.e q.o).1 := hv.2
  rw [derivative_rule d hv.1 (w := w) 0 (dist (q.exp v) q.o ^ 2),zero_mul]
  intro t ht
  rw [p.corner he (p.on_axis d hw ht),(scaled d hw.1 ht).1,zero_sub,neg_mul,neg_sq]

lemma project_inner (hv : ‖v‖ < d.r) (hw : w ∈ p.horizontalLogs d)
    (he : (p.e (q.exp w)).1 = (p.e (q.exp v)).1) : ⟪v,w⟫ = ‖w‖^2 := by
  rw [derivative_rule d hv (w := w) 1 (dist (q.exp v) (q.exp w) ^ 2),one_mul]
  intro t ht
  rw [p.corner he.symm ((p.on_axis d hw ht).trans hw.2.symm),
    dist_comm (q.exp w),(scaled d hw.1 ht).2]

end Rectangle
end
end PolarHeat
