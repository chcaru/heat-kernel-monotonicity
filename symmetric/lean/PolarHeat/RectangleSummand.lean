/-
In a metric product all cross transvection brackets vanish.
-/
import PolarHeat.OrthogonalDirections
import PolarHeat.ChordEquality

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

variable [CompactSpace X]

theorem cross_commute (hv : v ∈ p.horizontalLogs d) (hw : w ∈ p.swap.horizontalLogs d) :
    Commute (M.P v) (M.P w) := by
  apply d.commute_short
  apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
  rw [dist_comm,p.corner (show (p.e (q.exp w)).1 = (p.e q.o).1 from hw.2) hv.2,
    norm_sub_sq_real,p.cross_zero d hw hv,dist_comm _ q.o,
    (d.near v hv.1).1,(d.near w hw.1).1]
  ring

theorem summand : M.Summand (p.directions d) := by
  intro v hv w hw
  rw [p.complement] at hw
  induction hv using Submodule.span_induction with
  | mem v hv =>
    induction hw using Submodule.span_induction with
    | mem w hw => exact p.cross_commute d hv hw
    | zero => rw [map_zero];exact Commute.zero_right _
    | add _ _ _ _ ha hb => rw [map_add];exact ha.add_right hb
    | smul _ _ _ ha => rw [map_smul];exact ha.smul_right _
  | zero => rw [map_zero];exact Commute.zero_left _
  | add _ _ _ _ ha hb => rw [map_add];exact ha.add_left hb
  | smul _ _ _ ha => rw [map_smul];exact ha.smul_left _

end Rectangle
end
end PolarHeat
