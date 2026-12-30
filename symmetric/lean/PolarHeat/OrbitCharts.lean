/-
Flat charts centered by isometries satisfy both the period identity and the full overlap condition.
-/
import PolarHeat.SymmetricOrbit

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

def chart (F : Submodule ℝ T) (v : F) := q.exp v

def charts (F : Submodule ℝ T) (a : X) :=
  {f : F → X | ∃ U ∈ M.G, q.move U q.o = a ∧ f = q.move U ∘ q.chart F}

theorem chart_base (F : Submodule ℝ T) : q.chart F ∈ q.charts F q.o :=
  ⟨1,M.one,q.move_one q.o,funext fun _ => (q.move_one _).symm⟩

include h

theorem complete (v : F) :
    (fun w => q.chart F (v+w)) ∈ q.charts F (q.chart F v) := by
  refine ⟨M.travel v,M.travel_mem v,?_,?_⟩
  · apply q.inj
    rw [q.action (M.travel_mem v),q.center,chart,q.image]
    rfl
  exact funext fun w => q.translated (h.abelian _ v.2 _ w.2)

theorem period (v z : F) (hz : z ∈ M.periods h) :
    q.chart F (v-z) = q.chart F v := by
  apply q.inj
  rw [chart,chart,q.image,q.image,M.period_shift h v z hz]

theorem chart_dist (v w : F) :
    dist (q.chart F v) (q.chart F w) = dist q.o (q.chart F (v-w)) := by
  have hv := q.translated (h.abelian _ w.2 _ (v-w).2)
  have he : (w:T) + ↑(v-w) = v := by rw [Submodule.coe_sub,add_sub_cancel]
  rw [he] at hv
  have hw : q.move (M.travel w) q.o = q.exp w := by
    apply q.inj
    rw [q.action (M.travel_mem w),q.center,q.image]
    rfl
  unfold chart
  rw [hv,← hw,(q.move _).dist_eq,dist_comm]

variable [FiniteDimensional ℝ T]

theorem overlap {f g : F → X} (hf : f ∈ q.charts F a) (hg : g ∈ q.charts F a)
    (v w : F) (he : f v = g w) : ∃ z ∈ M.periods h, ‖v-z‖ = ‖w‖ := by
  obtain ⟨U,hu,rfl,rfl⟩ := hf
  obtain ⟨V,hv,hc,rfl⟩ := hg
  have hi := M.mul (M.inv hu) hv
  have hk : star U * V ∈ M.K := by
    refine ⟨hi,?_⟩
    rw [← q.center,← q.action hi,q.mul (M.inv hu) hv,hc,q.inverse hu]
  have hj : q.exp v = q.exp (M.action (star U * V) w) := by
    rw [q.natural hk,q.mul (M.inv hu) hv]
    change q.move U (q.exp v) = q.move V (q.exp w) at he
    rw [← he,q.inverse hu]
  have hm := congrArg q.b hj
  rw [q.image,q.image] at hm
  obtain ⟨z,hz,hz'⟩ := M.same_point h v _ hm
  exact ⟨z,hz,hz'.trans (M.action_norm hk w)⟩

end Orbit
end SymmetricPair
end
end PolarHeat
