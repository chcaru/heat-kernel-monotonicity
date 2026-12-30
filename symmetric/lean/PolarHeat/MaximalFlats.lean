/-
Construct LocalFlats and a complete transvection chart at the pole, using the compact stabilizer and the intrinsic metric.
-/
import PolarHeat.OrbitCharts
import PolarHeat.ManyPaths
import PolarHeat.FlatShift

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

variable [FiniteDimensional ℝ T]

include h in
theorem rays (v : T) :
    ∃ (e : X ≃ᵢ X) (w : F), ‖w‖ = ‖v‖ ∧
      ∀ t : ℝ, q.exp (t • v) = e (q.chart F (t • w)) := by
  obtain ⟨U,hu,hv⟩ := M.polar h v
  refine ⟨q.move (star U),⟨M.action U v,hv⟩,M.action_norm hu v,fun t => ?_⟩
  change q.exp (t • v) = q.move (star U) (q.exp (t • M.action U v))
  rw [← map_smul,q.natural hu,q.inverse hu.1]

include h in
theorem through (a y : X) : ∃ f ∈ q.charts F a, ∃ v, ‖v‖ = dist a y ∧ f v = y := by
  obtain ⟨U,hu,rfl⟩ := q.transitive a
  obtain ⟨v,hv,hd⟩ := q.shortest (q.move (star U) y)
  obtain ⟨V,hV,hw⟩ := M.polar h v
  have hi := M.mul hu (M.K_inv hV).1
  have hj : q.move (star V) q.o = q.o := q.inj (by
    rw [q.action (M.inv hV.1),q.center,(M.K_inv hV).2])
  refine ⟨_,⟨_,hi,?_,rfl⟩,⟨_,hw⟩,?_,?_⟩
  · rw [q.mul hu (M.inv hV.1),hj]
  · change ‖M.action V v‖ = _
    rw [M.action_norm hV,hd,← (q.move (star U)).dist_eq (q.move U q.o) y,q.inverse hu]
  change q.move (U * star V) (q.exp (M.action V v)) = _
  rw [q.mul hu (M.inv hV.1),q.natural hV,q.inverse hV.1,hv,
    ← q.mul hu (M.inv hu),(M.unitary hu).1,q.move_one]

def flats (h : M.Flat F) : LocalFlats X (M.periods h) where
  charts := q.charts F
  r := q.short.choose
  positive := q.short.choose_spec.1
  unique := q.sym.unique.shrink q.short.choose_spec.2.1
  joining := q.joined
  center a f hf := by
    obtain ⟨U,-,rfl,rfl⟩ := hf
    exact congrArg (q.move U) q.zero
  small a f hf v w hv := by
    obtain ⟨U,-,rfl,rfl⟩ := hf
    dsimp only [Function.comp_apply]
    rw [(q.move _).dist_eq,q.chart_dist h]
    exact q.short.choose_spec.2.2 _ hv
  around a y hy := by
    obtain ⟨f,hf,v,hh,hv⟩ := q.through h a y
    exact ⟨f,hf,v,hh.trans_lt hy,hv⟩
  period a f hf v z hz := by
    obtain ⟨U,-,rfl,rfl⟩ := hf
    exact congrArg (q.move U) (q.period h v z hz)
  overlap _ _ hf _ hg := q.overlap h hf hg

def transvection (h : M.Flat F) : Transvection (q.flats h) where
  pole := q.o
  chart := q.chart F
  mem := q.chart_base F
  S := q.sym

theorem complete_chart : (q.flats h).CompleteChart (q.transvection h).chart :=
  q.complete h

end Orbit
end SymmetricPair
end
end PolarHeat
