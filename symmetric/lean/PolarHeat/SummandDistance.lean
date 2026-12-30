/-
Separation of radial distances for orthogonal root and period partitions.
-/
import PolarHeat.IndependentProjection
import PolarHeat.SimultaneousAlignment
import PolarHeat.MaximalFlats
import PolarHeat.MetricTransfer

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

omit [FiniteDimensional ℝ T] in
theorem level (hu : U ∈ M.K) (v : T) :
    dist q.o (q.exp (M.action U v)) = dist q.o (q.exp v) := by
  have ho : q.move U q.o = q.o := q.inj (by rw [q.action hu.1,q.center,hu.2])
  rw [q.natural hu,← (q.move U).dist_eq q.o (q.exp v),ho]

theorem chart_split (d : IndependentPeriods (M.periods h) S)
    {a b : F} (ha : a ∈ S) (hb : b ∈ Sᗮ) :
    dist q.o (q.chart F (a+b))^2 = dist q.o (q.chart F a)^2 + dist q.o (q.chart F b)^2 := by
  obtain ⟨z,hz,he⟩ := (q.flats h).nearest (q.chart_base F) (a+b)
  obtain ⟨v,hv,h₁⟩ := (q.flats h).nearest (q.chart_base F) a
  obtain ⟨w,hw,h₂⟩ := (q.flats h).nearest (q.chart_base F) b
  obtain ⟨hn,ht⟩ := d.sum_nearest ha hb hv hw
  rwa [he,h₁,h₂,le_antisymm (hz.2 _ hn.1) (hn.2 _ hz.1)]

theorem radial_split (p : M.Partition h S) (d : IndependentPeriods (M.periods h) S)
    (hv : v ∈ M.side S) (hw : w ∈ (M.side S)ᗮ) :
    dist q.o (q.exp (v+w))^2 = dist q.o (q.exp v)^2 + dist q.o (q.exp w)^2 := by
  rw [M.side_orthogonal h p] at hw
  obtain ⟨U,hu,a,ha,b,hb,he,hf⟩ := M.align_both h p hv hw
  rw [← q.level hu v,← q.level hu w,← q.level hu (v+w),map_add,he,hf]
  exact q.chart_split h d ha hb

end Orbit
end SymmetricPair
end
end PolarHeat
