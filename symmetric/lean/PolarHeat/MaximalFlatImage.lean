/-
Every maximal flat through the pole is the exponential image of a Cartan subspace.
-/
import PolarHeat.EntirePlane
import PolarHeat.OrbitCharts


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

variable (q : M.Orbit X) [FiniteDimensional ℝ T] {F G : Submodule ℝ T}
    {S : Set X}

theorem chart_image (h : M.Flat F) : FlatImage (range (q.chart F)) := by
  refine ⟨F,inferInstance,inferInstance,inferInstance,q.chart F,?_,rfl⟩
  obtain ⟨r,hr,_,he⟩ := q.short
  intro v
  refine ⟨r/2,half_pos hr,fun x hx y hy => ?_⟩
  have hh : dist x y < r := (dist_triangle_right x y v).trans_lt (by
    rw [mem_ball] at hx hy;linarith)
  rw [q.chart_dist h,chart,he _ (by rwa [dist_eq_norm] at hh)]
  rfl

theorem contained [CompactSpace X] (h : FlatImage S) (hx : q.o ∈ S) :
    ∃ F : Submodule ℝ T, M.Flat F ∧ S ⊆ range (q.chart F) := by
  obtain ⟨W,_,_,_,f,hf,h₀,rfl⟩ := h.at_point hx
  obtain ⟨d⟩ := q.normal
  obtain ⟨r,p⟩ := Plane.choose_radius d hf h₀
  obtain ⟨F,hF,he⟩ := p.common
  exact ⟨F,hF,p.whole hf he⟩

theorem maximal_chart [CompactSpace X] (h : MaximalFlat S) (hx : q.o ∈ S) :
    ∃ F : Submodule ℝ T, M.Flat F ∧ S = range (q.chart F) := by
  obtain ⟨F,hf,hi⟩ := q.contained h.1 hx
  exact ⟨F,hf,Subset.antisymm hi (h.2 _ (q.chart_image hf) hi)⟩

end Orbit
end SymmetricPair
end
end PolarHeat
