/-
All maximal flats are isometric to the same intrinsic quotient, including those away from the chosen pole.
-/
import PolarHeat.FlatCongruence
import PolarHeat.FlatTorusImage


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

variable [CompactSpace X]

theorem all_charts (h : M.Flat F) (hs : MaximalFlat S) :
    Nonempty (S ≃ᵢ range (q.chart F)) := by
  obtain ⟨x,hx⟩ := hs.1.nonempty
  obtain ⟨U,_,he⟩ := q.transitive x
  let e := (q.move U).symm
  have hp : e x = q.o := by rw [← he];exact (q.move U).symm_apply_apply _
  obtain ⟨G,hg,h₁⟩ := q.contained (hs.1.map e) ⟨_,hx,hp⟩
  obtain ⟨A,hA,_,ha⟩ := M.common_flat h hg M.one M.one rfl
    (fun _ _ => Commute.one_left _) (fun _ _ => Commute.one_left _)
  apply hs.congr (q.chart_image h) (e.trans (q.move A))
  intro y hy
  obtain ⟨v,hv⟩ := h₁ (mem_image_of_mem e hy)
  refine ⟨⟨M.action A v,ha _ v.property⟩,?_⟩
  change q.exp (M.action A v) = q.move A (e y)
  rw [q.natural hA]
  exact congrArg (q.move A) hv

include q in
theorem all_tori (h : M.Flat F) [DiscreteTopology (M.periods h)]
    (hs : MaximalFlat S) : Nonempty (S ≃ᵢ PolarHeat.Flat (M.periods h)) := by
  obtain ⟨e⟩ := q.all_charts h hs
  obtain ⟨g⟩ := q.chart_torus h
  exact ⟨e.trans g⟩
end Orbit
end SymmetricPair
end
end PolarHeat
