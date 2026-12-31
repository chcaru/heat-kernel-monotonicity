/-
Reach every corner by regular interior points and recover the exact nearest cell.
-/
import PolarHeat.InteriorNearest

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

variable [FiniteDimensional ℝ V]

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
theorem cell_closure (hx : c.simplex x) : x ∈ closure (cell c) := by
  obtain ⟨y,hy⟩ := c.frame.panels_interior (half_pos (c.frame.pos 0)) (by ring)
  have h := approach (finite_walls c) ((c.simplex_iff _).mp hx) hy
  have hc : Continuous (fun t : ℝ => x+t • (y-x)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x+t • (y-x)) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  exact mem_closure_of_tendsto ht (h.mono fun _ ha => (c.inside_iff _).mpr ha)

variable {L : Submodule ℤ V} [DiscreteTopology L]

theorem simplex_nearest (p : PanelTests c.axes L R) (hx : c.simplex x) : InCell L x := by
  refine closure_minimal ?_ (cell_closed L) (cell_closure hx)
  intro y hy
  obtain ⟨z,hz⟩ := exists_nearest L y
  have h := p.alone z (fun w hw => near_panel (p.allowed w hw)
    ((c.inside_iff y).mp hy w hw) hz) hz.1
  rwa [h] at hz
end
end PolarHeat.Chamber
