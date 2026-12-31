/-
The energy domain is the open simplex with its ordinary Euclidean measure.
-/
import PolarHeat.ClippedReaction
import PolarHeat.SimplexWalls
import PolarHeat.PanelOrder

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

def cell (c : Coordinates k V) := {x | c.inside x}

omit [FiniteDimensional ℝ V] in
lemma finite_walls (c : Coordinates k V) : (panels c.axes).Finite :=
  ((Set.finite_range _).insert _).insert _

omit [FiniteDimensional ℝ V] in
lemma cell_eq (c : Coordinates k V) : cell c = room (finite_walls c).toFinset := by
  ext x
  simp only [cell,room,Set.mem_setOf_eq,Set.Finite.coe_toFinset,c.inside_iff]

omit [FiniteDimensional ℝ V] in
lemma cell_sub (c : Coordinates k V) : cell c ⊆ region (panels c.axes) := by
  rw [cell_eq]
  simpa only [Set.Finite.coe_toFinset] using room_sub (finite_walls c).toFinset

omit [FiniteDimensional ℝ V] in
lemma cell_open (c : Coordinates k V) : IsOpen (cell c) := by
  rw [cell_eq]
  exact room_open _

lemma cell_compact (c : Coordinates k V) : IsCompact (region (panels c.axes)) :=
  panels_compact c.frame c.span

variable [MeasurableSpace V] [BorelSpace V]

lemma no_flux (R : κ → Factor V) (n : κ → ℕ) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ w ∈ panels c.axes, ∀ y, f (w.flip y) = f y) :
    (∫ x in cell c, divergence (total c R n f) x) = 0 := by
  rw [cell_eq]
  refine vanishing (by rw [Set.Finite.coe_toFinset];exact cell_compact c)
    (total_lip c R n hf) ?_
  intro w hw y hy
  have h := (Set.Finite.mem_toFinset _).mp hw
  exact total_wall R n hf h (hm w h) hy

end
end PolarHeat.Chamber
