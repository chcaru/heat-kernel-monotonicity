/-
One fold for an entire radius, followed by finite coordinate comparison.
-/
import PolarHeat.EnergyComparison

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

variable {L : Submodule ℤ V} {b : Fin (k+1) → V}

theorem rays (h : Compared b G) (p : PanelTests b L R) (ht : 0 < t)
    (hg : Continuous (G t))
    (hs : ∀ w ∈ panels b, w.k = 0 → ∀ x, G t (w.linear x) = G t x) :
    Radial L (G t) := by
  obtain ⟨c,hc⟩ := p.frame.panels_interior (half_pos (p.frame.pos 0)) (by ring)
  have hz : (0 : V) ∈ region (panels b) := by
    simp [region,panels,Mirror.Holds,Mirror.cut]
    linarith [sq_nonneg ‖b 0‖]
  intro x hx
  obtain ⟨y,hy,he⟩ := fold_ray hg hs hc p.allowed hx
  intro a ha d hd had
  dsimp only
  rw [← he,← he]
  refine (h t ht).2 _ (region_ray hy hz ha) _ (region_ray hy hz hd) (fun i => ?_)
  rw [real_inner_smul_right,real_inner_smul_right]
  exact mul_le_mul_of_nonneg_right had (panels_positive hy i)
end
end PolarHeat.Chamber
