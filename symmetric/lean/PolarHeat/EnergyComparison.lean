/-
Positive-part energy implies derivative and finite-coordinate inequalities, including at corners.
-/
import PolarHeat.VanishingEnergy
import PolarHeat.InitialSlope
import PolarHeat.CoordinateOrder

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

variable [MeasurableSpace V] [BorelSpace V]

theorem Components.compare (h : Components c G)
    (h₀ : ∀ x ∈ cell c, ∀ i, D (c.axis i) (G 0) x ≤ 0)
    (hm : AntitoneOn (fun t => energy c R n (G t)) (Set.Ioi (0:ℝ)))
    (hr : ∀ x ∈ cell c, PDE.Free R x)
    (hs : ∀ t, 0 < t → ContDiff ℝ ∞ (G t)) : Compared c.axes G := by
  intro t ht
  have hd (z) (hz : z ∈ region (panels c.axes)) (v) (hv : v ∈ orthant c.axes) :
      fderiv ℝ (G t) z v ≤ 0 := by
    apply c.frame.dual_nonpos hv
    intro i
    have hc := ((hs t ht).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := c.axes i))
    refine closure_minimal ?_ (isClosed_le hc continuous_const)
      (cell_closure ((c.simplex_iff _).mpr hz))
    intro x hx
    change fderiv ℝ (G t) x (c.axes i) ≤ 0
    rw [Coordinates.axes,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (c.side_pos i).le (h.signs h₀ hm ht hx (hr x hx) i)
  exact ⟨hd,fun _ hx _ hy => compare_values ((hs t ht).differentiable (by simp))
    hd c.span hx hy⟩
end
end PolarHeat.Chamber
