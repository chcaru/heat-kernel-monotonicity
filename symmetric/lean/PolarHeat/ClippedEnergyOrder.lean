/-
The weighted energy is antitone on strictly positive times.
-/
import PolarHeat.PositiveTimeEnergy
import PolarHeat.SimplexComparison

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

theorem order (h : ∀ t, 0 < t → Law c R n G t) :
    AntitoneOn (fun t => energy c R n (G t)) (Set.Ioi (0:ℝ)) := by
  have hd (t) (ht : 0 < t) := (h t ht).2.2.2.2
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have hp := interior_subset ht
  rw [(hd t hp).deriv]
  exact add_nonpos (neg_nonpos.mpr (h t hp).2.2.1) (h t hp).2.2.2.1

variable {L : Submodule ℤ V}

theorem energy_on_simplex (hn : Natural R n) (a : CentralForm R L)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1})
    (hs : ∀ t, 0 < t → ∀ i x, (R i).Singular x → fderiv ℝ (G t) x (R i).a = 0)
    (he : ∀ t, 0 < t → ∀ x, PDE.Free R x →
      HasDerivAt (fun s => G s x) (radialOp R (G t) x) t)
    (h : Conditions c L (jac R n) G) :
    (∀ t, 0 < t → Law c R n G t) ∧
    AntitoneOn (fun t => energy c R n (G t)) (Set.Ioi (0:ℝ)) := by
  have hd : Equation (panels c.axes) R G :=
    ⟨fun i _ hx => h.regular a hn hx i,hs,h.symmetry,
      fun t ht x hx => he t ht x (h.regular a hn hx)⟩
  have hh (t) (ht : 0 < t) := positive_time hn hd hu
    (fun x hx => h.mixed a hn ((c.inside_iff _).mp hx)) ht
  exact ⟨hh,order hh⟩

end
end PolarHeat.Chamber
