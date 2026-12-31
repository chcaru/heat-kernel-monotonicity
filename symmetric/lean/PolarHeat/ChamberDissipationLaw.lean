/-
Exact energy identity for a smooth polar heat evolution, including integrability and the nonpositive sign of each contribution.
-/
import PolarHeat.ChamberBalance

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

def loss (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (f : V → ℝ) :=
  ∫ x in cell c, jac R n x * dissipation c f x

def interactionTerm (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (f : V → ℝ) :=
  ∫ x in cell c, jac R n x * reaction c R n f x

def Law (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (G : ℝ → V → ℝ) (t : ℝ) :=
  IntegrableOn (fun x => jac R n x * dissipation c (G t) x) (cell c) ∧
  IntegrableOn (fun x => jac R n x * reaction c R n (G t) x) (cell c) ∧
  0 ≤ loss c R n (G t) ∧ interactionTerm c R n (G t) ≤ 0 ∧
  HasDerivAt (fun s => energy c R n (G s))
    (-loss c R n (G t) + interactionTerm c R n (G t)) t

theorem law (hn : Natural R n) (h : Flow (panels c.axes) R U)
    (ht : 0 < t) (hm : ∀ w ∈ panels c.axes, ∀ y, slice U t (w.flip y) = slice U t y)
    (hb : ∀ x ∈ cell c, Mixed c.axes R x) :
    Law c R n (slice U) t := by
  obtain ⟨hi,he⟩ := balance hn h ht hm
  refine ⟨dissipation_finite _ _ _ (slice_smooth h.smooth t),hi,?_,?_,?_⟩
  · apply integral_nonneg
    intro x
    exact mul_nonneg (jac_nonneg ..) (sum_nonneg fun i _ => sq_nonneg _)
  · apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (cell_open c).measurableSet] with x hx
    have hr : PDE.Free R x := fun i => h.regular i x ((c.inside_iff _).mp hx)
    exact mul_nonpos_of_nonneg_of_nonpos (jac_pos n hr).le (reaction_sign hn hr (hb x hx) _)
  have hd := energy_derivative c R n h.smooth t
  rw [he] at hd
  exact hd

end
end PolarHeat.Chamber
