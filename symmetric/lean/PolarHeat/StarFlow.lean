/-
Regularity, first transport and the full joint drift correction from a flow on the open cell.
-/
import PolarHeat.FirstTransportLaw
import PolarHeat.DriftCorrection
import PolarHeat.RadialModel
import PolarHeat.WeylCoroots

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable [FiniteDimensional ℝ V] {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

/-- Interior data for the short-time argument at the coroot lattice.
The equation is imposed only where all its coefficients are regular. -/
structure StarFlow (R : ι → Factor V) (G : ℝ → V → ℝ) : Prop where
  central : CentralForm R (corootSpan R)
  weyl : Weyl R
  integral : ∀ i, ∃ n : ℕ, (R i).m = n
  polar : PolarData (corootSpan R) R G
  smooth : ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1}
  interior : ∀ x, Star R x → Nonempty (InteriorAt R x G)
  gaussian : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, InCell (corootSpan R) x →
    |G t x| ≤ exp ((ε - ‖x‖ ^ 2) / (4*t))

namespace StarFlow
variable (h : StarFlow R G)
include h

lemma regular (ht : 0 < t) : ContDiff ℝ ∞ (G t) := by
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (h.smooth.contDiffAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_fst)
      (show (t,x) ∈ {z : ℝ × V | 0 < z.1} from ht))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)

lemma transport : TransportInput R (correction R G) := by
  constructor
  · intro x hx
    obtain ⟨a⟩ := h.interior x hx
    exact a.smooth_correction.of_le (by decide)
  intro x hx
  obtain ⟨a⟩ := h.interior x (fun i => (hx i).2)
  exact a.first_transport hx (fun _ ht => (h.regular ht).contDiffAt.of_le (by decide))
    (fun _ ht => h.polar.equation _ ht x (fun i => (hx i).sin))

theorem interior_correction : InteriorCorrection R G := by
  refine ⟨correction R G,h.transport,?_⟩
  intro x hx
  obtain ⟨a⟩ := h.interior x hx
  exact a.drift_correction hx (fun _ ht => (h.regular ht).differentiable (by simp))
    h.polar.positive
end StarFlow
end
end PolarHeat.Riemann
