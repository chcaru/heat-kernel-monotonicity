/-
Both signed terms of the chamber energy identity are separately integrable, even at simultaneous sine zeros.
-/
import PolarHeat.ChamberDissipation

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

theorem balance (hn : Natural R n) (h : Flow (panels c.axes) R U)
    (ht : 0 < t) (hm : ∀ w ∈ panels c.axes, ∀ y, slice U t (w.flip y) = slice U t y) :
    let f := slice U t
    IntegrableOn (fun x => jac R n x * reaction c R n f x) (cell c) ∧
    (∫ x in cell c, jac R n x * speed c U t x) =
      -(∫ x in cell c, jac R n x * dissipation c f x) +
       (∫ x in cell c, jac R n x * reaction c R n f x) := by
  let f := slice U t
  let Q := fun x => jac R n x * dissipation c f x
  let P := fun x => jac R n x * speed c U t x
  let H := fun x => jac R n x * reaction c R n f x
  let F := divergence (total c R n f)
  have hf := slice_smooth h.smooth t
  have hq : IntegrableOn Q (cell c) := dissipation_finite c R n hf
  have hp : IntegrableOn P (cell c) := speed_int c R n h.smooth t
  have hv : IntegrableOn F (cell c) :=
    (flux_finite (cell_compact c) (total_lip c R n hf)).mono_set (cell_sub c)
  have he : H =ᵐ[volume.restrict (cell c)] fun x => Q x + P x - F x := by
    filter_upwards [energy_trace hn h ht] with x hx
    unfold H Q P F f
    rw [hx]
    ring
  have he' := integral_congr_ae he
  rw [integral_sub (f := fun x => Q x + P x) (hq.add hp) hv,integral_add hq hp,
    show (∫ x in cell c, F x) = 0 from no_flux R n hf hm,sub_zero] at he'
  refine ⟨((hq.add hp).sub hv).congr he.symm,?_⟩
  change (∫ x in cell c, P x) = -(∫ x in cell c, Q x) + (∫ x in cell c, H x)
  linarith only [he']

end
end PolarHeat.Chamber
