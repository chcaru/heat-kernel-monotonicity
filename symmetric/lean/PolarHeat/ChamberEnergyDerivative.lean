/-
Differentiation of the integrated positive-part energy, dominated on a full compact time interval.
-/
import PolarHeat.ContinuousEnergyRate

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

def energy (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (f : V → ℝ) :=
  ∫ x in cell c, jac R n x * density c f x

lemma speed_int (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (h : ContDiff ℝ ∞ U)
    (t : ℝ) : IntegrableOn (fun x => jac R n x * speed c U t x) (cell c) :=
  cell_integrable c ((jac_lip R n).continuous.mul
    ((speed_continuous c h).comp (continuous_const.prodMk continuous_id)))

theorem energy_derivative (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ)
    (h : ContDiff ℝ ∞ U) (t : ℝ) :
    HasDerivAt (fun s => energy c R n (slice U s))
      (∫ x in cell c, jac R n x * speed c U t x) t := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t 1).prod (cell_compact c)).exists_bound_of_continuousOn
    ((((jac_lip R n).continuous.comp continuous_snd).mul (speed_continuous c h)).continuousOn)
  let F (s : ℝ) (x : V) := jac R n x * density c (slice U s) x
  let H (s : ℝ) (x : V) := jac R n x * speed c U s x
  have hi (s) : IntegrableOn (F s) (cell c) := cell_integrable c
    ((jac_lip R n).continuous.mul (density_continuous c (slice_smooth h s)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := H)
    (bound := fun _ => B) (closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    (speed_int c R n h t).aestronglyMeasurable ?_ (cell_integrable c continuous_const) ?_).2
  · filter_upwards [ae_restrict_mem (cell_open c).measurableSet] with x hx s hs using
      hB (s,x) ⟨hs,cell_sub c hx⟩
  exact Eventually.of_forall fun x s _ => (density_derivative c h s x).const_mul _

end
end PolarHeat.Chamber
