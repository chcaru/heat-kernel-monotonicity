/-
Measurability and finiteness of the Dirichlet dissipation of the positive part.
-/
import PolarHeat.ChamberEnergyDerivative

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

omit [MeasurableSpace V] [BorelSpace V] in
lemma plus_grad (hf : Continuous f) :
    gradV (plus f) = {x | 0 < f x}.indicator (gradV f) := by
  funext x
  by_cases hx : 0 < f x
  · have he : plus f =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hx)] with y hy using
        max_eq_right hy.le
    rw [Set.indicator_of_mem (show x ∈ {x | 0 < f x} from hx),gradV,gradV,he.fderiv_eq]
  have hm : IsLocalMin (plus f) x := by
    filter_upwards with y
    exact (max_eq_left (le_of_not_gt hx)).le.trans (le_max_left _ _)
  rw [Set.indicator_of_notMem (show x ∉ {x | 0 < f x} from hx),gradV,hm.fderiv_eq_zero,map_zero]

lemma partial_finite (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (hf : ContDiff ℝ ∞ f) :
    IntegrableOn (fun x => jac R n x * ‖gradV (plus f) x‖^2) (cell c) := by
  have hi : IntegrableOn (fun x => jac R n x * ‖gradV f x‖^2) (cell c) :=
    cell_integrable c ((jac_lip R n).continuous.mul ((grad_smooth hf).continuous.norm.pow _))
  have hm : MeasurableSet {x | 0 < f x} := (isOpen_lt continuous_const hf.continuous).measurableSet
  refine (hi.indicator hm).congr_fun ?_ (cell_open c).measurableSet
  intro x _
  by_cases hx : 0 < f x <;> simp [plus_grad hf.continuous,hx]

theorem dissipation_finite (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ)
    (hf : ContDiff ℝ ∞ f) :
    IntegrableOn (fun x => jac R n x * dissipation c f x) (cell c) := by
  simp only [dissipation,mul_sum]
  exact integrable_finsetSum _ fun i _ => partial_finite c R n (smoothD hf _)

end
end PolarHeat.Chamber
