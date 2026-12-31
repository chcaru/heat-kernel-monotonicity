/-
Nonnegative energy stays zero, so the signs hold pointwise across the open chamber.
-/
import PolarHeat.InitialEnergyLimit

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

theorem Components.vanish (h : Components c G)
    (h₀ : ∀ x ∈ cell c, ∀ i, D (c.axis i) (G 0) x ≤ 0)
    (hm : AntitoneOn (fun t => energy c R n (G t)) (Set.Ioi (0:ℝ)))
    (ht : 0 < t) : energy c R n (G t) = 0 := by
  have hz : energy c R n (G 0) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [density_iff.mpr (h₀ x hx),mul_zero]
  refine le_antisymm ?_ (integral_nonneg fun x => mul_nonneg (jac_nonneg R n x)
    (Finset.sum_nonneg fun i _ => by unfold half_square; positivity))
  rw [← hz]
  apply ge_of_tendsto (h.start R n)
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs using hm hs.1 ht hs.2

theorem Components.signs (h : Components c G)
    (h₀ : ∀ x ∈ cell c, ∀ i, D (c.axis i) (G 0) x ≤ 0)
    (hm : AntitoneOn (fun t => energy c R n (G t)) (Set.Ioi (0:ℝ)))
    (ht : 0 < t) (hx : x ∈ cell c) (hr : PDE.Free R x) :
    ∀ i, D (c.axis i) (G t) x ≤ 0 := by
  have hf := h.at_time R n ht.le
  have ha := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun y =>
    mul_nonneg (jac_nonneg R n y) (Finset.sum_nonneg (fun i _ =>
      by unfold half_square; positivity)))) (cell_integrable c hf)).mp (h.vanish h₀ hm ht)
  have he := Measure.eqOn_of_ae_eq ha hf.continuousOn continuousOn_const
    (by rw [(cell_open c).interior_eq]; exact subset_closure) hx
  exact density_iff.mp ((mul_eq_zero.mp he).resolve_left (jac_pos n hr).ne')
end
end PolarHeat.Chamber
