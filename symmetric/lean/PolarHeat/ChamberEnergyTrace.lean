/-
Almost everywhere the current divergence equals the energy rate plus dissipation minus the interaction.
-/
import PolarHeat.EnergyReaction
import PolarHeat.PositiveTrace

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

def dissipation (c : Coordinates k V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ i, ‖gradV (plus (D (c.axis i) f)) x‖^2

def reaction (c : Coordinates k V) (R : κ → Factor V) (n : κ → ℕ) (f : V → ℝ) (x : V) :=
  hessLog R n x (clip c f x) (gradV f x)

def speed (c : Coordinates k V) (U : PDE.Field V) (t : ℝ) (x : V) :=
  ∑ i, plus (D (c.axis i) (slice U t)) x * D clock (D (spatial (c.axis i)) U) (t,x)

variable [MeasurableSpace V] [BorelSpace V]

theorem energy_trace (hn : Natural R n) (h : Flow (panels c.axes) R U)
    (ht : 0 < t) :
    ∀ᵐ x ∂(volume.restrict (cell c)), divergence (total c R n (slice U t)) x =
      jac R n x * (dissipation c (slice U t) x + speed c U t x - reaction c R n (slice U t) x) := by
  have hf := slice_smooth h.smooth t
  have hd (i) := smoothD hf (c.axis i)
  have hd' := divergence_sum (fun i => current_lip R n (hd i))
  filter_upwards [ae_restrict_of_ae hd',ae_restrict_of_ae (ae_all_iff.mpr
    fun i => plus_deriv (hd i)),ae_restrict_mem (cell_open c).measurableSet] with x hx hy hz
  have hr : PDE.Free R x := fun i => h.regular i x ((c.inside_iff _).mp hz)
  unfold total
  rw [hx]
  unfold reaction hessLog second
  rw [clip,map_sum,_root_.sum_apply]
  simp only [dissipation,speed,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [divergence_current hn hr (hd i) (hy i),flow_component hn h ht hz,map_smul,
    _root_.smul_apply,smul_eq_mul,hessLog,second]
  ring

end
end PolarHeat.Chamber
