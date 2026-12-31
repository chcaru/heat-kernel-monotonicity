/-
The wall term times the polar density is a Bochner integrable vector field on every compact set.
-/
import PolarHeat.IndividualWalls

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Stratum
variable {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {L : Submodule ℤ V} {r : Factor V}

theorem root_integrable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hn : Natural R n) (p : CentralForm R L) (h : SmoothFlat R L f) (hc : IsCompact S)
    (i : κ) :
    IntegrableOn (fun x => jac R n x • rootTerm (R i) f x) S := by
  have hm : Measurable (fun x => jac R n x • rootTerm (R i) f x) := by
    have ha := (jac_lip R n).continuous.measurable
    have hb := (smoothD h.smooth (R i).a).continuous.measurable
    have hs : Measurable (fun x => sin ((R i).phase x)) := by
      unfold Factor.phase
      apply Continuous.measurable
      fun_prop
    exact ha.smul ((measurable_const.div (hs.pow_const 2)).mul hb |>.smul measurable_const)
  obtain ⟨C,_,hC⟩ := individual hn p h hc i
  refine (integrableOn_const (C := C) hc.measure_lt_top.ne).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  rw [norm_smul,Real.norm_of_nonneg (jac_nonneg ..)]
  exact (hC x hx).2.2

end
end PolarHeat.Chamber
