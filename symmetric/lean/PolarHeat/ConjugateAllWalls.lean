/-
The conjugated heat equation on a full neighborhood of the singular point.
-/
import PolarHeat.ExtendEvolution
import PolarHeat.IncidentHeat
import PolarHeat.ConjugateHeat

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

namespace Gauge
variable (a : Gauge R q)

lemma invariant_U (h : StarFlow R G) (ha : AffineHeat R G q) (ht : 0 < t) :
    Sym R q (liftV (a.U G t)) := by
  refine ⟨(a.regular h ht).comp contDiff_snd,fun i hi s x => ?_⟩
  simp only [liftV,U,a.fixed i hi,ha t ht i hi]

theorem equation_all (h : StarFlow R G) (ha : AffineHeat R G q) :
    ∀ᶠ x in 𝓝 (0:V), ∀ t, 0 < t → HasDerivAt (fun u => a.U G u x)
      (L₀ R q (a.U G t) x + a.potential x * a.U G t x) t := by
  filter_upwards [(a.equation h).eventually_nhds] with x hx
  intro t ht
  have hm := a.invariant_U h ha ht
  have hv : Continuous a.potential :=
    (slice_smooth (a.stable h.central h.weyl).smooth 0).continuous
  apply extend_evolution (F := Function.uncurry (a.U G)) (q := q) h.central (a.smooth h ht)
    (hm.extension.continuous.add (hv.mul (a.regular h ht).continuous))
  filter_upwards [hx] with z hz
  intro hf
  change HasDerivAt _ (L₀ R q (a.U G t) z + a.potential z * a.U G t z) _
  rw [hm.op_free hf]
  exact hz hf t ht

end Gauge

end
end PolarHeat.Stratum
