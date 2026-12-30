/-
Continuous extension of the regular expression to intersections of incident walls.
-/
import PolarHeat.PolarDivergence
import PolarHeat.IncidentGauge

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

def L₀ (R : ι → Factor V) (q : V) (f : V → ℝ) (x : V) :=
  model R q (liftV f) (0,x)

lemma Sym.extension (hf : Sym R q (liftV f)) :
    ContDiff ℝ ∞ (L₀ R q f) :=
  (model_smooth hf.smooth R q).comp (contDiff_const.prodMk contDiff_id)

lemma Sym.op_free (hf : Sym R q (liftV f)) (hx : Free R q x) :
    L₀ R q f x = rationalOp R q f x := hf.eq hx 0

theorem Sym.op_div (hf : Sym R q (liftV f)) (h : StarFlow R G) (hx : Free R q x) :
    L₀ R q f x = (whole R q x)⁻¹ * divergence (fun y => whole R q y • gradV f y) x := by
  rw [hf.op_free hx]
  exact model_div h hx (f := f) ((slice_smooth hf.smooth 0).of_le (by decide))

lemma free_often (c : CentralForm R L) (x q : V) : ∃ᶠ y in 𝓝 x, Free R q y := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  exact mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_free c q) x)

end
end PolarHeat.Stratum
