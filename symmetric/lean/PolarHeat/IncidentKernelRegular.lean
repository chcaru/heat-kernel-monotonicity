/-
Joint smoothness and symmetry of the transport-corrected Gaussian.
-/
import PolarHeat.TransportAllWalls
import PolarHeat.GaussianAllWalls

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
variable (a : Gauge R q) (c : CentralForm R L) (w : Weyl R) (e : Line R q d)
include c w e

lemma kernel_sym (u s : ℝ) : Sym R q (liftV (a.kernel d u s)) := by
  obtain ⟨h,k,_⟩ := a.transport c w e
  refine ⟨(a.kernel_reg c w e u s).comp contDiff_snd,fun i hi _ x => ?_⟩
  have hy : Y R q d u s (bounce (R i).a x) = Y R q d u s x :=
    (Y_sym e u s).fixed i hi 0 x
  simp only [liftV,kernel,B,hy,h.fixed i hi,k.fixed i hi]

lemma kernel_joint (s : ℝ) (hu : 0 < u) (x : V) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V => a.kernel d p.1 s p.2) (u,x) := by
  obtain ⟨h,k,_⟩ := a.transport c w e
  have ha := (slice_smooth h.smooth s).comp (contDiff_snd (E := ℝ))
  have hb := (slice_smooth k.smooth s).comp (contDiff_snd (E := ℝ))
  exact (Y_joint R q d s hu x).mul
    ((contDiffAt_const.add (contDiffAt_fst.mul ha.contDiffAt)).add
      ((contDiffAt_fst.pow 2).mul hb.contDiffAt))

end Gauge

end
end PolarHeat.Stratum
