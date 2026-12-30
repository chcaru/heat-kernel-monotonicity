/-
The normalized whole-flat Gaussian solves the smooth model equation everywhere.
-/
import PolarHeat.IncidentRescaling
import PolarHeat.NormalizedFaceGaussian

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

omit [FiniteDimensional ℝ V] in
lemma Y_joint (R : ι → Factor V) (q d : V) (s : ℝ) (hu : 0 < u) (x : V) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V => Y R q d p.1 s p.2) (u,x) :=
  (contDiffAt_fst.rpow contDiffAt_const hu.ne').mul
    (((contDiffAt_const.div contDiffAt_fst hu.ne').mul
      (heatPhase_smooth.contDiffAt.comp _ (contDiffAt_snd.sub contDiffAt_const))).exp)

omit [FiniteDimensional ℝ V] in
lemma Y_sym (e : Line R q d) (u s : ℝ) :
    Sym R q (liftV (Y R q d u s)) :=
  ⟨(Y_smooth _ _ _ _ _).comp contDiff_snd,fun i hi _ => fixed_iff.mp (Y_fixed e u s) i hi⟩

theorem Y_all (c : CentralForm R L) (e : Line R q d) (s : ℝ) (hu : 0 < u) (x : V) :
    HasDerivAt (fun r => Y R q d r s x) (L₀ R q (Y R q d u s) x) u := by
  apply extend_evolution (q := q) c (Y_joint R q d s hu) (Y_sym e u s).extension.continuous
  exact Eventually.of_forall fun y hy =>
    (Y_sym e u s).op_free hy ▸ Y_time e hy s hu

variable [MeasurableSpace V] [BorelSpace V]

theorem gaussian_all (c : CentralForm R L) (e : Line R q d) (s : ℝ) (hu : 0 < u) (x : V) :
    HasDerivAt (fun r => gaussian R q d r s x) (L₀ R q (gaussian R q d u s) x) u := by
  unfold gaussian
  rw [(Y_sym e u s).divisor c]
  exact (Y_all c e s hu x).div_const _

end
end PolarHeat.Stratum
