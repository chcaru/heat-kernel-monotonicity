/-
Extending a time evolution continuously through any number of walls.
-/
import PolarHeat.IncidentExtension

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

omit [Fintype ι] [FiniteDimensional ℝ V] in
lemma time_direction (h : ContDiffAt ℝ ∞ F (t,x)) :
    HasDerivAt (fun r => F (r,x)) (fderiv ℝ F (t,x) (1,0)) t :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem extend_evolution (c : CentralForm R L) (h : ∀ z, ContDiffAt ℝ ∞ F (t,z))
    (hf : Continuous f) (he : ∀ᶠ z in 𝓝 x, Free R q z → HasDerivAt (fun r => F (r,z)) (f z) t) :
    HasDerivAt (fun r => F (r,x)) (f x) t := by
  have hc : ContinuousAt (fun y => fderiv ℝ F (t,y) (1,0)) x :=
    ((h x).continuousAt_fderiv (by simp) |>.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply continuousAt_const
  have hd : fderiv ℝ F (t,x) (1,0) = f x := by
    apply tendsto_nhds_unique_of_frequently_eq hc hf.continuousAt
    exact ((free_often c x q).and_eventually he).mono fun y hy =>
      (time_direction (h y)).unique (hy.2 hy.1)
  rw [← hd]
  exact time_direction (h x)

end
end PolarHeat.Stratum
