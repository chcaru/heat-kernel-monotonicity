/-
The logarithmic product used in the correction is exactly log F on a neighborhood, including mixed derivatives.
-/
import PolarHeat.WallShift
import PolarHeat.RegularProduct

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def faceF (R : ι → Factor V) (q z : V) :=
  ∏ i ∈ univ.filter (fun i => ⟪(R i).a,q⟫ ≠ 0), |⟪(R i).a,z⟫| ^ ((R i).m/2)

theorem faceF_near (R : ι → Factor V) (q : V) :
    ∀ᶠ z in 𝓝 q, 0 < faceF R q z ∧ log (faceF R q z) = logProduct R q z := by
  have hm : ∀ᶠ z in 𝓝 q, ∀ i, ⟪(R i).a,q⟫ ≠ 0 → ⟪(R i).a,z⟫ ≠ 0 := by
    rw [eventually_all]
    intro i
    by_cases he : ⟪(R i).a,q⟫ = 0
    · simp [he]
    exact ((show Continuous (fun z => ⟪(R i).a,z⟫) by fun_prop).continuousAt.eventually_ne he).mono
      fun _ ht _ => ht
  filter_upwards [hm] with z hz
  have he : faceF R q z = exp (logProduct R q z) := by
    rw [faceF,logProduct,exp_sum]
    refine prod_congr rfl fun i hi => ?_
    rw [rpow_def_of_pos (abs_pos.mpr (hz i (mem_filter.mp hi).2)),mul_comm]
  rw [he,log_exp]
  exact ⟨exp_pos _,rfl⟩

theorem faceF_smooth (R : ι → Factor V) (q : V) : ContDiffAt ℝ ∞ (faceF R q) q := by
  refine (logProduct_near R q).self_of_nhds.exp.congr_of_eventuallyEq ?_
  filter_upwards [faceF_near R q] with y hy
  rw [← hy.2,exp_log hy.1]

end
end PolarHeat.Stratum
