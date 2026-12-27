/-
Complexification of the centered Riemannian coordinates. On the real
slice the chart takes values in the special unitary group.
-/
import AnalyticMix.Slices
import MetricHeat.Chart
import MatrixHeat.Series

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open Metric MetricHeat

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {r t : ℝ}

def extension (X : Fin d → Mat n) : Plane d →L[ℂ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ∑ i, v i • X i
    map_add' := by intro x y; simp [add_smul,sum_add_distrib]
    map_smul' := by intro r x; simp [Finset.smul_sum,smul_smul] }

def patch (X : Fin d → Mat n) (g : SU n) (z : Plane d) :=
  g.val * NormedSpace.exp (extension X z)

theorem patch_smooth (X : Fin d → Mat n) (g : SU n) :
    ContDiff ℂ ∞ (patch X g) := by
  have he : ContDiff ℂ ∞ (NormedSpace.exp : Mat n → Mat n) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt
  exact contDiff_const.mul (he.comp (extension X).contDiff)

theorem patch_real (h : Axes X) (g : SU n) (x : Params d) :
    patch X g (embed d x) = (h.patch g x).val := by
  have he : extension X (embed d x) = mix X x := by
    change (∑ i, ((x i:ℝ):ℂ) • X i) = ∑ i, x i • X i
    simp only [Complex.coe_smul]
  rw [patch,he,h.patch_val]

theorem patch_bounded (X : Fin d → Mat n) (g : SU n) :
    ∃ B, ∀ z ∈ closedBall (0:Plane d) 1, gauge (patch X g z) * n ≤ B := by
  have hc : Continuous fun z => gauge (patch X g z) * n :=
    (gauge_cont.comp (patch_smooth X g).continuous).mul continuous_const
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall 0 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hc.continuousOn
  exact ⟨_,fun _ h => hz h⟩

def early (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) (t : ℝ) (z : Plane d) : ℂ :=
  field hn t (patch X g z)

theorem early_real (hn : 0 < n) (h : Axes X) (g : SU n) (ht : 0 < t) (x : Params d) :
    early hn X g t (embed d x) = (density t (h.patch g x):ℂ) := by
  rw [early,patch_real h,field_value hn ht]

theorem early_smooth (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) (ht : 0 < t) :
    ContDiff ℂ ∞ (early hn X g t) :=
  (field_smooth hn ht).comp (patch_smooth X g)

theorem early_joint (hn : 0 < n) (X : Fin d → Mat n) (g : SU n) :
    ContinuousOn (Function.uncurry (early hn X g)) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hc : Continuous fun p : ℝ × Plane d => ((p.1:ℂ),patch X g p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk
      ((patch_smooth X g).continuous.comp continuous_snd)
  intro p hp
  exact ((kernel_smooth hn ((p.1:ℂ),patch X g p.2) hp.1).continuousAt.comp
    (f := fun p : ℝ × Plane d => ((p.1:ℂ),patch X g p.2)) hc.continuousAt).continuousWithinAt

end
end HeatKernel.FirstFoot.AnalyticMix
