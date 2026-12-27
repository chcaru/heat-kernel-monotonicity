/-
Normalized gain in an endpoint comparison. Its first-order threshold in
the ratio of width to displacement is twice the derivative threshold.
-/
import FootCurvature.Chord

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}
variable {a b v : ℝ}

theorem chord_limit (hd : 2 ≤ d) (ht : 0 < t) (hw : 0 < w) :
    Tendsto (fun u => jump d t u (w*u)/(w*u^2)) (𝓝[>] 0) (𝓝 (gain d t (w/2))) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy := hu.const_sub (projection d)
  have hz := (hu.const_mul w).const_sub 1
  rw [sub_zero] at hy
  rw [mul_zero,sub_zero] at hz
  have hh : ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ s ∈ Set.Ioo (1-w*u) 1,
      jump d t u (w*u)/(w*u^2) =
        -edgeSlope d t (projection d-u) - w/2*bend d t (projection d-u) s := by
    filter_upwards [Ioo_mem_nhdsGT hp] with u hu
    obtain ⟨s,hs,h⟩ := chord d ht (mul_pos hw hu.1) (sub_pos.mpr hu.2) (by linarith [hu.1])
    refine ⟨s,hs,?_⟩
    rw [h]
    have hu' := hu.1
    field_simp
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp hh
  choose! j hj using hs'
  have hj' : ∀ᶠ u in 𝓝[>] (0:ℝ), j u ∈ Set.Ioo (1-w*u) 1 ∧
      jump d t u (w*u)/(w*u^2) =
        -edgeSlope d t (projection d-u) - w/2*bend d t (projection d-u) (j u) :=
    mem_of_superset hs fun x hx => hj x hx
  have hjt : Tendsto j (𝓝[>] (0:ℝ)) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds
      (hj'.mono fun _ h => h.1.1.le) (hj'.mono fun _ h => h.1.2.le)
  have hb := ((continuous_bend d ht).tendsto (projection d,1)).comp (hy.prodMk_nhds hjt)
  have ha := ((continuous_edge d ht).tendsto _).comp hy
  exact (ha.neg.sub (hb.const_mul (w/2))).congr' (hj'.mono fun _ h => h.2.symm)

end
end HeatKernel.FirstFoot.FootCurvature
